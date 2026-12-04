import LeanVerify.Invariants
namespace LeanVerify
theorem byway_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : bywayMint st amt val = none := by
  simp [bywayMint, hLock]

theorem byway_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * bywayUnitCostWei) : bywayMint st amt val = none := by
  unfold bywayMint
  simp [Nat.not_le_of_lt hUnder]

theorem byway_zero_owner_rejected (st : ContractState) :
    bywayAcceptOwner st 0 = none := by
  simp [bywayAcceptOwner]
end LeanVerify
