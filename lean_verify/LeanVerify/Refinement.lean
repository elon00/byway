import LeanVerify.Correctness
namespace LeanVerify
def bywayInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (bywayMint bywayInit 2 (2 * bywayUnitCostWei)).isSome = true := by decide
example : bywayMint { bywayInit with locked := 2 } 1 bywayUnitCostWei = none := by decide
example : bywayAcceptOwner bywayInit 0 = none := by decide
end LeanVerify
