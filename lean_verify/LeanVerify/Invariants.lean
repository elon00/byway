import LeanVerify.Transitions
namespace LeanVerify
def bywaySupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= bywayMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
