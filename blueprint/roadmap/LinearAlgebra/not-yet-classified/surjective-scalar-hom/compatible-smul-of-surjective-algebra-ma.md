# Surjective scalars give tensor scalar compatibility

Let R,S be commutative rings with surjective algebra map R→S, and M,J,U S-modules with
compatible restricted R-actions. For s∈S,m∈M,j∈J, (s•m)⊗_Rj=m⊗_R(s•j), so CompatibleSMul R S M
J holds.

## Implementation

This is the commutative-ring specialization of
[TensorProduct.CompatibleSMul.of_algebraMap_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L126).
The same compatibility result holds for commutative semirings R,S, an R-algebra structure
on S with surjective algebra map, and additive commutative monoid modules M,J carrying
compatible R,S scalar towers. It concludes CompatibleSMul R S M J. The additional module U
in the setting above is not used by this compatibility conclusion.
