# Bounded pointwise convergence is uniform on compact sets

If bounded linear T_i:E→E satisfy one uniform norm bound C and T_i x→x for every x, then convergence is uniform on each compact A⊂E. This holds for a net as well as a sequence.

## Proof sketch

Cover A by a finite epsilon/(C+1) net. Pointwise convergence at its centers gives a common eventual index; the operator bound controls the remaining error. An unbounded pointwise-convergent net is not asserted to be uniformly bounded.

## Depends on

- [Real and complex Banach-space conventions](../../normed-spaces/real-or-complex-banach-space.md)

## Sources

- Atlas-Lean repository library at frozen main0eacee4269d7ef118d45f0bce817555d7def6114 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/0eacee4269d7ef118d45f0bce817555d7def6114/MathlibExt/Analysis/FunctionalAnalysis/ApproximationProperty.lean), Finite-net argument in hasApproximationProperty_of_schauderBasis.
