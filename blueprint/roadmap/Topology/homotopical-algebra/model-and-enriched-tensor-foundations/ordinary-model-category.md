# An ordinary model-category structure

A model-category structure on an ordinary category $\mathcal M$ specifies cofibrations, fibrations, and weak equivalences. It has finite limits and finite colimits. Weak equivalences satisfy two-out-of-three; each of the three classes is closed under retracts. A trivial cofibration lifts against any fibration, and a cofibration lifts against any trivial fibration. Every morphism has both factorizations: trivial cofibration followed by fibration, and cofibration followed by trivial fibration. Here trivial means also a weak equivalence. The native datum requires finite limits and finite colimits; existence of all small limits and colimits is an additional condition when used.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [HomotopicalAlgebra.ModelCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/ModelCategory/Basic.lean), the complete native structure and defining axioms.
