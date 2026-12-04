# Directional derivatives of vector distributions

For v∈R^d and T∈D′^m(Omega,F), define D_vT by (D_vT)(phi)=−T(D_v phi), on tests of order m+1 for finite m and smooth tests for m=infinity. This is a continuous real-linear map to distributions of that higher order.

## Construction

The continuous test-derivative map preserves compact support and lowers regularity by one. Precomposition carries compact test sets to compact sets, and the minus sign is the distributional convention.

## Depends on

- [Vector-valued distributions with compact convergence](vector-distribution.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Distribution.lean), Distribution.lineDerivCLM and its action formula, lines221–240; lineDerivOp, lines253–268.
