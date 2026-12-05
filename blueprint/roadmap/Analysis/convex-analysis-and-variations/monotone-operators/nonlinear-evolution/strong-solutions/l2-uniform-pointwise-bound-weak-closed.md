# A pointwise norm bound is weakly closed in L2

For finite μ and M≥0, C_M={a∈L²(μ;H):||a(t)||≤M almost everywhere} is norm-closed and convex, hence weakly closed.

## Proof sketch

Convexity is pointwise. If a_n→a in L² and ||a_n||≤M almost everywhere, then on E_ε={||a||≥M+ε}, ||a-a_n||≥ε almost everywhere. Hence ε²μ(E_ε)≤||a-a_n||²_L2→0, so every E_ε has measure0. Taking ε=1/k gives the limit bound. Closed convex sets are weakly closed by Hahn–Banach.

## Depends on

- [Inner product on Bochner L2](../../../../../MeasureTheory/lp-spaces/l-two-inner-products/inner-product-on-l-two.md)

## Proof depends on

- [Closed convex sets are weakly closed](../../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/reflexive-compactness-and-minimization/closed-convex-weak-closed.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.8) and Theorem1.2, printed p.179; read graph/maximality/resolvent inputs to the explicit strong-evolution deduction.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, existing public mathematical source — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean), Norm² as the integral of squared norms; integral_inner_eq_sq_eLpNorm.
