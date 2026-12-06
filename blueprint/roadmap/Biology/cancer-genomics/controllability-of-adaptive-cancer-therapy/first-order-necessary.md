# First-order necessary condition for sparse tumour control

**First-order necessary condition for sparse tumour control** (Sprekels and Tröltzsch,
Theorem 3.2, for the sparsity functional (3.24)). Let the system data `S` satisfy (A1)–(A5)
(`SystemData.Assumptions`) and the cost data `c` satisfy (C1)–(C2) (`CostData.Assumptions`). Let
`u` be an admissible control (`IsAdmissible`) with strong solution `(μ, φ, σ)`
(`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let `u` be
locally optimal in `L^∞(Q)²` (`IsLocalMinimizer`). Then there is a subgradient `lam` of the
sparsity term at `u` such that the variational inequality (3.20) holds for every admissible
control (`SatisfiesFirstOrder`).

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.1, Theorem 3.2, (3.20), with `g` from (3.24) and `∂g` from (3.25).
