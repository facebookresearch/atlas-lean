# Existence and uniqueness of the adjoint state

**Existence and uniqueness of the adjoint state** (Sprekels and Tröltzsch, Section 3,
statement before (3.6)). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`)
and the cost data `c` satisfy (C1)–(C2) (`CostData.Assumptions`), let `u` be an admissible
control (`IsAdmissible`), and let `(μ, φ, σ)` be a strong solution for `u`. Then the adjoint
system has a weak solution `(p, q, r)` (`IsAdjointSolution`), and any two weak solutions agree
almost everywhere on `Q` in each component.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3, (3.1)–(3.13), citing P. Colli, A. Signori and J. Sprekels, ESAIM Control Optim. Calc. Var. 27 (2021), paper no. 73, Theorem 5.2.
