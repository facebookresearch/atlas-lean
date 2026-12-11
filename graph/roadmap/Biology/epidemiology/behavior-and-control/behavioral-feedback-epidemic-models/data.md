# Data of the SIRS epidemic population game with a dynamic payoff mechanism

For `n`
strategies: the transmission levels `β i` and intrinsic costs `c i` of the strategies, the
removal, recovery and immunity-loss rates `σ`, `γ` and `ω` of the SIRS model, the design
parameters `υ` and `ρ*` of the payoff mechanism, and the cost budget `c*`. The conditions on `β`,
`c`, `c*` and `ρ*` are collected in `Data.IsAdmissible`; the results take the positivity of `σ`,
`γ`, `ω` and `υ`, and `σ < β 0`, as separate hypotheses.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Sections 1.1 and 1.2 (`β`, `c`, `σ`, `γ`, `ω`), Definition 2 (`c*`) and Definition 4 (the design parameters `υ`, `ρ*` and `c*`).
