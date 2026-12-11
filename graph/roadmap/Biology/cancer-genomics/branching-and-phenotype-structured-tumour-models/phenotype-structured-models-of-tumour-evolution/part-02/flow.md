# Forward flow of the Hahnfeldt field

For `σ` in the closed square `[1, b]²` and `τ ≥ 0`,
`flow τ σ = Φ_τ(σ)` is the value at time `τ` of the solution of `X' = G(X)`, `X(0) = σ`, which
exists for all `τ ≥ 0`, stays in the closed square (`Params.flow_mem_closedSquare`) and is unique
(`Params.eqOn_flow`). For `τ ≤ 0` the value is `σ`. For `σ` outside the closed square the value
is that of the flow of `G ∘ π`, where `π` projects the plane onto the closed square.

## Sources

- S. Benzekry, arXiv:1009.2863 (2010), Section 2.1, definition of `Φ`.
