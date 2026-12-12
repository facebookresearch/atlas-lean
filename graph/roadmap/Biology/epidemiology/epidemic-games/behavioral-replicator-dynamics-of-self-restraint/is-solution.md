# Forward solutions of the self-restraint replicator dynamics

The share `p t` going out
solves the replicator dynamics of the self-restraint game at every time `t ≥ 0`: `p` has, at
each such `t`, a two-sided derivative equal to `field P ι (p t)`, the going-out coordinate of the
replicator field `WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.replicatorField` of the
payoff matrix `payoffMatrix P ι` at the population state `(p t, 1 - p t)`. That matrix has rows
and columns going out and staying home: going out earns `π_G(1) = u_out - η c - σ_ι (ζ₀ - ζ₁)`
against going out and `π_G(0) = u_out - σ_ι ζ₀` against staying home, and staying home earns
`u_home` against both, where `σ_ι = (1 + ρ ι) σ`.

## Sources

- K. Kurita and S. Managi, Dynamic Games and Applications 12 (2022) 168–182, Eqs. (1)–(5) and (10) give the payoffs `π_G(x) = u_out - η x c - (1 + ρ ι) σ (ζ₀ - ζ₁ x)` and `π_S = u_home` and the replicator dynamics of the share going out. Standard; not stated in the cited source: the payoff matrix, whose entries are the payoffs at the pure states, and the notion of forward solution.
