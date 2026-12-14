# Configuration SIR

The SIR epidemic on a uniform random configuration-model graph, with vertex states coded `0`
(susceptible), `1` (infectious) and `2` (recovered). The pairing `G` is uniform over all pairings of
the half-edges and independent of the initial states, in which each vertex is independently
susceptible with probability `s₀` and otherwise infectious (none recovered). Sample paths are
right-continuous with left limits on `t ≥ 0`. Given the pairing and the states at any finitely many
earlier times `u_j ≤ s`, the state at time `s + t` has transition matrix `exp(t Q)` from the state
at time `s`, where `Q` is the rate matrix in which a susceptible vertex becomes infectious at rate
`β` times its number of edges to infectious vertices and an infectious vertex recovers at rate `γ`.
