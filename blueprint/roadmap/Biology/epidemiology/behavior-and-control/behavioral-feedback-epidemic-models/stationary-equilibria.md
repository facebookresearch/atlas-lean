# Existence and disease-free stationary equilibria in the SAIR activation–migration game

Let `θ` be parameters of the game (`Parameters`), with a finite nonempty type `Z` of zones.

1. A stationary equilibrium `(π, d)` (`IsStationaryEquilibrium`) exists, where `π` ranges over
   all policies (`π` need not satisfy `SharesUnawarePolicy`).
2. Let `α > 0` and `c_mig > 0`. Write `r_act[s, z, a] = o[a] - c[s, z, a]`,
   `r*_act[s, z] = max_a r_act[s, z, a]` with maximizers `A*_{s,z}`,
   `r̄_act[s] = max_z r*_act[s, z]` with maximizers `Z̄_s`, and `Z⁰_s` for the set of zones `z`
   with `r̄_act[s] - r*_act[s, z] > (1 - α) / α * c_mig`. Let `d` be a distribution over the agent
   states with `d[A, z] = d[I, z] = d[U, z] = 0` for every zone `z` and `d[s, z] = 0` whenever
   `z ∈ Z⁰_s`. Let `π` be a policy that, in each of the infection states `s = S` and `s = R` and
   every zone `z`, puts mass only on actions `(a, z̃)` with `a ∈ A*_{s,z}`, with `z̃ ∈ Z̄_s` if
   `z ∈ Z⁰_s`, and with `z̃ = z` if `z ∉ Z⁰_s` (`FollowsRule`). Nothing is assumed of `π` in the
   infection states `A`, `I` and `U`, nor of `δ^R_U`, `o` and `c` beyond the fields of
   `Parameters`. Then, with `P(π, d)` the matrix `policyKernel (mdp θ π d) π` and `B_{s,z}` the
   best responses (`bestResponse`):
   * `d = d P(π, d)`;
   * `π[· | S, z] ∈ B_{S,z}(π, d)` and `π[· | R, z] ∈ B_{R,z}(π, d)` for every zone `z`;
   * for every policy `π'` and every agent state `(s, z)`, every `σ ∈ B_{s,z}(π', d)` puts mass
     only on actions `(a, z̃)` with `a ∈ A*_{s,z}`;
   * some policy `π'` with `π'[· | S, z] = π[· | S, z]` and `π'[· | R, z] = π[· | R, z]` for
     every zone `z` makes `(π', d)` a stationary equilibrium.

## Sources

- E. Elokda, S. Bolognani, A. R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv:2109.03182 (2021), Section III and the Appendix. Item 1: Theorem 1, for which the source refers to Theorem 1 of E. Elokda, A. Censi, S. Bolognani, "Dynamic population games", arXiv:2104.14662 (2021), proved there with Kakutani's fixed-point theorem; the source's policies satisfy `π[· | S, z] = π[· | A, z] = π[· | U, z]` (Section II.B), and item 1 allows all policies. Item 2: Proposition 1 and its proof (Appendix). Proposition 1 assumes `δ^R_U, α, c_mig > 0` and the rule of item 2 in all five infection states, and states that such a social state is a stationary equilibrium, which includes the first two bullets; its proof argues the best responses of the agents in `S` and `R` only. Here the first two bullets assume the rule in `S` and `R` alone. The third bullet for `s = S` and `s = R`: the proof's remark that, at a distribution supported on `S` and `R`, the sets `A*_{s,z}` define the dominant activation strategies of their agents, and, for `s = R`, the remark after Proposition 1. Not stated in the cited source: the third bullet for `A`, `I` and `U`, and the fourth bullet.
