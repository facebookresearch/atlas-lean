# Existence of a graphon-game equilibrium

**Existence of a graphon-game equilibrium** (Aurell et al., Theorem 2.8 with §2.3 and
Theorem 2.6). Let `T > 0`, let `A = [a₀, a₁]`, let `w` be a graphon, and let every `Q^x(a, z)`,
`a ∈ A`, be a rate matrix with entries bounded by `q_max` (Condition 2.3 (i)), continuous in
`(a, z)` and `C_q`-Lipschitz in `z` (Condition 2.3 (ii) with `p = 1`). Let `K` be `L_K`-Lipschitz
in the control and bounded by `C_K` on `A` (Condition 2.4). Let `|f| ≤ F` and `|g| ≤ G`, with
`f^x` continuous in `(t, z, a)` and `g^x(e, ·)` continuous, and let the initial distributions be
probability vectors. Let `â` be a Hamiltonian minimizer that is continuous in `(t, z, h)` and
`L`-Lipschitz in `z` for `|z| ≤ C_K` and `|h| ≤ T F + G`, and let all data be measurable in the
player index. If `‖w‖_{L²([0,1]²)} L_K L < 1`, then the forward–backward system has a solution
`(u, p, Z)` with `u` and `p` bounded and measurable in `(x, t)`, every `p^x(t, ·)` a probability
vector, and the feedback `φ̂^x(t, e) = â^x_e(t, Z^x_t, u^x(t, ·))` a Nash equilibrium. Theorem 2.8
gives the bounded forward–backward solution `(u, p)`; the Nash conclusion is derived from it by
§2.3 with Theorem 2.6, as in `Model.isNashEquilibrium_of_isForwardBackwardSolution`.

## Sources

- Aurell, Carmona, Dayanıklı, Laurière (2021), arXiv:2106.07859, Conditions 2.3, 2.4, 2.7 and Theorem 2.8, with §2.3 and Theorem 2.6 for the Nash conclusion.
