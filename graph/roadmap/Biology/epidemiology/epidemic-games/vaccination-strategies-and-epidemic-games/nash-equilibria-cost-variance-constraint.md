# Nash equilibria of two-type social distancing games with a cost-variance constraint

In the
two-type distancing model `M` (`r > 0`, `0 < I₀ < 1`, `0 ≤ u_m ≤ u_M`, `T ≥ 0`, masses `n j > 0`,
`0 < G 0 < G 1`, `s j l ≥ 0`):
1. for action distributions `μ`, the system has a solution, any two solutions agree on
   `[u_m, u_M] × [0, T]`, and every solution is jointly continuous in `(u, t)` there;
2. for any pair of measures `μ`, each cost `J j = cost M μ j` is concave in `u`, and the smaller of
   `J j(u_m)` and `J j(u_M)` is its minimum over `[u_m, u_M]`; if `F(μ) > 0`, every `u` strictly
   between `u_m` and `u_M` costs more;
3. a two-point profile `ũ ∈ [0, 1]²` (a fraction `ũ j` of type `j` at `u_M`, the rest at `u_m`) is
   a Nash equilibrium iff for each `j`, `Δ_j = 0` if `0 < ũ j < 1`, `Δ_j ≥ 0` if `ũ j = 0` and
   `Δ_j ≤ 0` if `ũ j = 1`, where `Δ_j = costDiff M ũ j`;
4. if `T > 0`, every action distribution that is a Nash equilibrium is a two-point profile; if
   moreover `u_m < u_M` and both types value interaction equally (`s 0 0 = s 1 0`,
   `s 0 1 = s 1 1`), every two-point profile `ũ ∈ [0, 1]²` that is a Nash equilibrium has one of
   the forms `(0, 0)`, `(ũ 0, 0)`, `(1, 0)`, `(1, ũ 1)`, `(1, 1)`;
5. if `u_m = 0`, the profile `(0, 0)` is a Nash equilibrium;
6. for action distributions `μ` and a type `j`: for every mixed strategy `ν`, the deviators'
   change of mean cost tends to the cost change `𝒦ʲ δμ j` as `ε → 0⁺`; and for one continuous `f`
   and every mixed strategy `ν`, the cost variance along the deviation has right derivative
   `∫ f d(ν - μ j / n j)` at `ε = 0`;
7. action distributions that are not variance stationary form a generalized Nash equilibrium iff
   either they form a Nash equilibrium with `V < C`, or `V = C` and every deviation with
   `𝒦ʲ δμ j < 0` has `ℒʲ δμ j ≥ 0`;
8. if moreover `V = C`, they form a generalized Nash equilibrium iff for both `j`, all
   `u', u'' ∈ [u_m, u_M]` and `ρ ∈ [0, 1]`, `ρ gᴷ(u') + (1 - ρ) gᴷ(u'') < 0` implies
   `ρ gᴸ(u') + (1 - ρ) gᴸ(u'') ≥ 0`, with `gᴷ(u)` and `gᴸ(u)` the cost and variance changes of the
   point mass at `u`.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146: Proposition 1 (clause 1), Section 2 (clause 2, from the concavity of the cost), Proposition 2 (clause 3), Section 2 and Corollary 1 (clause 4: equilibria are sought among distributions carried by `{u_m, u_M}`, and their forms), Corollary 2 (clause 5), Lemma 1 (clause 6), Lemma 2 (clause 7) and Corollary 4 with Proposition 3 (clause 8). Not stated in the cited source: the hypotheses `F(μ) > 0` in clause 2 and `T > 0`, `u_m < u_M` in clause 4, and the one-sided limit and right derivatives (deviations of nonnegative mass) in clauses 6–8.
