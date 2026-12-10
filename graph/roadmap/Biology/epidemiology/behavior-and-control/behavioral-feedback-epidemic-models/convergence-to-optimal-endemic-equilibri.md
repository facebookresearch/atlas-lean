# Dynamic payoffs steer an SIRS epidemic population game to the optimal endemic equilibrium

Let the data of the game be admissible (`Data.IsAdmissible`: `β 0 < ⋯ < β ⊤`, `c 0 > ⋯ > c ⊤`, the
convexity condition for consecutive strategies, `0 < c* < c̃ 0` and `ρ* > 0`), with `σ, γ, ω, υ > 0`
and `σ < β 0`. Then:

1. the optimal endemic transmission rate `β* = β ⬝ᵥ x*` has exactly one minimizer, `x*`;
2. `𝔔* = {0}` in Case I, and `𝔔* = [-ρ* / (β* - β 0), ρ* / (β ⊤ - β*)]` in Case II
   (`c* = c̃ i` for some `i`);
3. for every revision protocol `T` with values in `[0, T̄]` on the simplex that is Nash stationary,
   `δ`-passive with a storage function `S` and a dissipation function `𝒫` (`IsDeltaPassive`:
   (10a)–(10c), with `𝒫` Lipschitz on bounded sets of payoffs), and satisfies
   `𝒫(x, α p) ≥ 𝒫(x, p)` for `α ≥ 1` (10d):
   * `𝔼* = {(I*, R*, x*)} × 𝔔*` is globally asymptotically stable in the sense of the source's
     Definition 6 (`Data.IsAttractingZeroSet`): at the states with `I > 0` and `x` in the simplex
     it is the zero set of the Lyapunov function `L`, and every solution with `I(0) > 0` has a
     cluster point as `t → ∞`, all of whose cluster points lie in `𝔼*`;
   * every solution with `I(0) > 0` has `(I, R, x)(t) → (I*, R*, x*)`, `dist(q(t), 𝔔*) → 0` and
     `𝓑(t) → β*`, and for the reward `r = q β + r*` and every `ε > 0`, eventually
     `x(t) ⬝ᵥ r(t) ≤ c* + ε` in Case I and `x(t) ⬝ᵥ r(t) ≤ c* + ρ* β* / (β ⊤ - β*) + ε` in
     Case II;
4. every impartial pairwise comparison protocol whose switching rates `φ j` vanish at `0`, are
   positive on `(0, ∞)`, take values in `[0, T̄]` there, are non-decreasing there and are Lipschitz
   (`IsIPCRates`; Smith's protocol by `isIPCRates_smith`) satisfies the conditions of item 3, with
   the storage and dissipation functions `ipcStorage φ` and `ipcDissipation φ`.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 2 and Remark 3 (item 1), Theorem 1 with Definition 6 (items 2 and 3) and the text after Theorem 1 (the consequences in item 3), with the proof in Appendix A, and Remark 4 with Remark 6 (item 4). The source takes `ρ*` valid (Section 3.2.1: `ρ* ≥ max {β ⊤ - β*, β* - β 0}` in Case II), a Lipschitz protocol, `𝒫` Lipschitz on all of `𝕏 × ℝⁿ` (Assumption 2), initial states in the state space (15) (`I(0) ∈ (0, 1]` and `R(0) ∈ [0, 1 - I(0)]`), the variables `(𝓑 I, 𝓑 R, x, q)`, and the accumulation points of `{𝒴(t) | t ≥ 0}`. Not stated in the cited source: dropping the validity condition on `ρ*`, the Lipschitz condition on the protocol and the conditions `I(0) ≤ 1` and on `R(0)`; asking for `𝒫` Lipschitz only on bounded sets of payoffs, without which item 4 fails; Lipschitz switching rates in item 4; the reading of (10a) with a derivative of `S` within `𝕏 × ℝⁿ`; requiring `x(t)` to stay in the simplex; and reading accumulation points as cluster points as `t → ∞`.
