# Moran-type bounds for fixation in the frequency-dependent Wright–Fisher game

Two
strategies `A` and `B` play a symmetric `2 × 2` game with payoffs `a, b, c, d` and selection
parameter `w`; in a population of `N` with `i` individuals of type `A` the fitnesses are
`f_N(i) = 1 - w + w (a (i - 1) + b (N - i)) / (N - 1)` and
`g_N(i) = 1 - w + w (c i + d (N - i - 1)) / (N - 1)`, the Wright–Fisher chain moves from `i` to
`Bin(N, ξ_N(i))` with `ξ_N(i) = i f_N(i) / (i f_N(i) + (N - i) g_N(i))`, and `p_N(i)` is the
probability of absorption at `N` from `i`, the limit of the `n`-step probabilities of reaching `N`
(`absorption_frequencyDependentWrightFisher`). The standing assumption on `(a, b, c, d, w)` with
constants `N₀`, `α`, `γ` is: `N₀ ≥ 2`, `0 < α ≤ γ < 1`, and `α ≤ g_N(i) / f_N(i) ≤ γ` for all
`N ≥ N₀` and `1 ≤ i ≤ N - 1`.

1. At `w = 0`, `f_N(i) = g_N(i) = 1` for all `N` and `i`, and the standing assumption fails for
   all `a, b, c, d, N₀, α, γ`.
2. If `a, b, c, d > 0`, `0 < w ≤ 1`, `a > c` and `b > d` (strategy `A` strictly dominates), the
   standing assumption holds for some `N₀`, `α` and `γ`.
3. Let `a, b, c, d > 0`, `0 ≤ w ≤ 1`, let the standing assumption hold with `N₀`, `α`, `γ`, and let
   `ρ = e^{-2(1-γ)}` and `θ = e^{-2(1-α)/α}`. Then:
   * `(1 - ρ^i) / (1 - ρ^N) ≤ p_N(i) ≤ (1 - θ^i) / (1 - θ^N)` for all `N ≥ N₀` and
     `1 ≤ i ≤ N - 1`;
   * both bounds have the form `(1 - r^{-i}) / (1 - r^{-N})` of the fixation probability of the
     Moran process with constant fitness ratio `r`, for `r = ρ⁻¹` and `r = θ⁻¹`
     (`MathlibExt.Biology.PopulationGenetics.Moran.moranFixation`);
   * `liminf_{N → ∞} p_N(i) > 0` for every natural number `i ≥ 1` (for `N < i`, `p_N(i)` is read
     at the state `i mod (N + 1)`);
   * `p_N(i_N) → 1` for every choice of states `i_N ∈ {0, …, N}` with `i_N → ∞`;
   * for every `N ≥ N₀`, `p_N` is strictly increasing on `{0, …, N}`.
4. For every `N ≥ 2`, every `(a, b, c, d, w)` with `a, b, c, d > 0` and `0 < w < 1`, and every
   `1 ≤ i ≤ N - 1`, `p_N(i)` has partial derivatives in each of `a`, `b`, `c`, `d` and `w` at
   `(a, b, c, d, w)`, with `∂p_N(i)/∂b > 0` and `∂p_N(i)/∂c < 0`; for `N ≥ 3` also
   `∂p_N(i)/∂a > 0` and `∂p_N(i)/∂d < 0`; and `∂p_N(i)/∂w > 0` whenever the standing assumption
   holds at that point `(a, b, c, d, w)` with some `N₀ ≤ N`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation probability in a frequency-dependent Wright–Fisher model*, J. Math. Biol. 76 (2018), 1–35, <https://doi.org/10.1007/s00285-017-1137-2>: Section 2 (the model, Eqs. (1)–(4), and Assumption 1, `w > 0`, `a > c`, `b > d`, which it states is equivalent to its Assumption 2, the standing assumption, Eq. (6): item 2), Remark 1 (`g_N(i) / f_N(i) = 1` at `w = 0`: item 1), Lemma 1 and Eq. (17) (`ρ` and `θ`), Theorem 4 (the bounds), Proposition 2(ii) (strict monotonicity in `i`), Corollary 1 (the large-population consequences) and Proposition 2(i) (item 4). Proposition 2(i) states the existence and the signs at a fixed `N ≥ N₀` anywhere on its domain `w ∈ (0, 1)`, `a, b, c, d > 0`, the signs in `a` and `d` "unless N = 2"; item 4 states them at every `N ≥ 2` and the sign in `w` where the standing assumption holds with `N₀ ≤ N` (`parameterDerivatives_frequencyDependentWrightFisher` has the sign in `w` under `g_N < f_N` at the interior states). Item 3 also allows `w = 0`, where the standing assumption fails by item 1.
