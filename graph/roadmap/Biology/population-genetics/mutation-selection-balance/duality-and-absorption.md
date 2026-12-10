# Killed ancestral selection graph duality for the mutation–selection equation

**Killed ancestral selection graph duality for the mutation–selection equation** (Baake,
Cordero and Hummel 2018; numbered as in arXiv:1710.04573v2). Let `s ≥ 0`, `u > 0` and
`ν₀ ∈ [0, 1]`, with `ν₁ = 1 - ν₀`; write `F = field s 0 u ν₀` for the right-hand side
`-s y (1 - y) - u ν₀ y + u ν₁ (1 - y)` of the mutation–selection equation (eq. (2.1)),
`ȳ = equilibrium s u ν₀`, and `R` for the line count of the killed ancestral selection graph, whose
laws `p t m = P(R_t = m | R_0 = n)` are the solutions of `IsLineCountLaw s u ν₀ n`
(Definition 1, eq. (4.1)), with `P(R_t = Δ | R_0 = n) = 1 - ∑ m, p t m`.

1. **Moran limit** (Section 2). On a probability space `(Ω, μ)`, let `X N` be, for each `N`, a
   Moran chain of size `N` (`moranModel`) in Kurtz's time-change representation: almost every path
   solves the equations of `IsChainPath` driven by unit-rate Poisson processes `Y N r`. Let `y`
   solve the mutation–selection equation on `[0, ∞)`. If the scaled initial counts
   `(X^N_0(0) / N, X^N_1(0) / N)` converge in probability to `(1 - y(0), y(0))`, then for every
   `T` and `ε > 0`, `P(∃ t ∈ [0, T], ε ≤ |X^N_1(t) / N - y(t)|) → 0` as `N → ∞`: the scaled count
   of type `1` converges to `y` uniformly on compacts in probability. (The events are not assumed
   measurable; `μ` is applied to them as an outer measure.)
2. `F(y) = s y² - (s + u) y + u ν₁`, a Riccati equation; `ȳ ∈ [0, 1]` is an equilibrium,
   `F(ȳ) = 0`, and it is stable in `[0, 1]`: Lyapunov stable for the solutions on `[0, ∞)` started
   in `[0, 1]`, and attracting those that start within some `δ > 0` of it; it is the only
   equilibrium in `[0, 1]` that is Lyapunov stable for these solutions (eq. (2.3)).
3. For every `n` the forward equations of the line count have a solution from `n` lines, and two
   solutions from `n` lines agree at every time `t ≥ 0`.
4. **Duality** (Theorem 2). For every `n`, every law `p` from `n` lines, every solution `y` with
   `y(0) ∈ [0, 1]` and every `t ≥ 0`, `∑ m, p t m y(0)^m = y(t)^n`; with `y₀^Δ = 0` this is
   `y(t; y₀)^n = E[y₀^{R_t} | R_0 = n]`.
5. **Martingale** (Corollary 4). `E[ȳ^{R_r} | R_0 = n] = ȳ^n` for every `n` and every `r ≥ 0`,
   the identity from which the source deduces that `(ȳ^{R_r})_{r ≥ 0}` is a martingale.
6. **Absorption** (Corollary 6). `P(R_r = 0 | R_0 = n) → ȳ^n` as `r → ∞`; for `n = 1`, `ȳ` is the
   probability `P(lim_{r → ∞} R_r = 0 | R_0 = 1)` of absorption in `0`, as `0` is absorbing.
7. **The four cases** (Lemma 5), for `n ≥ 1` lines:
   (i) if `ν₀ = 1`, `ȳ = 0` and `P(R_r ≠ Δ) → 0`: `R` is absorbed in `Δ` almost surely;
   (ii) if `ν₀ ∈ (0, 1)`, `P(R_r ∉ {0, Δ}) → 0`: `R` is absorbed in `{0, Δ}` almost surely;
   (iii) if `ν₀ = 0` and `u < s`, `ȳ = u / s < 1`, `P(R_r = 0) → (u / s)^n < 1`,
   `P(R_r = Δ) = 0` for every `r ≥ 0`, and `P(1 ≤ R_r ≤ K) → 0` for every `K`: `R` is absorbed in
   `0` with probability `(u / s)^n < 1`, and the rest of its mass leaves every finite set;
   (iv) if `ν₀ = 0` and `s ≤ u`, `ȳ = 1` and `P(R_r = 0) → 1`: `R` is absorbed in `0` almost
   surely.

In (iii) the fit type persists (`ȳ < 1`), in (iv) it is lost (`ȳ = 1`); the switch at `u = s` for
unidirectional mutation is the error threshold.
