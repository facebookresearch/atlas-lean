# Threshold theorems for the SIRV model with logit vaccination

Let `p : Params` have
recruitment `A > 0`, death rate `d > 0`, incidence exponent `q ∈ [0, 1]`, rationality `k ≥ 0`,
decision fraction `ϕ ≥ 0`, transmission coefficient `β ≥ 0` and recovery rate `r ≥ 0` (the cost
`α` is any real number). A state `x = (S, I, R, V)` (`x 0, x 1, x 2, x 3`) has total
`N = S + I + R + V` (`total`) and evolves by `ẋ = field p x`:
`Ṡ = A - β S I / N^q - d S - S φ`, `İ = β S I / N^q - (r + d) I`, `Ṙ = r I - d R` and
`V̇ = S φ - d V`, with `φ = ϕ s(W)`, `W = β I / N^q - α` (`payoffAt p N x`) and the smoothed best
response `s(W) = 1 / (1 + e^{-k W})` (`vaccProb k W`); `N ^ q` is Mathlib's real power and
division by zero gives `0`. Let `Γ = {x ∈ ℝ⁴₊ : N ≤ A / d}` (`region p`). A solution on `[0, T]`
(`IsSolutionOn`) has the two-sided derivative `field p (x t)` at every `t ∈ [0, T]`, and a forward
solution (`IsSolution`) at every `t ≥ 0`; norms on `ℝ⁴` are sup norms. Then:

1. For all real `W_p` and `W_n`, `s(W_p - W_n) = e^{k W_p} / (e^{k W_p} + e^{k W_n})`, and for
   every real `W`, `s(W) = (1 + tanh (k W / 2)) / 2 ∈ (0, 1)`. As `k → ∞`, `s(W) → 1` for `W > 0`
   and `s(W) → 0` for `W < 0`, while `s(0) = 1 / 2` for every `k`; and `k = 0` gives `s ≡ 1 / 2`.
2. Along every solution on `[0, T]`, `N' = A - d N` and `N(t) = A / d + e^{-d t} (N(0) - A / d)`
   for `t ∈ [0, T]`. Solutions on `[0, T]` starting in `ℝ⁴₊` stay in `ℝ⁴₊`, and those starting in
   `Γ` stay in `Γ` (positive invariance). The distance to `Γ` of every forward solution starting
   in `ℝ⁴₊` tends to `0` (global attraction).
3. At every state with `I = 0`, `s(W) = (1 - tanh (k α / 2)) / 2`. The disease-free state
   `E₀ = (S₀*, 0, 0, V₀*)` (`dfe p`), with `S₀* = 2 A / (2 d + ϕ (1 - tanh (k α / 2)))` and
   `V₀* = ϕ A (1 - tanh (k α / 2)) / (d (2 d + ϕ (1 - tanh (k α / 2))))`, is an equilibrium in
   `Γ`; it is the only equilibrium with `I = 0`, and `S₀* + V₀* = A / d`.
4. The next-generation method: the `1 × 1` matrix `F = (β S₀* / (A / d)^q)` (`ngmF p`) is the
   derivative in `I` at `E₀` of the incidence `β S I / N^q`, the matrix `V = (r + d)` (`ngmV p`)
   is that of the transfer rate `(r + d) I`, and the spectral radius of `F V⁻¹`
   (`NextGenerationMatrix.R0`) equals
   `R₀ = 2 β A / ((A / d)^q (r + d) (2 d + ϕ (1 - tanh (k α / 2))))` (`R0 p`).
5. Theorem 1. If `R₀ < 1`, then `E₀` is the only equilibrium in `Γ`, and it is locally
   exponentially (hence asymptotically) stable: there are `δ, C, μ > 0` such that every state
   within `δ` of `E₀` is the initial state of a forward solution, and every forward solution `x`
   with `‖x(0) - E₀‖ < δ` satisfies `‖x(t) - E₀‖ ≤ C e^{-μ t} ‖x(0) - E₀‖` for all `t ≥ 0`. If
   `R₀ > 1`, then `E₀` is unstable: for some `ε > 0`, every neighbourhood of `E₀` contains the
   initial state, in `Γ`, of a forward solution that reaches distance at least `ε` from `E₀`.
6. Theorem 2. If `R₀ > 1`, there is an endemic equilibrium `E₁ ∈ Γ` (an equilibrium with
   `I > 0`); it is the only equilibrium in `Γ` with `I > 0`, and it is locally exponentially
   stable in the sense of item 5.
7. The dependence of `R₀` on `k` and `α`. Write `R₀[k := k']` for `R0` of the parameters `p` with
   `k` replaced by a real number `k'`, and `R₀[α := 0]` and `R₀[ϕ := 0]` likewise. Then
   `R₀ = β S₀* / ((A / d)^q (r + d))` with `S₀* = A / (d + ϕ s(-α))`, the susceptible number of
   the disease-free state, depleted by vaccination at the rate `ϕ s(-α)`. If `α ≥ 0`, the map
   `k' ↦ R₀[k := k']` is monotone, and it is strictly increasing if moreover `α, ϕ, β > 0`. If
   `α > 0`, `R₀[k := k'] → β A / ((A / d)^q (r + d) d)` as `k' → ∞`, and this limit is
   `R₀[ϕ := 0]`, the value without vaccination. Finally,
   `R₀[α := 0] = β A / ((A / d)^q (r + d) (d + ϕ / 2))`, which for `ϕ, β > 0` exceeds
   `β A / ((A / d)^q (r + d) (d + ϕ))`.

## Sources

- F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734. The model is its system (1) with the region (2) and the vaccination rate of Section 2.1. Item 1 is Eqs. (4)–(6) and the remarks after them (`s ∈ (0, 1)`, the cases `k = 0` and `k → ∞`, and `s(0) = 1 / 2`). Item 2 is the remark after Eq. (2) (`N' = A - d N`, the formula for `N(t)`, and `Γ` positively invariant and globally attracting). Item 3 is Eq. (7) with the value of `s` at `W_p = 0`; that `E₀` is the only equilibrium with `I = 0` is in the proof of Theorem 1, which notes that every other equilibrium has `I ≠ 0`. Item 4 is Eq. (8) and the next-generation computation (A.1)–(A.3) of the Appendix, with `ℱ = β S I / N^q`, `𝒱 = r I + d I`, `𝔽 = 2 β A / ((A / d)^q (2 d + ϕ (1 - tanh (k α / 2))))` and `𝕍 = r + d`. Items 5 and 6 are its Theorems 1 and 2; the source determines `E₁` by Eqs. (11)–(14), through the intersection of a decreasing and an increasing function. In item 7, the formula `R₀ = β S₀* / ((A / d)^q (r + d))` combines Eq. (7) with (A.2)–(A.3); Section 4 states that, when `k`, `α`, `ϕ` and `β` are positive, `R₀` increases with `k` for fixed `ϕ`, `β` and `α`; Eq. (23) gives the limit as `k → ∞`, which the source identifies with the reproduction number of its system (19) without vaccination, and Eq. (24) gives `R₀` at `α = 0`. Standard; not stated in the cited source: the invariance of `ℝ⁴₊` (the source assumes the variables nonnegative), the conventions for `N ^ q` and for division by zero, `S₀* + V₀* = A / d`, the precise meanings given here to global attraction, to local (exponential) stability with existence of solutions, and to instability, the weak monotonicity of `R₀` in `k` for `α ≥ 0` and `ϕ, β ≥ 0`, the extension of the monotonicity to every real `k`, and the inequality of item 7 (after Eq. (24) the source remarks only that `Aβ / ((r + d) (d + ϕ) (A / d)^q) < 1` does not guarantee that `R₀[α := 0] < 1`).
