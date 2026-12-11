# Weak-selection fixation probability in a competitive Lotka–Volterra diffusion

(Czuppon and Traulsen 2018, Theorem 1, with Eqs. (9) and (10) and the boundary behaviours of
`ψ` of their Appendix E).

Let the birth rate `β`, the death rate `γ`, the system size `M` and the inverse competition
strength `d` satisfy `0 ≤ γ < β`, `M > 0` and `d > 0`. Then:

1. there is a size factor `ψ` (`IsSizeFactor β γ M d ψ`): a function that is `C²` on
   `(0, ∞)`, solves their Eq. (10)
   `0 = z + 1 / M + z ((β - γ) d - z) ψ'(z) - 3 / (z M) ((β + γ) d + z) ψ(z)`
   `    + z / (2 M) ((β + γ) d + z) ψ''(z)` for `z > 0`,
   tends to `0` as `z → 0⁺` and is asymptotically equivalent to `log z` as `z → ∞`;
2. for every such `ψ`, the fixation probability has the first-order expansion below.

The expansion. Let `a, b, c : ι → ℝ` be positive inverse competition strengths along a filter
`l` on a type `ι`, and write `s = 1 - d / b` and `p* = coexistenceFrequency a b c d`. Suppose
that the four quantities of their conditions (i)–(iv), `s ^ 2`, `s (2 - d / c - d / b)`,
`s (1 + d / a - 2 d / b)` and `s (1 / p* - 2)`, are negligible in the sense of the remainder:
`s ≠ 0` eventually along `l`, `s → 0` along `l`, and the last three are `O(s ^ 2)` along `l`.
Let `p ∈ [0, 1]` and `z > 0`. For every type `Ω` with a σ-algebra, every family of filtrations
`ℱ i` and probability measures `μ i` on it, and every family of processes `X i` such that
each `X i` solves the martingale problem for the competitive Lotka–Volterra diffusion with
parameters `β, γ, M, a i, b i, c i, d` with respect to `ℱ i` and `μ i`
(`IsSolution`, their Eq. (4)) and starts `μ i`-almost surely at `(p z, (1 - p) z)` (mutant
and resident densities), the probability under `μ i` of the event `fixation (X i)` (at some
time the resident density is `0` while the mutant density is positive, their Definition 1)
satisfies

`P_i(fixation) = p + p (1 - p) (1 - p / p*) (1 - d / b) ψ(z) + O(s ^ 2)` along `l`,

where the main part is `weakSelectionApprox (a i) (b i) (c i) d ψ p z` (their Eq. (9)).

Czuppon and Traulsen state the conditions as `≪ 1`, and their proof (Appendix D) drops each of
these products with the terms of second order; `O(s ^ 2)`, the order of the remainder, is the
reading here. The parameters `β, γ, M, d` are fixed along `l`.
