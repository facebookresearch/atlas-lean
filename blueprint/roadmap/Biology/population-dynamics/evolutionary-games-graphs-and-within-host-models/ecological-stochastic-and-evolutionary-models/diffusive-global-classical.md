# Diffusive allelopathic phytoplankton model with fear: global classical solutions

Let
`Ω ⊆ ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`) be a smooth bounded domain (`IsSmoothBoundedDomain`)
with `Ω = {x | ρ x < 0}` for a `C^∞` function `ρ : ℝⁿ → ℝ` whose derivative does not vanish where
`ρ = 0`, let `d₁, d₂, a, b, c, k, m > 0`, and let `u₀, v₀ : ℝⁿ → ℝ` be measurable with
`0 ≤ u₀(x), v₀(x) ≤ M` for every `x ∈ Ω`. Then there is a classical solution `(u, v)` for `t > 0`
of the diffusive model with zero derivative in the direction `∇ρ` on `∂Ω`
(`IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v`) such that for every `T` some `B` has
`0 ≤ u(t, x), v(t, x) ≤ B` for all `t ∈ (0, T]` and `x ∈ Ω`, and
`∫_Ω |u(t, x) - u₀(x)| dx → 0` and `∫_Ω |v(t, x) - v₀(x)| dx → 0` as `t → 0⁺`. Every classical
solution `(u', v')` with the same three properties equals `(u, v)` at every `t > 0` and `x ∈ Ω`.

The source's Lemmas 3 and 4 and Theorem 11 are stated for the general reaction–diffusion system
(30), with `dᵢ > 0`: a unique classical solution up to a maximal time, at which the `L^∞` norm
blows up if that time is finite, and global strong solutions. Its Section 8 applies them to its
system (32), whose fear function `k(x)` may vary in space, as Lemma 5 (nonnegativity) and Lemma 6
(classical solutions, `(u, v) ∈ C¹(0, T; C²(Ω))` for every `T`, for `(u₀, v₀) ∈ L^∞(Ω)`). The
reading of the initial condition in `L¹`, and the class in which uniqueness is stated (classical
solutions that are nonnegative and bounded on each `(0, T]`), are choices made here.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1, Section 8: Lemmas 3 and 4 and Theorem 11, for system (30), applied to system (32) as Lemmas 5 and 6.
