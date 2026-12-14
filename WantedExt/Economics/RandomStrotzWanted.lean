/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.RandomStrotz

/-!
# More temptation averse and conditional dominance

For two preferences over menus with random Strotz representations `(u, μ₁)` and `(u, μ₂)` that
share the utility `u`, normalized as in the proof of the source, the second is more temptation
averse than the first if and only if `μ₂` conditionally dominates `μ₁`.

## References

* [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence*, Econometrica
  80(3) (2012), 1271–1302][dekel2012costly]: Theorem 4, with the normalization of Appendices B
  and C.
-/

@[expose] public section

namespace Domains.Economics.RandomStrotz

universe u

variable {Z : Type u} [Fintype Z]

/-- **More temptation averse if and only if conditionally dominated.** Let the nontrivial
preferences `R₁` and `R₂` over menus have random Strotz representations `(u, μ₁)` and `(u, μ₂)`,
with `u` and the measures normalized to `𝒲 = {w | w · 1 = 0, w · w = 1}` and the decompositions
taken over the directions `𝒱 = {v ∈ 𝒲 | v · u = 0}` and the intensities `A ∈ [-1, 1]` with
`w = v √(1 - A²) + A u`, as in the proof of the source. Then `R₂` is more temptation averse than
`R₁` if and only if `μ₂` conditionally dominates `μ₁`.

Without the normalization the statement is false: a point mass at a nontrivial `w` and one at
`2 w` give the same preference, which is as temptation averse as itself, but no decompositions
with `v + A u` of the two masses have the same directions. With two prizes `𝒲 = {u, -u}` and `𝒱`
is empty, so no decomposition exists and the statement fails (a preference is as temptation averse
as itself); the source's Lemma 2 needs at least three prizes, an assumption added here.

Source: [E. Dekel and B. L. Lipman, *Costly Self-Control and Random Self-Indulgence* (Theorem 4;
the normalization in Appendix B, pp. 1289–1290, and Appendix C, pp. 1295–1296)][dekel2012costly]. -/
public theorem_wanted moreTemptationAverse_iff_conditionallyDominates
    (R₁ R₂ : Menu Z → Menu Z → Prop) (u : Z → ℝ)
    (hZ : 3 ≤ Fintype.card Z) (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure (Z → ℝ))
    (hu : u ∈ normalizedEU Z)
    (hμ₁ : (μ₁ : MeasureTheory.Measure (Z → ℝ)) (normalizedEU Z)ᶜ = 0)
    (hμ₂ : (μ₂ : MeasureTheory.Measure (Z → ℝ)) (normalizedEU Z)ᶜ = 0)
    (hn₁ : IsNontrivialPref R₁) (hn₂ : IsNontrivialPref R₂)
    (h₁ : IsRandomStrotzRepresentation R₁ u μ₁) (h₂ : IsRandomStrotzRepresentation R₂ u μ₂) :
    MoreTemptationAverse R₁ R₂ ↔
      ConditionallyDominates u (μ₁ : MeasureTheory.Measure (Z → ℝ)) μ₂

end Domains.Economics.RandomStrotz
