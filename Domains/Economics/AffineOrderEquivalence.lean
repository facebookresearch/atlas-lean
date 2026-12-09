/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine functionals and weak order preservation

On a nonempty convex subset of a real module, two functions satisfying the affinity equation
are related by a nonnegative affine transformation exactly when the second weakly preserves
the first's order. Constant functions are included. Interpolation between utility levels,
with reordered anchors for levels outside the initial interval, proves the reverse implication.

## Main results

* `Domains.Economics.AffineOrderEquivalence.affineOrderEquivalence` (intended publication name):
  weak order preservation is equivalent to a nonnegative affine transformation on the set.

## References

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
Econometrica 76(2) (2008), 263–305, https://doi.org/10.1111/j.1468-0262.2008.00834.x,
Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and
Marinacci (2004), Corollary B.3, for the proof.
-/

@[expose] public section

namespace Domains.Economics.AffineOrderEquivalence

private theorem interpolate
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (hs : Convex ℝ s) (u₁ u₂ : E → ℝ)
    (h₁ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₁ (t • x + (1 - t) • y) = t * u₁ x + (1 - t) * u₁ y)
    (h₂ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₂ (t • x + (1 - t) • y) = t * u₂ x + (1 - t) * u₂ y)
    (heq : ∀ x ∈ s, ∀ y ∈ s, u₁ x = u₁ y → u₂ x = u₂ y)
    {a b x : E} (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s)
    (hab : u₁ a < u₁ b) (hax : u₁ a ≤ u₁ x) (hxb : u₁ x ≤ u₁ b) :
    (u₂ x - u₂ a) * (u₁ b - u₁ a) = (u₂ b - u₂ a) * (u₁ x - u₁ a) := by
  let t : ℝ := (u₁ x - u₁ a) / (u₁ b - u₁ a)
  have hpos : 0 < u₁ b - u₁ a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hxb _)
  have hm : t • b + (1 - t) • a ∈ s :=
    (convex_iff_add_mem.mp hs) hb ha ht0 (sub_nonneg.mpr ht1) (by ring)
  have htD : t * (u₁ b - u₁ a) = u₁ x - u₁ a :=
    div_mul_cancel₀ _ (ne_of_gt hpos)
  have hm1 : u₁ (t • b + (1 - t) • a) = u₁ x := by
    rw [h₁ b hb a ha t ht0 ht1]
    nlinarith only [htD]
  have hm2 := heq _ hm x hx hm1
  rw [h₂ b hb a ha t ht0 ht1] at hm2
  have hdiff : u₂ x - u₂ a = t * (u₂ b - u₂ a) := by
    nlinarith only [hm2]
  calc
    (u₂ x - u₂ a) * (u₁ b - u₁ a) =
        (u₂ b - u₂ a) * (t * (u₁ b - u₁ a)) := by rw [hdiff]; ring
    _ = (u₂ b - u₂ a) * (u₁ x - u₁ a) := by rw [htD]

/-- **An affine functional that weakly respects another's order is a nonnegative affine
transform of it.** Let `X` be a nonempty convex subset of a real vector space, and let
`u₁ u₂ : X → ℝ` satisfy the affinity equation
`uₖ (t • x + (1 - t) • y) = t * uₖ x + (1 - t) * uₖ y` for `x y ∈ X` and `t ∈ [0, 1]`.
Then there are `α ≥ 0` and `β ∈ ℝ` with `u₂ = α * u₁ + β` on `X` if and only if
`u₁ x ≥ u₁ y` implies `u₂ x ≥ u₂ y` for all `x y ∈ X`.

The maps are stated as `E → ℝ` functions with all conditions restricted to `X`,
where `E` is the ambient real vector space.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
Econometrica 76(2) (2008), 263–305, https://doi.org/10.1111/j.1468-0262.2008.00834.x,
Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and
Marinacci (2004), Corollary B.3, for the proof. -/
public theorem affineOrderEquivalence
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (hs : Convex ℝ s) (hne : s.Nonempty)
    (u₁ u₂ : E → ℝ)
    (h₁ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₁ (t • x + (1 - t) • y) = t * u₁ x + (1 - t) * u₁ y)
    (h₂ : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      u₂ (t • x + (1 - t) • y) = t * u₂ x + (1 - t) * u₂ y) :
    (∃ α β : ℝ, 0 ≤ α ∧ ∀ x ∈ s, u₂ x = α * u₁ x + β) ↔
      ∀ x ∈ s, ∀ y ∈ s, u₁ y ≤ u₁ x → u₂ y ≤ u₂ x
    := by
  constructor
  · rintro ⟨α, β, hα, h⟩ x hx y hy hxy
    rw [h y hy, h x hx]
    exact add_le_add (mul_le_mul_of_nonneg_left hxy hα) le_rfl
  · intro hord
    have heq : ∀ x ∈ s, ∀ y ∈ s, u₁ x = u₁ y → u₂ x = u₂ y := by
      intro x hx y hy hxy
      exact le_antisymm (hord y hy x hx hxy.le) (hord x hx y hy hxy.ge)
    obtain ⟨a, ha⟩ := hne
    by_cases hc : ∀ x ∈ s, u₁ x = u₁ a
    · refine ⟨0, u₂ a, le_rfl, ?_⟩
      intro x hx
      simpa using heq x hx a ha (hc x hx)
    · have hex : ∃ a ∈ s, ∃ b ∈ s, u₁ a < u₁ b := by
        push Not at hc
        obtain ⟨x, hx, hxa⟩ := hc
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · exact ⟨x, hx, a, ha, hlt⟩
        · exact ⟨a, ha, x, hx, hgt⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hex
      have hpos : 0 < u₁ b - u₁ a := sub_pos.mpr hab
      let α : ℝ := (u₂ b - u₂ a) / (u₁ b - u₁ a)
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (hord b hb a ha hab.le)) hpos.le
      have hαD : α * (u₁ b - u₁ a) = u₂ b - u₂ a :=
        div_mul_cancel₀ _ (ne_of_gt hpos)
      refine ⟨α, u₂ a - α * u₁ a, hα, ?_⟩
      intro x hx
      have hcross : (u₂ x - u₂ a) * (u₁ b - u₁ a) =
          (u₂ b - u₂ a) * (u₁ x - u₁ a) := by
        by_cases hax : u₁ a ≤ u₁ x
        · by_cases hxb : u₁ x ≤ u₁ b
          · exact interpolate s hs u₁ u₂ h₁ h₂ heq ha hb hx hab hax hxb
          · exact (interpolate s hs u₁ u₂ h₁ h₂ heq ha hx hb
              (hab.trans (lt_of_not_ge hxb)) hab.le (le_of_not_ge hxb)).symm
        · have h := interpolate s hs u₁ u₂ h₁ h₂ heq hx hb ha
            ((lt_of_not_ge hax).trans hab) (le_of_not_ge hax) hab.le
          nlinarith only [h]
      have he : (u₂ x - u₂ a) * (u₁ b - u₁ a) =
          (α * (u₁ x - u₁ a)) * (u₁ b - u₁ a) := by
        calc
          _ = (u₂ b - u₂ a) * (u₁ x - u₁ a) := hcross
          _ = _ := by rw [← hαD]; ring
      have hres := mul_right_cancel₀ (ne_of_gt hpos) he
      linarith only [hres]

end Domains.Economics.AffineOrderEquivalence
