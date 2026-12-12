/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.DiploidLikelihood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Two-population reparametrizations and boundary anchors

After pure rows force row sums one, an admissible two-population change has
matrix `[[1−a,a],[b,1−b]]`. Swapping the output labels reverses the determinant;
the positive-determinant chart is therefore sufficient for testing rigidity.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.2 (corrected).
-/

@[expose] public section

open Set

namespace Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- A boundary anchor for the first of two designated populations. An anchor
for the second population swaps the arguments. Two anchors on only the first
population cannot replace a second-population anchor.

Derived here from the actual inverse-frequency inequalities.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Corollary 5.2. -/
def Anchor (u v : ℝ) : Prop := (u = 0 ∧ 0 < v) ∨ (u = 1 ∧ v < 1)

/-- The first ancestry coordinate after the two-population row change.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Corollary 5.2, Eq. (3). -/
noncomputable def shiftedAncestry (a b q : ℝ) : ℝ := (1 - a - b) * q + b

/-- The two marker coordinates after multiplying by the inverse two-by-two
matrix. The formula is used only when its determinant is nonzero.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Corollary 5.2, Eq. (4). -/
noncomputable def inverseMarker (a b u v : ℝ) : ℝ × ℝ :=
  (((1 - b) * u - a * v) / (1 - a - b), ((1 - a) * v - b * u) / (1 - a - b))

/-- Admissibility in the positive-determinant chart. Ancestry is represented
by its first coordinate with its complement as the second coordinate.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Eqs. (2)–(4). -/
def OrientedAdmissible {I J : Type*} (q : I → ℝ) (u v : J → ℝ) (a b : ℝ) : Prop :=
  0 < 1 - a - b ∧ (∀ i, shiftedAncestry a b (q i) ∈ Icc 0 1) ∧
    ∀ j, (inverseMarker a b (u j) (v j)).1 ∈ Icc 0 1 ∧
      (inverseMarker a b (u j) (v j)).2 ∈ Icc 0 1

/-- The two-population transformed success value is unchanged for each cell.

Derived here by multiplying out the explicit inverse, away from determinant zero.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Eq. (1), proof of Corollary 5.2. -/
theorem shifted_success (a b q u v : ℝ) (h : 1 - a - b ≠ 0) :
    shiftedAncestry a b q * (inverseMarker a b u v).1 +
      (1 - shiftedAncestry a b q) * (inverseMarker a b u v).2 = q * u + (1 - q) * v := by
  unfold shiftedAncestry inverseMarker
  field_simp [h]
  ring

/-- A distinct endpoint frequency in population one forces the oriented
change's first off-diagonal coordinate to be nonpositive.

Derived here using nonnegativity at the zero anchor and the upper bound at
any one anchor. The corresponding second-population statement swaps labels.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Corollary 5.2. -/
theorem firstAnchor_nonpos {a b u v : ℝ} (hD : 0 < 1 - a - b) (huv : Anchor u v)
    (hi : (inverseMarker a b u v).1 ∈ Icc 0 1) : a ≤ 0 := by
  rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · have h := (le_div_iff₀ hD).mp hi.1
    by_contra! ha
    nlinarith [mul_pos ha hv]
  · have h := (div_le_iff₀ hD).mp hi.2
    by_contra! ha
    nlinarith [mul_pos ha (sub_pos.mpr hv)]

/-- Pure rows plus an anchor for each population force the identity in the
positive-determinant chart. The other orientation corresponds to swapping labels.

Derived here from the oriented inequalities. This is the corrected sufficient
half of Corollary 5.2, not the printed criterion with two population-one anchors.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, proof of Corollary 5.2. -/
theorem pure_anchored_rigid {I J : Type*} (q : I → ℝ) (u v : J → ℝ)
    (h0 : ∃ i, q i = 0) (h1 : ∃ i, q i = 1)
    (hu : ∃ j, Anchor (u j) (v j)) (hv : ∃ j, Anchor (v j) (u j))
    {a b : ℝ} (h : OrientedAdmissible q u v a b) : a = 0 ∧ b = 0 := by
  rcases h0 with ⟨i₀, hi₀⟩
  rcases h1 with ⟨i₁, hi₁⟩
  rcases hu with ⟨j₀, hj₀⟩
  rcases hv with ⟨j₁, hj₁⟩
  have hb0 : 0 ≤ b := by simpa [hi₀, shiftedAncestry] using (h.2.1 i₀).1
  have ha0 : 0 ≤ a := by
    have hrow := (h.2.1 i₁).2
    rw [hi₁, shiftedAncestry, mul_one] at hrow
    linarith
  have ha := firstAnchor_nonpos h.1 hj₀ (h.2.2 j₀).1
  have hswap : (inverseMarker b a (v j₁) (u j₁)).1 = (inverseMarker a b (u j₁) (v j₁)).2 := by
    unfold inverseMarker
    rw [show 1 - b - a = 1 - a - b by ring]
  have hb := firstAnchor_nonpos (a := b) (b := a) (by linarith [h.1]) hj₁
    (hswap ▸ (h.2.2 j₁).2)
  exact ⟨le_antisymm ha ha0, le_antisymm hb hb0⟩

private theorem finite_positive_lower {J : Type*} [Finite J] (r : J → ℝ)
    (h : ∀ j, 0 < r j) : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ j, δ ≤ r j := by
  classical
  let inst := Fintype.ofFinite J
  have finite : ∀ S : Finset J, ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ j ∈ S, δ ≤ r j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
    | insert j S hj ih =>
      obtain ⟨δ, hδ, hδ₁, hS⟩ := ih
      refine ⟨min δ (r j), lt_min hδ (h j), (min_le_left _ _).trans hδ₁, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hS _ hu)
  obtain ⟨δ, hd, h₁, h₂⟩ := finite Finset.univ
  exact ⟨δ, hd, h₁, fun j => h₂ j (Finset.mem_univ _)⟩

private theorem swap_oriented {I J : Type*} {q : I → ℝ} {u v : J → ℝ} {a b : ℝ}
    (h : OrientedAdmissible (fun i => 1 - q i) v u b a) : OrientedAdmissible q u v a b := by
  refine ⟨by linarith [h.1], ?_, ?_⟩
  · intro i
    have hi := h.2.1 i
    have eqR : shiftedAncestry b a (1 - q i) = 1 - shiftedAncestry a b (q i) := by
      unfold shiftedAncestry
      ring
    rw [eqR] at hi
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · intro j
    have he : inverseMarker b a (v j) (u j) =
        ((inverseMarker a b (u j) (v j)).2, (inverseMarker a b (u j) (v j)).1) := by
      unfold inverseMarker
      rw [show 1 - b - a = 1 - a - b by ring]
    have h' := h.2.2 j
    rw [he] at h'
    exact ⟨h'.2, h'.1⟩

/-- If the first population has no endpoint anchor, a positive first-axis
perturbation is admissible. Finiteness provides a uniform positive margin at
the interior marker coordinates.

Derived here by exhibiting a feasible perturbation, rather than assuming
that every saturated coordinate constrains both directions of the change.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, converse of Corollary 5.2, corrected. -/
theorem no_first_anchor_perturbation {I J : Type*} [Finite J]
    (q : I → ℝ) (u v : J → ℝ) (hq : ∀ i, q i ∈ Icc 0 1)
    (hu : ∀ j, u j ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1)
    (ha : ¬ ∃ j, Anchor (u j) (v j)) : ∃ a > (0 : ℝ), OrientedAdmissible q u v a 0 := by
  let r j := if u j = 0 ∨ u j = 1 then 1 else min (u j) (1 - u j)
  have hr (j : J) : 0 < r j := by
    by_cases h : u j = 0 ∨ u j = 1
    · simp [r, h]
    · push Not at h
      simp only [r, ite_eq_right (show ¬ (u j = 0 ∨ u j = 1) from fun hp => hp.elim h.1 h.2)]
      exact lt_min ((hu j).1.lt_of_ne h.1.symm) (sub_pos.mpr ((hu j).2.lt_of_ne h.2))
  obtain ⟨δ, hδ, hδ₁, hδr⟩ := finite_positive_lower r hr
  let a := δ / 2
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hd : 0 < 1 - a := sub_pos.mpr ha1
  have haj (j : J) : a ≤ r j := (show a ≤ δ by dsimp [a]; linarith).trans (hδr j)
  refine ⟨a, ha0, by simpa using hd, ?_, ?_⟩
  · intro i
    simpa [shiftedAncestry] using
      (show (1 - a) * q i ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg hd.le (hq i).1,
        (mul_le_of_le_one_right hd.le (hq i).2).trans (by linarith)⟩)
  · intro j
    have hb₀ (h : u j = 0) : v j = 0 := by
      by_contra hn
      exact ha ⟨j, Or.inl ⟨h, (hv j).1.lt_of_ne fun h => hn h.symm⟩⟩
    have hb₁ (h : u j = 1) : v j = 1 := by
      by_contra hn
      exact ha ⟨j, Or.inr ⟨h, (hv j).2.lt_of_ne hn⟩⟩
    have h0 : a * v j ≤ u j := by
      by_cases h : u j = 0
      · simp [h, hb₀ h]
      by_cases h' : u j = 1
      · simpa [h', hb₁ h'] using ha1.le
      exact (mul_le_of_le_one_right ha0.le (hv j).2).trans
        ((by simpa [r, h, h'] using haj j : a ≤ min (u j) (1 - u j)).trans (min_le_left _ _))
    have h1 : a * (1 - v j) ≤ 1 - u j := by
      by_cases h : u j = 0
      · simpa [h, hb₀ h] using ha1.le
      by_cases h' : u j = 1
      · simp [h', hb₁ h']
      exact (mul_le_of_le_one_right ha0.le (by linarith [ (hv j).1 ])).trans
        ((by simpa [r, h, h'] using haj j : a ≤ min (u j) (1 - u j)).trans (min_le_right _ _))
    have h2 : (u j - a * v j) / (1 - a) ≤ 1 :=
      (div_le_iff₀ hd).2 (by nlinarith)
    simpa [inverseMarker, hd.ne'] using
      (show (u j - a * v j) / (1 - a) ∈ Icc (0 : ℝ) 1 ∧ v j ∈ Icc (0 : ℝ) 1 from
        ⟨⟨div_nonneg (sub_nonneg.mpr h0) hd.le, h2⟩, hv j⟩)

/-- If no pure row of the first ancestry type appears, a small negative
first-axis perturbation remains admissible even at marker boundaries.

Derived here by expanding the first ancestry coordinate slightly and taking
a convex average of the two allele frequencies in the inverse change.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, converse of Corollary 5.2, corrected. -/
theorem no_pure_one_perturbation {I J : Type*} [Finite I]
    (q : I → ℝ) (u v : J → ℝ) (hq : ∀ i, q i ∈ Icc 0 1)
    (hu : ∀ j, u j ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1)
    (ha : ¬ ∃ i, q i = 1) : ∃ a < (0 : ℝ), OrientedAdmissible q u v a 0 := by
  have hr i : 0 < 1 - q i := sub_pos.mpr ((hq i).2.lt_of_ne fun h => ha ⟨i, h⟩)
  obtain ⟨δ, hd, _, hdq⟩ := finite_positive_lower (fun i => 1 - q i) hr
  have h1 : 0 < 1 + δ := by linarith
  refine ⟨-δ, neg_neg_of_pos hd, by simpa using h1, ?_, ?_⟩
  · intro i
    have hmul := mul_le_of_le_one_right hd.le (hq i).2
    have hb : (1 + δ) * q i ≤ 1 := by nlinarith [hdq i]
    simpa [shiftedAncestry] using
      (show (1 + δ) * q i ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg h1.le (hq i).1, hb⟩)
  · intro j
    have h0 := add_nonneg (hu j).1 (mul_nonneg hd.le (hv j).1)
    have h2 := mul_le_of_le_one_right hd.le (hv j).2
    have h3 : (u j + δ * v j) / (1 + δ) ≤ 1 := (div_le_iff₀ h1).2 (by linarith [(hu j).2])
    simpa [inverseMarker, h1.ne', sub_eq_add_neg, neg_mul] using
      (show (u j + δ * v j) / (1 + δ) ∈ Icc (0 : ℝ) 1 ∧ v j ∈ Icc (0 : ℝ) 1 from
        ⟨⟨div_nonneg h0 h1.le, h3⟩, hv j⟩)

/-- In the oriented chart, rigidity is equivalent to having each pure row
and an endpoint anchor for each population. A missing condition gives an
explicit positive- or negative-axis perturbation on finite data.

Derived here by combining the four perturbation directions with the two
boundary inequalities in the corrected sufficient direction.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.2 (corrected). -/
theorem oriented_rigidity_iff {I J : Type*} [Finite I] [Finite J]
    (q : I → ℝ) (u v : J → ℝ) (hq : ∀ i, q i ∈ Icc 0 1)
    (hu : ∀ j, u j ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1) :
    (∀ a b, OrientedAdmissible q u v a b → a = 0 ∧ b = 0) ↔
      (∃ i, q i = 0) ∧ (∃ i, q i = 1) ∧ (∃ j, Anchor (u j) (v j)) ∧
        (∃ j, Anchor (v j) (u j)) := by
  classical
  constructor
  · intro h
    have hq' (i : I) : 1 - q i ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hq i).2], by linarith [(hq i).1]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hn
      have hn' : ¬ ∃ i, 1 - q i = 1 := fun ⟨i, hi⟩ => hn ⟨i, by linarith⟩
      obtain ⟨b, hb, had⟩ := no_pure_one_perturbation _ _ _ hq' hv hu hn'
      exact hb.ne (h 0 b (swap_oriented had)).2
    · by_contra hn
      obtain ⟨a, ha, had⟩ := no_pure_one_perturbation _ _ _ hq hu hv hn
      exact ha.ne (h a 0 had).1
    · by_contra hn
      obtain ⟨a, ha, had⟩ := no_first_anchor_perturbation _ _ _ hq hu hv hn
      exact ha.ne' (h a 0 had).1
    · by_contra hn
      obtain ⟨b, hb, had⟩ := no_first_anchor_perturbation _ _ _ hq' hv hu hn
      exact hb.ne' (h 0 b (swap_oriented had)).2
  · rintro ⟨h0, h1, hu', hv'⟩ a b h
    exact pure_anchored_rigid q u v h0 h1 hu' hv' h

/-- Distinct columns at one known marker suffice to distinguish the scalar
ancestry coordinate of a two-population individual, including pure endpoints.

Derived here by cancelling the nonzero frequency contrast. This is a finite
identifiability fact, not the positive average KL condition for consistency.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, discussion after Corollary 5.10. -/
theorem ancestry_eq_of_one_marker {q r u v : ℝ} (h : u ≠ v)
    (he : q * u + (1 - q) * v = r * u + (1 - r) * v) : q = r := by
  have hz : (q - r) * (u - v) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h))

end Domains.Biology.PopulationGenetics.AdmixtureMLE
