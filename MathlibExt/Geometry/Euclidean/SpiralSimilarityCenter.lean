/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The center of a spiral similarity

We use complex coordinates based at the intersection of the two secants. In this coordinate
system the equations of circles through the origin become real-linear equations on the
reciprocal of a nonzero point. Solving those equations gives the spiral-similarity identity.

See Y. Zhao, *Cyclic quadrilaterals: the big picture*, §4, Facts 4–6, and *Lemmas in Euclidean
Geometry*, Lemma 3, and K. S. Kedlaya, *Geometry Unbound*, §3.3.
-/

public section

open scoped ComplexConjugate

namespace Complex

private def radialDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private lemma radialDet_eq_conj_mul_im (a b : ℂ) : radialDet a b = (conj a * b).im := by
  simp only [radialDet, mul_im, conj_re, conj_im]
  ring

private def circleEquation (u z : ℂ) : Prop :=
  normSq z = 2 * (u.re * z.re + u.im * z.im)

private lemma circleEquation_iff (u z : ℂ) :
    circleEquation u z ↔ dist z u = dist 0 u := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, Complex.sq_norm,
    Complex.sq_norm]
  simp only [circleEquation, normSq_apply, sub_re, sub_im, zero_re, zero_im]
  constructor <;> intro h <;> nlinarith

private lemma circleEquation_shift (x u z : ℂ) :
    circleEquation (u - x) (z - x) ↔ dist z u = dist x u := by
  rw [circleEquation_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  rw [show z - x - (u - x) = z - u by abel, show 0 - (u - x) = x - u by abel]

private lemma radialDet_inv_ne_zero {a b : ℂ} (h : radialDet a b ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) : radialDet a⁻¹ b⁻¹ ≠ 0 := by
  intro he
  simp only [radialDet, inv_re, inv_im] at he
  field_simp [mt normSq_eq_zero.mp ha, mt normSq_eq_zero.mp hb] at he
  apply h
  unfold radialDet
  linear_combination -he

private lemma radial_coordinates {a b : ℂ} (hn : radialDet a b ≠ 0) (z : ℂ) :
    ∃ s t : ℝ, z = s • a + t • b := by
  refine ⟨radialDet z b / radialDet a b, radialDet a z / radialDet a b, ?_⟩
  apply Complex.ext
  · simp only [add_re, Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff hn).2
    unfold radialDet
    ring
  · simp only [add_im, Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff hn).2
    unfold radialDet
    ring

private def inverseLine (u w : ℂ) : ℝ := 2 * (u * w).re

private lemma inverseLine_coords (p a b : ℂ) (s t : ℝ) :
    inverseLine p (s • a + t • b) = s * inverseLine p a + t * inverseLine p b := by
  simp only [inverseLine, mul_re, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im]
  ring

private lemma inverseLine_smul_left (p w : ℂ) (s : ℝ) :
    inverseLine (s • p) w = s * inverseLine p w := by
  simp only [inverseLine, mul_re, Complex.smul_re, Complex.smul_im]
  ring

private lemma inverseLine_circle {u z : ℂ} (h : circleEquation u z) (hz : z ≠ 0) :
    inverseLine u z⁻¹ = 1 := by
  simp only [inverseLine, mul_re, inv_re, inv_im]
  field_simp [mt normSq_eq_zero.mp hz]
  unfold circleEquation at h
  linear_combination -h

private lemma inverseLine_circle_scale {u z : ℂ} {s : ℝ} (h : circleEquation u (s • z))
    (hs : s ≠ 0) (hz : z ≠ 0) : inverseLine u z⁻¹ = s := by
  unfold circleEquation at h
  simp only [normSq_apply, Complex.smul_re, Complex.smul_im] at h
  have he : s * (2 * (u.re * z.re + u.im * z.im) - s * (z.re * z.re + z.im * z.im)) = 0 := by
    linear_combination -h
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)
  simp only [inverseLine, mul_re, inv_re, inv_im]
  field_simp [mt normSq_eq_zero.mp hz]
  rw [normSq_apply]
  linear_combination he'

private lemma circleEquation_frame {a b : ℂ} (h : radialDet a b ≠ 0) :
    ∃ u : ℂ, circleEquation u a ∧ circleEquation u b := by
  let u : ℂ := ⟨(normSq a * b.im - a.im * normSq b) / (2 * radialDet a b),
    (a.re * normSq b - normSq a * b.re) / (2 * radialDet a b)⟩
  refine ⟨u, ?_, ?_⟩ <;> unfold circleEquation <;> dsimp only [u] <;>
    field_simp [h] <;> unfold radialDet <;> ring

private lemma radialDet_scale (a b : ℂ) (s t : ℝ) :
    radialDet (s • a) (t • b) = s * t * radialDet a b := by
  simp only [radialDet, Complex.smul_re, Complex.smul_im]
  ring

private lemma spiral_product {a b o u v : ℂ} {α β : ℝ} (hd : radialDet a b ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ho : o ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (ua : circleEquation u a) (ub : circleEquation u b) (uo : circleEquation u o)
    (vc : circleEquation v (α • a)) (vd : circleEquation v (β • b))
    (vo : circleEquation v o) :
    ((α : ℂ) * a - o) * (b - o) = ((β : ℂ) * b - o) * (a - o) := by
  obtain ⟨s, t, hw⟩ := radial_coordinates (radialDet_inv_ne_zero hd ha hb) o⁻¹
  have hu := inverseLine_circle uo ho
  have hv := inverseLine_circle vo ho
  simp only [hw, inverseLine_coords, inverseLine_circle ua ha, inverseLine_circle ub hb,
    mul_one] at hu
  simp only [hw, inverseLine_coords, inverseLine_circle_scale vc hα ha,
    inverseLine_circle_scale vd hβ hb] at hv
  have hs : (α - β) * s = 1 - β := by linear_combination hv - β * hu
  have ht : (α - β) * t = α - 1 := by linear_combination α * hu - hv
  have hs' : ((α : ℂ) - (β : ℂ)) * (s : ℂ) = 1 - (β : ℂ) := by exact_mod_cast hs
  have ht' : ((α : ℂ) - (β : ℂ)) * (t : ℂ) = (α : ℂ) - 1 := by exact_mod_cast ht
  have hrec : ((α : ℂ) - (β : ℂ)) * o⁻¹ =
      (1 - (β : ℂ)) * a⁻¹ + ((α : ℂ) - 1) * b⁻¹ := by
    rw [hw, Complex.real_smul, Complex.real_smul]
    linear_combination a⁻¹ * hs' + b⁻¹ * ht'
  have hprod : ((α : ℂ) - (β : ℂ)) * a * b =
      ((1 - (β : ℂ)) * b + ((α : ℂ) - 1) * a) * o := by
    calc
      _ = (((α : ℂ) - (β : ℂ)) * o⁻¹) * (a * b * o) := by
        calc
          _ = ((α : ℂ) - (β : ℂ)) * a * b * (o * o⁻¹) := by
            rw [mul_inv_cancel₀ ho, mul_one]
          _ = _ := by ring
      _ = _ := by
        rw [hrec]
        linear_combination (1 - (β : ℂ)) * b * o * mul_inv_cancel₀ ha +
          ((α : ℂ) - 1) * a * o * mul_inv_cancel₀ hb
  linear_combination hprod

private lemma spiral_maps {A B C D O : ℂ} (ha : O ≠ A)
    (hp : (C - O) * (B - O) = (D - O) * (A - O)) :
    O + (C - O) / (A - O) * (A - O) = C ∧
      O + (C - O) / (A - O) * (B - O) = D ∧
      O + (B - O) / (A - O) * (A - O) = B ∧
      O + (B - O) / (A - O) * (C - O) = D := by
  have hn : A - O ≠ 0 := sub_ne_zero.mpr ha.symm
  have h₁ : (C - O) / (A - O) * (B - O) = D - O := by
    rw [div_mul_eq_mul_div, div_eq_iff hn]
    exact hp
  have h₂ : (B - O) / (A - O) * (C - O) = D - O := by
    rw [div_mul_eq_mul_div, div_eq_iff hn, mul_comm (B - O) (C - O)]
    exact hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hn]; abel
  · rw [h₁]; abel
  · rw [div_mul_cancel₀ _ hn]; abel
  · rw [h₂]; abel

/-- **Center of a spiral similarity.** Let the secants `AC` and `BD` meet at `X`, with
`(conj (A - X) * (B - X)).im ≠ 0` (the oriented real determinant of their directions).
Suppose `C - X = α • (A - X)` and `D - X = β • (B - X)` for real `α, β`, neither zero nor
one. Then there are circle centers `U` and `V` with `dist A U = dist B U = dist X U` and
`dist C V = dist D V = dist X V`, respectively.

For any such centers, if `O ≠ X` lies on both circles, then `O` is distinct from all four
vertices and `(C - O) * (B - O) = (D - O) * (A - O)`. The map
`z ↦ O + (C - O) / (A - O) * (z - O)` sends `A, B` to `C, D` respectively, and
`z ↦ O + (B - O) / (A - O) * (z - O)` sends `A, C` to `B, D` respectively.

If the circles are tangent at `X`, expressed by `V - X = l • (U - X)` for some real `l`,
then `α = β`, the homothety `z ↦ X + α • (z - X)` sends `A, B` to `C, D`,
and `D - C = α • (B - A)`. -/
lemma spiral_similarity_center {A B C D X : ℂ} {α β : ℝ}
    (harea : (conj (A - X) * (B - X)).im ≠ 0)
    (hc : C - X = α • (A - X)) (he : D - X = β • (B - X))
    (hα : α ≠ 0) (hβ : β ≠ 0) (hα₁ : α ≠ 1) (hβ₁ : β ≠ 1) :
    (∃ U : ℂ, dist A U = dist X U ∧ dist B U = dist X U) ∧
      (∃ V : ℂ, dist C V = dist X V ∧ dist D V = dist X V) ∧
      (∀ U V O : ℂ, dist A U = dist X U → dist B U = dist X U →
        dist C V = dist X V → dist D V = dist X V →
        dist O U = dist X U → dist O V = dist X V → O ≠ X →
        O ≠ A ∧ O ≠ B ∧ O ≠ C ∧ O ≠ D ∧
        (C - O) * (B - O) = (D - O) * (A - O) ∧
        O + (C - O) / (A - O) * (A - O) = C ∧
        O + (C - O) / (A - O) * (B - O) = D ∧
        O + (B - O) / (A - O) * (A - O) = B ∧
        O + (B - O) / (A - O) * (C - O) = D) ∧
      (∀ U V : ℂ, dist A U = dist X U → dist B U = dist X U →
        dist C V = dist X V → dist D V = dist X V →
        (∃ l : ℝ, V - X = l • (U - X)) →
        α = β ∧ X + α • (A - X) = C ∧ X + α • (B - X) = D ∧ D - C = α • (B - A)) := by
  have hd : radialDet (A - X) (B - X) ≠ 0 := by
    rwa [radialDet_eq_conj_mul_im]
  have ha : A - X ≠ 0 := by
    intro h
    apply hd
    simp [h, radialDet]
  have hb : B - X ≠ 0 := by
    intro h
    apply hd
    simp [h, radialDet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨u, h₁, h₂⟩ := circleEquation_frame hd
    refine ⟨u + X, (circleEquation_shift X (u + X) A).1 ?_,
      (circleEquation_shift X (u + X) B).1 ?_⟩
    · rwa [add_sub_cancel_right]
    · rwa [add_sub_cancel_right]
  · have hdet : radialDet (C - X) (D - X) ≠ 0 := by
      rw [hc, he, radialDet_scale]
      exact mul_ne_zero (mul_ne_zero hα hβ) hd
    obtain ⟨v, h₁, h₂⟩ := circleEquation_frame hdet
    refine ⟨v + X, (circleEquation_shift X (v + X) C).1 ?_,
      (circleEquation_shift X (v + X) D).1 ?_⟩
    · rwa [add_sub_cancel_right]
    · rwa [add_sub_cancel_right]
  · intro U V O hAU hBU hCV hDV hOU hOV hOX
    have ua := (circleEquation_shift X U A).2 hAU
    have ub := (circleEquation_shift X U B).2 hBU
    have uo := (circleEquation_shift X U O).2 hOU
    have vc := (circleEquation_shift X V C).2 hCV
    have vd := (circleEquation_shift X V D).2 hDV
    have vo := (circleEquation_shift X V O).2 hOV
    rw [hc] at vc
    rw [he] at vd
    have ho := sub_ne_zero.mpr hOX
    have oa : O ≠ A := by
      intro h
      have h₁ := inverseLine_circle vo ho
      rw [h] at h₁
      exact hα₁ ((inverseLine_circle_scale vc hα ha).symm.trans h₁)
    have ob : O ≠ B := by
      intro h
      have h₁ := inverseLine_circle vo ho
      rw [h] at h₁
      exact hβ₁ ((inverseLine_circle_scale vd hβ hb).symm.trans h₁)
    have oc : O ≠ C := by
      intro h
      have h₁ := uo
      rw [h, hc] at h₁
      exact hα₁ ((inverseLine_circle_scale h₁ hα ha).symm.trans (inverseLine_circle ua ha))
    have od : O ≠ D := by
      intro h
      have h₁ := uo
      rw [h, he] at h₁
      exact hβ₁ ((inverseLine_circle_scale h₁ hβ hb).symm.trans (inverseLine_circle ub hb))
    have hp := spiral_product hd ha hb ho hα hβ ua ub uo vc vd vo
    rw [← Complex.real_smul, ← Complex.real_smul, ← hc, ← he,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right] at hp
    exact ⟨oa, ob, oc, od, hp, spiral_maps oa hp⟩
  · intro U V hAU hBU hCV hDV hT
    obtain ⟨l, hl⟩ := hT
    have h₁ := (circleEquation_shift X V C).2 hCV
    have h₂ := (circleEquation_shift X V D).2 hDV
    rw [hc] at h₁
    rw [he] at h₂
    have hα' := inverseLine_circle_scale h₁ hα ha
    have hβ' := inverseLine_circle_scale h₂ hβ hb
    rw [hl, inverseLine_smul_left,
      inverseLine_circle ((circleEquation_shift X U A).2 hAU) ha, mul_one] at hα'
    rw [hl, inverseLine_smul_left,
      inverseLine_circle ((circleEquation_shift X U B).2 hBU) hb, mul_one] at hβ'
    have h := hα'.symm.trans hβ'
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [← hc]; abel
    · rw [h, ← he]; abel
    · rw [← sub_sub_sub_cancel_right D C X, he, hc, ← h, ← smul_sub,
        sub_sub_sub_cancel_right]

end Complex
