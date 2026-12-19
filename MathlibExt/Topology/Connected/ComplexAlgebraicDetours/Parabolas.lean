/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Common
import Mathlib.Tactic

/-!
# Prescribing the exceptional heights by quadratic obstacles
-/

public noncomputable section
open Set AffineMap MvPolynomial
namespace Topology.ComplexAlgebraicDetours

@[expose]
def parabola (h : ℝ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {X 0 ^ 2 - X 1 - C (peak h ^ 2)}

lemma parabola_read (h : ℝ) (z : Fin 2 → ℂ) :
    z ∈ zeroLocus ℂ (parabola h) ↔ z 0 ^ 2 - z 1 = peak h ^ 2 := by
  rw [parabola, zeroLocus_span]; simp [sub_eq_zero]

private lemma peak_ne (h : ℝ) : peak h ≠ 0 ∧ peak h ≠ 1 ∧ -peak h ≠ 0 ∧ -peak h ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> have k := congrArg Complex.re e <;> norm_num [peak] at k

private lemma track_peak {t h : ℝ} : peak h ∈ track t ↔ t = h := by
  rw [hit_iff (peak_ne h).1 (peak_ne h).2.1]; norm_num [peak]

private lemma track_not_neg (t h : ℝ) : -peak h ∉ track t := by
  intro k; have bad := ((hit_iff (peak_ne h).2.2.1 (peak_ne h).2.2.2 t).mp k).1
  norm_num [peak] at bad

/-- **Translated complex parabolas can realize any prescribed set of exceptional heights.**
In the complex plane of two coordinates, mark $(0,0)$ and $(1,0)$. For each $h$ in a prescribed
set $H$ remove the parabola $z_2=z_1^2-(1/2+ih)^2$. Neither endpoint is removed. The heights
for which the marked triangular path hits the union are exactly $H$. Thus a countable family
can have a dense countable set of exceptional heights, not merely finitely many.

Source: Derived here to test the exceptional-height bound in connection with O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.26x, printed p. 80. -/
theorem prescribed (H : Set ℝ) :
    let x : Fin 2 → ℂ := ![0, 0]
    let y : Fin 2 → ℂ := ![1, 0]
    let I := fun h : H => parabola h.val
    (∀ h : H, x ∉ zeroLocus ℂ (I h) ∧ y ∉ zeroLocus ℂ (I h)) ∧ blocked I x y = H := by
  intro x y I
  have slice (w : ℂ) (h : H) : lineMap x y w ∈ zeroLocus ℂ (I h) ↔
      w = peak h.val ∨ w = -peak h.val := by
    rw [parabola_read]; simp [x, y, lineMap_apply_module', sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h; constructor
    · intro hit; have k := (slice 0 h).mp (by simpa using hit)
      exact k.elim (peak_ne h.val).1.symm (peak_ne h.val).2.2.1.symm
    · intro hit; have k := (slice 1 h).mp (by simpa using hit)
      exact k.elim (peak_ne h.val).2.1.symm (peak_ne h.val).2.2.2.symm
  · ext t; constructor
    · rintro ⟨p, hp, obs⟩; rw [trace] at hp; obtain ⟨w, hw, rfl⟩ := hp
      obtain ⟨h, hh⟩ := mem_iUnion.mp obs; rcases (slice w h).mp hh with e | e
      · rw [e] at hw; exact (track_peak.mp hw) ▸ h.property
      · exact (track_not_neg t h (e ▸ hw)).elim
    · intro ht; let h : H := ⟨t, ht⟩
      refine ⟨lineMap x y (peak t), ?_, mem_iUnion.mpr ⟨h, (slice _ h).mpr (Or.inl rfl)⟩⟩
      rw [trace]; exact mem_image_of_mem _ (track_peak.mpr rfl)

end Topology.ComplexAlgebraicDetours
