/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Seams
import Mathlib.Tactic

/-!
# The actual discontinuity sets of modular addition and negation
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1

lemma turn_wrapped (k c : ℝ) (x : W) : uncut (wrapped k c x) = turn (k * x.val + c) := by
  change turn (wrapped k c x).val = _; rw [wrapped_read, ← coord_turn, turn_coord]

lemma power_read (k : ℤ) (c : ℝ) (x : W) : uncut (wrapped k c x) = k • uncut x + turn c := by
  rw [turn_wrapped]; change ((↑((k: ℝ) * x.val + c)) : UnitAddCircle) = _
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]; rfl

@[expose]
def plus (p : W × W) : W := wrapped 1 p.2.val p.1
@[expose]
def minus : W → W := wrapped (-1) 0

lemma plus_read (p : W × W) : (plus p).val = Int.fract (p.1.val + p.2.val) := by
  simp [plus, wrapped_read]
lemma plus_mark (u v : W) : uncut (plus (u, v)) = uncut u + uncut v := by
  change uncut (wrapped 1 v.val u) = _
  rw [turn_wrapped, one_mul]; rfl
lemma minus_mark (x : W) : uncut (minus x) = -uncut x := by
  rw [minus, turn_wrapped, neg_one_mul, add_zero]; rfl

lemma minus_read (x : W) : (minus x).val = if x.val = 0 then 0 else 1 - x.val := by
  change (wrapped (-1) 0 x).val = _; rw [wrapped_read, neg_one_mul, add_zero]
  by_cases h : x.val = 0
  · simp [h]
  · have nz : Int.fract x.val ≠ 0 := by rwa [Int.fract_eq_self.mpr x.property]
    rw [ite_eq_right (fun e => (h e).elim), Int.fract_neg nz, Int.fract_eq_self.mpr x.property]

/-- **Modular addition on the half-open interval is discontinuous exactly along the sum-one seam.**
In the product of two usual copies of $[0,1)$, addition modulo one is continuous at $(x,y)$
if and only if $x+y\ne1$. In particular, it is jointly continuous at $(0,0)$ even though it
is not continuous on the product.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem addition_locus (x y : W) : ContinuousAt plus (x, y) ↔ x.val + y.val ≠ 1 := by
  constructor
  · intro c e; have t : ContinuousAt (wrapped 1 y.val) x :=
      c.comp (f := fun u : W => (u, y)) (continuous_id.prodMk continuous_const).continuousAt
    rcases (affine_locus ..).mp t with zero | out | ⟨hx, _⟩
    · norm_num at zero
    · exact out 1 (by simpa using e)
    · linarith [y.property.2]
  · intro ne; apply IsInducing.subtypeVal.continuousAt_iff.mpr
    let s (p : W × W) := p.1.val + p.2.val
    have c : Continuous s := (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
    change ContinuousAt (fun p : W × W => (plus p).val) (x, y); simp_rw [plus_read]
    by_cases low : s (x, y) < 1
    · have ev : (fun p : W × W => Int.fract (s p)) =ᶠ[𝓝 (x, y)] s := by
        filter_upwards [(c.tendsto _ (Iio_mem_nhds low))] with p hp
        exact Int.fract_eq_self.mpr ⟨add_nonneg p.1.property.1 p.2.property.1, hp⟩
      exact c.continuousAt.congr_of_eventuallyEq ev
    · have left : 1 < s (x, y) := lt_of_le_of_ne (le_of_not_gt low) (Ne.symm ne)
      have right : s (x, y) < 2 := by dsimp [s]; linarith [x.property.2, y.property.2]
      have notInt : s (x, y) ≠ (⌊s (x, y)⌋ : ℝ) := by
        intro h; rw [h] at left right
        have a : (1: ℤ) < ⌊s (x, y)⌋ := by exact_mod_cast left
        have b : ⌊s (x, y)⌋ < (2: ℤ) := by exact_mod_cast right
        omega
      exact (continuousAt_fract notInt).comp (f := s) c.continuousAt

/-- **Inversion in half-open circle coordinates is continuous exactly away from zero.**
The additive inverse sends zero to zero and a positive representative $x$ to $1-x$. With the
ordinary half-open interval topology it is continuous at each positive representative and
discontinuous at zero.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem inverse_locus (x : W) : ContinuousAt minus x ↔ x.val ≠ 0 := by
  rw [minus, affine_locus]; constructor
  · rintro (z | out | ⟨_, h⟩)
    · norm_num at z
    · intro hx; exact out 0 (by simp [hx])
    · norm_num at h
  · intro ne; right; left; intro n e
    have pos := lt_of_le_of_ne x.property.1 (Ne.symm ne)
    have a : (-1: ℤ) < n := by exact_mod_cast (show (-1: ℝ) < n by linarith [x.property.2])
    have b : n < (0: ℤ) := by exact_mod_cast (show (n: ℝ) < 0 by linarith)
    omega

lemma cut_not_group : ¬ @IsTopologicalAddGroup UnitAddCircle cut _ := by
  let := cut; intro g
  have c : Continuous minus := (window.continuous.comp (continuous_neg.comp uncut_cut)).congr
    (fun x => by
      apply window.symm.injective
      change window.symm (window (-uncut x)) = window.symm (minus x)
      rw [window.symm_apply_apply, window_back, minus_mark])
  exact (inverse_locus ⟨0, by simp⟩).mp c.continuousAt rfl

end Topology.CutCircle
