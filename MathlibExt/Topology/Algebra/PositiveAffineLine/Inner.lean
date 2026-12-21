/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Automorphisms
import Mathlib.Tactic

/-!
# Inner automorphisms and the two orientation classes
-/

public noncomputable section
open Function Real Topology
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

lemma conjugation_read (a g : Aff) : a*g*a⁻¹ = changeFrame (exp (time a)) (shift a) g := by
  let k := Units.mk0 (exp (time a)) (exp_ne_zero _)
  have e := intertwines k (shift a) g
  change realize (changeFrame (exp (time a)) (shift a) g)*realize a = realize a*realize g at e
  apply (mul_inv_eq_iff_eq_mul).mpr; apply positive_image.1
  simpa only [map_mul] using e.symm

/-- **An affine frame gives an inner automorphism exactly when its slope is positive.**
For conjugation on the positive real affine group by $x\mapsto kx+d$ with $k\ne0$, being
inner in that group is equivalent to $k>0$. An orientation-reversing frame is a continuous
automorphism but cannot be conjugation by a member of the positive group itself.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem inner_iff (k : ℝˣ) (d : ℝ) : (frame k d).toMulEquiv ∈ (MulAut.conj (G := Aff)).range ↔
    0 < k.val := by
  constructor
  · rintro ⟨a,h⟩; have e := DFunLike.congr_fun h (tr 1)
    change a*tr 1*a⁻¹ = changeFrame k d (pair 1 0) at e
    rw [conjugate_translation,change_read] at e
    have s := (pair_inj.mp e).1; simp only [mul_one,exp_zero,sub_self,mul_zero,add_zero] at s
    exact s ▸ exp_pos (time a)
  · intro pos; refine ⟨pair d (log k.val),?_⟩
    apply DFunLike.ext; intro g; change _ * g * _ = changeFrame k d g
    rw [conjugation_read]; change changeFrame (exp (log k.val)) d g = _; rw [exp_log pos]

lemma frame_chain (k j : ℝˣ) (d c : ℝ) (g : Aff) :
    frame k d (frame j c g) = frame (k*j) (k.val*c+d) g := frame_comp ..

lemma reversing_square (g : Aff) : frame (-1) 0 (frame (-1) 0 g) = g := by
  rw [frame_chain]; norm_num [frame_read,frame_id]

lemma same_orientation (j k : ℝˣ) (c d : ℝ) :
    (∃ a : Aff, ∀ g, frame j c g = a*frame k d g*a⁻¹) ↔ 0 < (j/k).val := by
  constructor
  · rintro ⟨a,h⟩; have e := h (tr 1)
    rw [conjugation_read,frame_read,frame_read,frame_comp] at e
    change changeFrame j c (pair 1 0) = changeFrame _ _ (pair 1 0) at e
    rw [change_read,change_read,pair_inj] at e
    have eq : j.val = exp (time a)*k.val := by simpa using e.1
    rw [Units.val_div_eq_div_val,eq,mul_div_cancel_right₀ _ k.ne_zero]; exact exp_pos _
  · intro pos
    let u := j/k; let v := c-u.val*d
    obtain ⟨a,ha⟩ := (inner_iff u v).mpr pos
    refine ⟨a,fun g => ?_⟩
    change _ = MulAut.conj a (frame k d g); rw [ha]; change _ = frame u v (frame k d g)
    rw [frame_chain]; simp [u,v]

end Topology.PositiveAffineLine
