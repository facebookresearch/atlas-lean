/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Matrices
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Tactic

/-!
# Which irrational slopes give isomorphic topological groups?
-/

public noncomputable section
open Set Function Matrix Topology
namespace Topology.IrrationalSlope

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

private lemma iso_of_onto {a b : ℝ} (ha : Irrational a) (hb : Irrational b)
    (f : groupAt a →+ groupAt b) (hf : Continuous f) (onto : Surjective f) :
    ∃ e : ContinuousAddEquiv (groupAt a) (groupAt b), ∀ x, e x = f x := by
  obtain ⟨c,k,_⟩ := (scalar_to_subgroup (dense_group ha) f).mp hf
  have nz : c ≠ 0 := by
    obtain ⟨x,e⟩ := onto (coordinates hb (1,0)); have read := k x
    rw [e,coe_coordinates] at read; intro h; simp [h] at read
  have inj : Injective f := fun x y e => Subtype.ext (mul_left_cancel₀ nz
    ((k x).symm.trans ((congrArg Subtype.val e).trans (k y))))
  let e := AddEquiv.ofBijective f ⟨inj,onto⟩
  have inv (y : groupAt b) : (e.symm y).val = c⁻¹*y.val := by
    have read := k (e.symm y); change (e (e.symm y)).val = _ at read
    rw [e.apply_symm_apply] at read; rw [read,inv_mul_cancel_left₀ nz]
  refine ⟨{ e with continuous_toFun := hf,continuous_invFun := ?_ },fun _ => rfl⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun y : groupAt b => (e.symm y).val); rw [funext inv]
  exact continuous_const.mul continuous_subtype_val

lemma scale_nonzero {b : ℝ} (hb : Irrational b) {m n p q : ℤ} (h : IsUnit (m * q - n * p)) :
    (m : ℝ)+n*b ≠ 0 := by
  intro eq; have pair := injective_value hb (show value b (m,n) = value b (0,0) by
    simpa [value_read] using eq)
  have hm : m = 0 := congrArg Prod.fst pair; have hn : n = 0 := congrArg Prod.snd pair
  simp [hm,hn] at h

lemma marked_iso {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat) :
    (∃ e : ContinuousAddEquiv (groupAt a) (groupAt b), ∀ x, e x = send ha hb A x) ↔
      IsUnit A.det ∧ ((A 0 0 : ℝ)+A 1 0*b)*a = (A 0 1 : ℝ)+A 1 1*b := by
  constructor
  · rintro ⟨e,h⟩; have eq : (send ha hb A : groupAt a → groupAt b) = e := (funext h).symm
    exact ⟨(send_onto ha hb A).mp (eq ▸ e.surjective),(matrix_test ha hb A).mp (eq ▸ e.continuous)⟩
  · rintro ⟨h,k⟩; exact iso_of_onto ha hb _ ((matrix_test ha hb A).mpr k) ((send_onto ..).mpr h)

/-- **Unimodular fractional-linear slope changes classify these topological additive groups.**
For irrational $a,b$, the real subgroups $\mathbb Z+a\mathbb Z$ and $\mathbb Z+b\mathbb Z$ are
isomorphic as topological additive groups exactly when $a=(p+qb)/(m+nb)$ for integers $m,n,p,q$
with $mq-np=1$ or $-1$. The denominator is nonzero and is the real multiplier from the first
subgroup onto the second. No positivity of this multiplier or determinant is required.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
The exercise does not ask for a slope classification. -/
theorem slope_iff {a b : ℝ} (ha : Irrational a) (hb : Irrational b) :
    Nonempty (ContinuousAddEquiv (groupAt a) (groupAt b)) ↔ ∃ m n p q : ℤ,
      (m * q - n * p = 1 ∨ m * q - n * p = -1) ∧ a = (p+q*b)/(m+n*b) := by
  constructor
  · rintro ⟨e⟩; obtain ⟨A,eq⟩ := all_maps ha hb e.toAddEquiv.toAddMonoidHom
    have onto : Surjective (send ha hb A) := eq ▸ e.surjective
    have cont : Continuous (send ha hb A) := eq ▸ e.continuous
    have det := (send_onto ha hb A).mp onto; rw [det_fin_two,mul_comm (A 0 1)] at det
    refine ⟨A 0 0,A 1 0,A 0 1,A 1 1,Int.isUnit_iff.mp det,?_⟩
    rw [eq_div_iff (scale_nonzero hb det),mul_comm]; exact (matrix_test ha hb A).mp cont
  · rintro ⟨m,n,p,q,det,h⟩; let A : Mat := !![m,p;n,q]
    have du := Int.isUnit_iff.mpr det
    have onto := (send_onto ha hb A).mpr (by simpa [A,det_fin_two,mul_comm p] using du)
    have cont := (matrix_test ha hb A).mpr (by
      change ((m:ℝ)+n*b)*a = (p:ℝ)+q*b; rw [mul_comm]
      exact (eq_div_iff (scale_nonzero hb du)).mp h)
    obtain ⟨e,_⟩ := iso_of_onto ha hb _ cont onto; exact ⟨e⟩

end Topology.IrrationalSlope
