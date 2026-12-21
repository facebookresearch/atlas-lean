/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# Invariant coordinates on the translation torus
-/

public noncomputable section
open Set Complex Metric Topology Function
namespace Topology.RectangleReflections

/-- The closed unit ball of `ℝ × ℝ`, which is the square $[-1,1]^2$ for the sup norm. -/
@[expose]
def board := closedBall (0 : ℝ × ℝ) 1

/-- The points $((x,y),z)$ with $(x,y)$ in `board` and $z^2=(1-x^2)(1-y^2)$. -/
@[expose]
def pillow : Set ((ℝ × ℝ) × ℝ) := {v | v.1 ∈ board ∧
  v.2^2 = (1-v.1.1^2)*(1-v.1.2^2)}

lemma board_iff (x : ℝ × ℝ) : x ∈ board ↔ |x.1| ≤ 1 ∧ |x.2| ≤ 1 := by
  rw [board,mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]; rfl

lemma circle_sq (z : Circle) : z.val.re^2 + z.val.im^2 = 1 := by
  simpa [Complex.normSq_apply,sq] using z.normSq_coe

/-- The point $((\operatorname{re}u,\operatorname{re}v),\operatorname{im}u\cdot\operatorname{im}v)$
of `pillow` attached to a pair $(u,v)$ of unit complex numbers. -/
@[expose]
def marks (p : Circle × Circle) : pillow :=
  ⟨((p.1.val.re,p.2.val.re),p.1.val.im*p.2.val.im),by
    refine ⟨(board_iff _).mpr ⟨?_,?_⟩,?_⟩
    · simpa using abs_re_le_norm p.1.val
    · simpa using abs_re_le_norm p.2.val
    · change (_*_)^2 = (1-_^2)*(1-_^2); rw [mul_pow]
      congr 1 <;> linarith [circle_sq p.1,circle_sq p.2]⟩

lemma marks_continuous : Continuous marks := by unfold marks; fun_prop

lemma same_real (z w : Circle) : z.val.re = w.val.re ↔ w = z ∨ w = z⁻¹ := by
  constructor
  · intro h; have sq : w.val.im^2 = z.val.im^2 := by
      have k := circle_sq z; rw [h] at k; linarith [circle_sq w]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with a|a
    · exact Or.inl (Subtype.ext (Complex.ext h.symm a))
    · right; apply Subtype.ext; rw [Circle.coe_inv_eq_conj]; exact Complex.ext h.symm a
  · rintro (rfl|rfl); exacts [rfl, by rw [Circle.coe_inv_eq_conj]; rfl]

lemma self_inv (z : Circle) : z = z⁻¹ ↔ z.val.im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Circle.coe_inv_eq_conj, eq_comm]
  exact Subtype.ext_iff

/-- **Three real coordinates distinguish simultaneous conjugation orbits on the two-torus.**
For unit complex numbers $z,w$, the triple $(\Re z,\Re w,\Im z\,\Im w)$ has the same value
for two ordered pairs exactly when they coincide or are simultaneous complex conjugates.

Source: Derived here for the orbit spaces posed as exercises in O. Viro, O. Ivanov, N.
Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problems 29.6x and 29.7x,
printed p. 158. -/
theorem marks_eq (p q : Circle × Circle) : marks p = marks q ↔ q = p ∨ q = (p.1⁻¹,p.2⁻¹) := by
  rcases p with ⟨z,w⟩; rcases q with ⟨v,u⟩; constructor
  · intro h; have a := congrArg (fun t : pillow => t.val.1.1) h
    have b := congrArg (fun t : pillow => t.val.1.2) h
    have c := congrArg (fun t : pillow => t.val.2) h
    change z.val.im * w.val.im = v.val.im * u.val.im at c
    rcases (same_real z v).mp a with rfl|rfl <;> rcases (same_real w u).mp b with rfl|rfl
    · exact Or.inl rfl
    · simp only [Circle.coe_inv_eq_conj,conj_im] at c
      rcases mul_eq_zero.mp (show v.val.im*w.val.im = 0 by linarith) with e|e
      · exact Or.inr (Prod.ext ((self_inv _).mpr e) rfl)
      · exact Or.inl (Prod.ext rfl ((self_inv _).mpr e).symm)
    · simp only [Circle.coe_inv_eq_conj,conj_im] at c
      rcases mul_eq_zero.mp (show z.val.im*u.val.im = 0 by linarith) with e|e
      · exact Or.inl (Prod.ext ((self_inv _).mpr e).symm rfl)
      · exact Or.inr (Prod.ext rfl ((self_inv _).mpr e))
    · exact Or.inr rfl
  · rintro (e|e); all_goals cases e
    · rfl
    · apply Subtype.ext; simp [marks]

/-- The unit complex number $x+i\sqrt{1-x^2}$, for $|x|\le1$. -/
@[expose]
def upper (x : ℝ) (hx : |x| ≤ 1) : Circle :=
  ⟨⟨x,Real.sqrt (1-x^2)⟩,by
    have le := abs_le.mp hx
    have plus : 0 ≤ 1+x := by linarith [le.1]
    have pos : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg plus (sub_nonneg.mpr le.2)]
    change (⟨x,Real.sqrt (1-x^2)⟩ : ℂ) ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      Complex.sq_norm,Complex.normSq_apply]; nlinarith [Real.sq_sqrt pos]⟩

lemma marks_onto : Surjective marks := by
  rintro ⟨⟨⟨x,y⟩,c⟩,hb,hc⟩; obtain ⟨hx,hy⟩ := (board_iff _).mp hb
  let z := upper x hx; let w := upper y hy
  have e : (z.val.im*w.val.im)^2 = c^2 := by
    change c^2 = (1-x^2)*(1-y^2) at hc; rw [hc,mul_pow]
    have a := circle_sq z; have b := circle_sq w
    change x^2 + z.val.im^2 = 1 at a; change y^2 + w.val.im^2 = 1 at b
    congr 1 <;> linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨(z,w),Subtype.ext (Prod.ext rfl h)⟩
  · use (z,w⁻¹); apply Subtype.ext; apply Prod.ext
    · refine Prod.ext rfl ?_; change (w⁻¹ : Circle).val.re = y; rw [Circle.coe_inv_eq_conj]; rfl
    · change z.val.im * (w⁻¹ : Circle).val.im = c
      rw [Circle.coe_inv_eq_conj,conj_im,mul_neg,h,neg_neg]

lemma marks_quotient : IsQuotientMap marks := .of_surjective_continuous marks_onto marks_continuous

end Topology.RectangleReflections
