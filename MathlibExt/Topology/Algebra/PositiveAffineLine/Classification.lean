/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Models
import Mathlib.Tactic

/-!
# Unique normal forms for continuous endomorphisms
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine

/-- **Parameters of the normal forms**: a unit `k` and a real `d` for `changeFrame k d`, a unit `r`
and a real `d` for `pivotMap r d`, or a real `c` for `slide c`. -/
abbrev Parameters := (ℝˣ × ℝ) ⊕ ((ℝˣ × ℝ) ⊕ ℝ)

/-- **The endomorphism with the given parameters**: `changeFrame`, `pivotMap` or `slide`. -/
@[expose]
def model : Parameters → Endo
  | .inl (k,d) => changeFrame k d
  | .inr (.inl (r,d)) => pivotMap r d
  | .inr (.inr c) => slide c

private lemma samples_frame (k d : ℝ) : weight (changeFrame k d) = k ∧ rate (changeFrame k d) = 1 ∧
    drift (changeFrame k d) 1 = d*(1-exp 1) := by
  change k*1+d*(1-exp 0) = k ∧ (1:ℝ) = 1 ∧ k*0+d*(1-exp 1) = _; simp

private lemma samples_pivot (r d : ℝ) : weight (pivotMap r d) = 0 ∧ rate (pivotMap r d) = r ∧
    drift (pivotMap r d) 1 = d*(1-exp r) := by
  change d*(1-exp (r*0)) = 0 ∧ r*1 = r ∧ d*(1-exp (r*1)) = _; simp

private lemma samples_slide (c : ℝ) : weight (slide c) = 0 ∧ rate (slide c) = 0 ∧
    drift (slide c) 1 = c := by change c*0 = 0 ∧ (0:ℝ) = 0 ∧ c*1 = c; simp

private def readback (f : Endo) : Parameters :=
  if k : weight f = 0 then
    if r : rate f = 0 then .inr (.inr (drift f 1))
    else .inr (.inl (Units.mk0 (rate f) r,drift f 1/(1-exp (rate f))))
  else .inl (Units.mk0 (weight f) k,drift f 1/(1-exp 1))

private lemma read_model (p : Parameters) : readback (model p) = p := by
  rcases p with ⟨k,d⟩|⟨r,d⟩|c
  · obtain ⟨a,b,h⟩ := samples_frame (k:ℝ) d
    simp [model,readback,a,h,k.ne_zero,denom_ne (one_ne_zero : (1:ℝ) ≠ 0)]
  · obtain ⟨a,b,h⟩ := samples_pivot (r:ℝ) d
    simp [model,readback,a,b,h,r.ne_zero,denom_ne r.ne_zero]
  · obtain ⟨a,b,h⟩ := samples_slide c; simp [model,readback,a,b,h]

private lemma model_read (f : Endo) : model (readback f) = f := by
  apply DFunLike.ext; intro g
  obtain ⟨b,t⟩ := g
  change model (readback f) (pair b.toAdd t.toAdd) = f (pair b.toAdd t.toAdd)
  rw [image_read f]; by_cases k : weight f = 0
  · by_cases r : rate f = 0
    · rw [readback,dite_eq_left k,dite_eq_left r]; change slide _ _ = _
      rw [slide_read,drift_flat f r t.toAdd,k,r]; simp [tr]
    · rw [readback,dite_eq_left k,dite_eq_right r]; change pivotMap _ _ _ = _
      rw [pivot_read,drift_pivot f r t.toAdd,k]; simp
  · have r := weight_forces f k
    have h := drift_pivot f (by rw [r]; exact one_ne_zero) t.toAdd
    rw [r,one_mul] at h
    rw [readback,dite_eq_right k]; change changeFrame _ _ _ = _
    rw [change_read,h,r,one_mul]; rfl

/-- **Continuous endomorphisms of the positive real affine group have three disjoint normal forms.**
In translation/log-slope coordinates they are $(kb+d(1-e^t),t)$ with $k\ne0$,
$(d(1-e^{rt}),rt)$ with $r\ne0$, and $(ct,0)$. Each parameter tuple occurs exactly once,
and $c=0$ gives the trivial homomorphism.

Source: Derived here for the example requested in the problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
The exercise does not ask for an endomorphism classification. -/
def normal_forms : Parameters ≃ Endo where
  toFun := model
  invFun := readback
  left_inv := read_model
  right_inv := model_read

lemma normal_forms_apply (p : Parameters) : normal_forms p = model p := by rfl
lemma forms_exhaust (f : Endo) : ∃! p : Parameters, model p = f :=
  normal_forms.bijective.existsUnique f

end Topology.PositiveAffineLine
