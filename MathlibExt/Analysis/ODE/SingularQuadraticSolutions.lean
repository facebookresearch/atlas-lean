/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Matching the two halves of a singular quadratic differential equation

On each open half-line, dividing a solution of $xf'(x)=2f(x)$ by $x^2$ gives a constant.
The two constants do not have to agree to obtain a first derivative at zero. A second
derivative there, however, detects whether they agree.
-/

public section

open Filter Set
open scoped Topology

namespace Real

private noncomputable def joined (L R x : ℝ) : ℝ := (if x < 0 then L else R) * x ^ 2

private lemma joined_deriv (L R x : ℝ) :
    HasDerivAt (joined L R) (2 * (if x < 0 then L else R) * x) x := by
  have quad (C t : ℝ) : HasDerivAt (fun y : ℝ ↦ C * y ^ 2) (2 * C * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul C using 1
    simp; ring
  have atZero (C : ℝ) : HasDerivAt (fun y : ℝ ↦ C * y ^ 2) 0 0 := by simpa using quad C 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left hx]
    apply (quad L x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [joined, hy]
  · simp only [lt_irrefl, ite_false, mul_zero]
    have left : HasDerivWithinAt (joined L R) 0 (Iic 0) 0 := by
      apply (atZero L).hasDerivWithinAt.congr
      · intro y hy; rcases lt_or_eq_of_le hy with h | rfl <;> simp_all [joined]
      · simp [joined]
    have right : HasDerivWithinAt (joined L R) 0 (Ici 0) 0 := by
      apply (atZero R).hasDerivWithinAt.congr
      · intro y hy; simp [joined, not_lt.mpr (show 0 ≤ y from hy)]
      · simp [joined]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using left.union right
  · rw [ite_eq_right hx.not_gt]
    apply (quad R x).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    simp [joined, hy.not_gt]

/-- **Differentiable solutions of the singular quadratic equation are parabolas on each half-line.**
A real function $f$ is differentiable on the whole line and satisfies $xf'(x)=2f(x)$ at every
point if and only if it is $f(-1)x^2$ for negative $x$ and $f(1)x^2$ for nonnegative $x$.
In particular the coefficients on the two sides are independently selectable: value and first
derivative at zero both vanish regardless of that choice.

Source: derived here. Quadratic solutions and the initial-value question at zero are posed as
an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Exercise 6.3.9(a),(c), p. 253,
https://www.jirka.org/ra/. The classification of all global solutions is proved here. -/
theorem singular_quadratic_ode_iff_piecewise (f : ℝ → ℝ) :
    (Differentiable ℝ f ∧ ∀ x, x * deriv f x = 2 * f x) ↔
      ∀ x : ℝ, f x = (if x < 0 then f (-1) else f 1) * x ^ 2 := by
  constructor
  · rintro ⟨hd, he⟩
    let q (x : ℝ) := f x / x ^ 2
    have hq {x : ℝ} (hx : x ≠ 0) : HasDerivAt q 0 x := by
      have h := (hd x).hasDerivAt.div (hasDerivAt_pow 2 x) (pow_ne_zero _ hx)
      apply h.congr_deriv
      apply div_eq_zero_iff.mpr; left
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linear_combination x * he x
    have hc {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s) (h0 : 0 ∉ s)
        {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : q x = q y := by
      have H {t : ℝ} (ht : t ∈ s) := hq (x := t) (fun e ↦ h0 (e ▸ ht))
      exact hs.is_const_of_deriv_eq_zero hsc
        (fun t ht ↦ (H ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (H ht).deriv) hx hy
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have H := hc isOpen_Iio isPreconnected_Iio (by simp) hx (show (-1 : ℝ) ∈ Iio 0 by norm_num)
      rw [ite_eq_left hx]
      apply (div_eq_iff (pow_ne_zero 2 hx.ne)).mp
      simpa [q] using H
    · simpa using (by linarith [he 0] : f 0 = 0)
    · have H := hc isOpen_Ioi isPreconnected_Ioi (by simp) hx (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      rw [ite_eq_right hx.not_gt]
      apply (div_eq_iff (pow_ne_zero 2 hx.ne')).mp
      simpa [q] using H
  · intro h
    have H (x : ℝ) : HasDerivAt f (2 * (if x < 0 then f (-1) else f 1) * x) x :=
      (joined_deriv (f (-1)) (f 1) x).congr_of_eventuallyEq (.of_forall h)
    refine ⟨fun x ↦ (H x).differentiableAt, fun x ↦ ?_⟩
    rw [(H x).deriv, h x]; ring

/-- **For solutions of $xf'=2f$, a second derivative at zero forces the two parabolas to match.**
For a differentiable real solution of $xf'(x)=2f(x)$ on the line, the first derivative is
differentiable at zero if and only if $f(-1)=f(1)$. This is exactly the condition that the
two half-line parabolas form one polynomial.

Source: derived here from the global solution classification. The first-order initial-value
question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §6.3,
Exercise 6.3.9(c), p. 253, https://www.jirka.org/ra/. The second-order criterion is proved here. -/
theorem singular_quadratic_ode_second_deriv_iff {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (he : ∀ x, x * deriv f x = 2 * f x) : DifferentiableAt ℝ (deriv f) 0 ↔ f (-1) = f 1 := by
  have h := (singular_quadratic_ode_iff_piecewise f).mp ⟨hd, he⟩
  have h' (x : ℝ) : deriv f x = 2 * (if x < 0 then f (-1) else f 1) * x :=
    ((joined_deriv (f (-1)) (f 1) x).congr_of_eventuallyEq (.of_forall h)).deriv
  have lin (C : ℝ) : HasDerivAt (fun x : ℝ ↦ 2 * C * x) (2 * C) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * C)
  constructor
  · intro hx
    have hl : HasDerivWithinAt (deriv f) (2 * f (-1)) (Iic 0) 0 := by
      apply (lin _).hasDerivWithinAt.congr
      · intro t ht
        rw [h' t]
        rcases lt_or_eq_of_le ht with hneg | rfl
        · rw [ite_eq_left hneg]
        · simp
      · rw [h' 0]; simp
    have hr : HasDerivWithinAt (deriv f) (2 * f 1) (Ici 0) 0 := by
      apply (lin _).hasDerivWithinAt.congr
      · intro t ht; simp [h', not_lt.mpr (show 0 ≤ t from ht)]
      · simp [h']
    have L := (hl.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
    have R := (hr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
    linarith
  · intro hLR
    have eq : deriv f = fun x : ℝ ↦ 2 * f 1 * x := by funext x; simp [h', hLR]
    rw [eq]; exact (lin _).differentiableAt

end Real
