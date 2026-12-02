/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.Duhamel

/-!
# Variation of constants on a compact interval

For a bounded real linear operator `A` on a Banach space, a bounded real linear input map `B`
from a normed space, and an input `u` continuous on `[a, b]` with `a ≤ b`, we restrict the
whole-line Duhamel solution for the clamped input. The resulting formula solves the initial
value problem on `[a, b]`, with derivatives taken within the interval when `a < b`, and is unique
there. On a singleton only the initial value is required.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Appendix C, §C.4, p. 488, (C.26).
  This gives the finite-dimensional time-dependent formula; here the operator is constant,
  the state space is Banach, and the forcing is continuous on the interval.
* `MathlibExt.Analysis.ODE.Duhamel`: whole-line existence and the formula, via
  `MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants`.
-/

public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Variation of constants on a compact interval.** Let `X` be a real Banach space and `U`
a real normed space, let $A : X \to X$ and $B : U \to X$ be bounded linear maps, and let
$a \le b$. Given $x_0 \in X$ and $u$ continuous on $I = [a,b]$, set
$x(t) = e^{(t-a)A} x_0 + \int_a^t e^{(t-s)A} B u(s)\,ds$.

* $x(a) = x_0$. If $a < b$, then $x'(t) = A x(t) + B u(t)$ within $I$ at every $t \in I$,
  including the one-sided derivatives at its endpoints.
* Any curve with the same initial value and equation within $I$ agrees with $x$ on $I$.
  If $a=b$, neither curve is required to satisfy a derivative condition on $I$.
* The clamped input $\bar u(t) = u(\min(\max(t,a),b))$ is continuous on $\mathbb R$ and agrees
  with $u$ on $I$. The Duhamel formula with $\bar u$ gives a whole-line solution $z$ of
  $z' = A z + B\bar u$ with $z(a)=x_0$ and $z=x$ on $I$. In fact, the formula on $I$ is unchanged
  for any input representative agreeing with $u$ on $I$; no equality outside $I$ is asserted.

Source: Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Appendix C, §C.4, p. 488, (C.26), for the finite-dimensional variation of parameters
formula. The clamped extension is the compact-interval Banach-space version. -/
theorem variation_of_constants_on_Icc
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : X →L[ℝ] X) (B : U →L[ℝ] X) {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → U) (hu : ContinuousOn u (Icc a b)) (x₀ : X) :
    let I := Icc a b
    let solution (v : ℝ → U) (t : ℝ) := (NormedSpace.exp ((t - a) • A)) x₀ +
      ∫ s in a..t, (NormedSpace.exp ((t - s) • A)) (B (v s))
    let x := solution u
    let ubar := fun t => u (min (max t a) b)
    let z := solution ubar
    x a = x₀ ∧
      (a < b → ∀ t ∈ I, HasDerivWithinAt x (A (x t) + B (u t)) I t) ∧
      (∀ y : ℝ → X, y a = x₀ →
        (a < b → ∀ t ∈ I, HasDerivWithinAt y (A (y t) + B (u t)) I t) → EqOn y x I) ∧
      Continuous ubar ∧ EqOn ubar u I ∧
      z a = x₀ ∧ (∀ t, HasDerivAt z (A (z t) + B (ubar t)) t) ∧ EqOn z x I ∧
      ∀ v : ℝ → U, EqOn v u I → EqOn (solution v) x I := by
  intro I solution x ubar z
  have hclamp (t : ℝ) : min (max t a) b ∈ Icc a b :=
    ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  have hubar : Continuous ubar :=
    hu.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hclamp
  have hubar_eq : EqOn ubar u I := by
    intro t ht
    exact congrArg u (by rw [max_eq_left ht.1, min_eq_left ht.2])
  have hlocal (v : ℝ → U) (hv : EqOn v u I) : EqOn (solution v) x I := by
    intro t ht
    change solution v t = solution u t
    unfold solution
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [hv (Icc_subset_Icc_right ht.2 hs)]
  have hzx : EqOn z x I := hlocal ubar hubar_eq
  obtain ⟨w, hw₀, hw, hw', _⟩ := DuhamelWanted.duhamel_variation_of_constants
    A (fun t => B (ubar t)) a x₀ (B.continuous.comp hubar)
  have hwz : w = z := funext hw
  subst w
  have hx₀ : x a = x₀ := (hzx (left_mem_Icc.mpr hab)).symm.trans hw₀
  have hx' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt x (A (x t) + B (u t)) I t := by
    rw [← hzx ht, ← hubar_eq ht]
    exact (hw' t).hasDerivWithinAt.congr_of_mem hzx.symm ht
  refine ⟨hx₀, fun _ => hx', ?_, hubar, hubar_eq, hw₀, hw', hzx, hlocal⟩
  intro y hy₀ hy'
  by_cases hab' : a < b
  · apply ODE_solution_unique_of_mem_Icc_right
      (v := fun t q => A q + B (u t)) (s := fun _ => univ) (K := ‖A‖₊)
    · intro t _
      simpa only [add_zero] using
        (A.lipschitzWith.add (LipschitzWith.const (α := X) (B (u t)))).lipschitzOnWith
    · exact fun t ht => (hy' hab' t ht).continuousWithinAt
    · intro t ht
      exact (hy' hab' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun _ _ => mem_univ _
    · exact fun t ht => (hx' t ht).continuousWithinAt
    · intro t ht
      exact (hx' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · exact fun _ _ => mem_univ _
    · exact hy₀.trans hx₀.symm
  · have hab_eq : a = b := hab.antisymm (le_of_not_gt hab')
    intro t ht
    have ht_eq : t = a := le_antisymm (ht.2.trans hab_eq.ge) ht.1
    simpa only [ht_eq] using hy₀.trans hx₀.symm

end MathlibExt.Analysis.ODE
