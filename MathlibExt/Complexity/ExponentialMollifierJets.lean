/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Polynomial MeasureTheory Set Filter Function
open scoped Topology ContDiff

private noncomputable def num : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => (num k).derivative * (1-X^2)^2 +
      (C (4*k:ℝ)*X*(1-X^2)-2*X)*num k

/-- **The compact exponential mollifier has polynomial derivative numerators.**
On $|x|<1$ set $b(x)=\exp(-1/(1-x^2))$, extending it by zero elsewhere. This even,
nonnegative function is nonzero exactly on $|x|<1$, is smooth and has positive finite
integral. For each $k$, the $k$th derivative inside the interval is
$b(x)P_k(x)/(1-x^2)^{2k}$ for a real polynomial.
Normalizing by the integral gives mass one; each derivative of this density is uniformly
bounded and is nonzero somewhere.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.40(a–d), p. 380, which asks for the parity and
nonnegativity, the polynomial form of the derivatives on $(-1,1)$, smoothness, the normalization,
and the finiteness and positivity of $\|\tilde b^{(k)}\|_\infty$. The exact support $(-1,1)$ is
derived here. -/
theorem exponential_mollifier_jets :
    let b := fun x : ℝ => expNegInvGlue (1-x^2)
    let c := ∫ x : ℝ, b x
    let g := fun x => c⁻¹*b x
    (∀ x, b (-x) = b x ∧ 0 ≤ b x ∧ (b x ≠ 0 ↔ |x| < 1)) ∧
      ContDiff ℝ ∞ b ∧ 0 < c ∧ (∫ x, g x) = 1 ∧
      (∀ k, ∃ p : ℝ[X], ∀ x ∈ Ioo (-1:ℝ) 1,
        iteratedDeriv k b x = p.eval x * b x / (1-x^2)^(2*k)) ∧
      ∀ k, (∃ C : ℝ, ∀ x, |iteratedDeriv k g x| ≤ C) ∧ ∃ x, iteratedDeriv k g x ≠ 0 := by
  intro b c g; let d (x : ℝ) : ℝ := 1-x^2
  have sm : ContDiff ℝ ∞ b := expNegInvGlue.contDiff.comp (by fun_prop)
  have nz x : b x ≠ 0 ↔ |x| < 1 := by
    dsimp [b]; rw [expNegInvGlue.zero_iff_nonpos,not_le,sub_pos, ← sq_abs]
    simp
  have comp : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (α := ℝ) (a := -1) (b := 1)) (fun x hx =>
      ⟨((abs_lt.mp ((nz x).mp hx)).1).le,((abs_lt.mp ((nz x).mp hx)).2).le⟩)
  have cp : 0<c := integral_pos_of_integrable_nonneg_ne_zero sm.continuous
    (sm.continuous.integrable_of_hasCompactSupport comp) (fun _ => expNegInvGlue.nonneg _)
    ((nz 0).mpr (by norm_num))
  have dp x (hx : x∈Ioo (-1:ℝ) 1) : 0<d x := by
    dsimp [d]; nlinarith only [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0<1+x)]
  have df x : HasDerivAt d (-2*x) x := by convert (hasDerivAt_pow 2 x).const_sub 1 using 1; simp
  have db x (hx : x∈Ioo (-1:ℝ) 1) : HasDerivAt b (b x*(-2*x)/(d x)^2) x := by
    have ne := (dp x hx).ne'; have h := ((df x).inv ne).neg.exp
    have near : b =ᶠ[𝓝 x] fun y => exp (-(d y)⁻¹) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      change expNegInvGlue (d y) = _
      exact ite_eq_right (not_le.mpr (dp y hy))
    have t := h.congr_of_eventuallyEq near; rw [near.eq_of_nhds]
    convert t using 1; simp only [Pi.neg_apply,Pi.inv_apply]; ring
  refine ⟨fun x => ⟨by simp [b],expNegInvGlue.nonneg _,nz _⟩,sm,cp,by
    dsimp only [g]; rw [integral_const_mul]; exact inv_mul_cancel₀ cp.ne',?_,?_⟩
  · intro k; refine ⟨num k,?_⟩
    induction k with
    | zero => simp [num]
    | succ k ih =>
      intro x hx
      have near : iteratedDeriv k b =ᶠ[𝓝 x] fun y => (num k).eval y*b y/(d y)^(2*k) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using ih y hy
      have h := (((num k).hasDerivAt x).mul (db x hx)).div ((df x).fun_pow (2*k))
        (pow_ne_zero _ (dp x hx).ne')
      simp only [Pi.div_def,Pi.mul_def] at h
      rw [iteratedDeriv_succ,near.deriv_eq,h.deriv]
      simp only [num,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_ofNat]
      change _ = _ * b x / (d x)^(2*(k+1))
      simp only [← show d x=1-x^2 from rfl]; rw [Nat.mul_add, Nat.mul_one,pow_add]
      cases k with
      | zero => norm_num; field_simp [(dp x hx).ne']
      | succ k =>
        simp only [Nat.mul_succ,Nat.add_one_sub_one,Nat.cast_add,
          Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        simp only [pow_add]; field_simp [(dp x hx).ne']; ring
  · have sg : ContDiff ℝ ∞ g := contDiff_const.mul sm
    have kg k : HasCompactSupport (iteratedDeriv k g) := by
      induction k with
      | zero => rw [iteratedDeriv_zero]; exact comp.mul_left (f := fun _ => c⁻¹)
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have non k : ∃ x, iteratedDeriv k g x ≠ 0 := by
      induction k with
      | zero => exact ⟨0,by simp [g,cp.ne',(nz 0).mpr (by norm_num)]⟩
      | succ k ih =>
        by_contra! h; simp only [iteratedDeriv_succ] at h
        have near : g =ᶠ[𝓝 (2:ℝ)] fun _ => 0 := by
          filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with y hy
          have by0 : b y=0 := by by_contra ne; linarith [(abs_lt.mp ((nz y).mp ne)).2]
          simp [g,by0]
        have hz : iteratedDeriv k g 2=0 := by rw [near.iteratedDeriv_eq k]; simp
        obtain ⟨w,hw⟩ := ih; apply hw
        have dif := ContDiff.differentiable_iteratedDeriv' k (sg.of_le (by simp))
        rw [is_const_of_deriv_eq_zero dif h w 2,hz]
    intro k
    obtain ⟨C,hC⟩ := (kg k).exists_bound_of_continuous (sg.continuous_iteratedDeriv k (by simp))
    exact ⟨⟨C,fun x => by simpa only [Real.norm_eq_abs] using hC x⟩,non k⟩

end MathlibExt.Complexity
