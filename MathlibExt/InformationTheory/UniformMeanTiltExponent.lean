/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.UniformMGF
import MathlibExt.Probability.CramerUpperBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology

private lemma intervalMgf (t : ℝ) (ht : t ≠ 0) :
    (∫ x in (0:ℝ)..1, exp (t*x)) = (exp t-1)/t := by
  have d x : HasDerivAt (fun u => exp (t*u)/t) (exp (t*x)) x := by
    convert (((hasDerivAt_id x).const_mul t).exp.div_const t) using 1
    · rfl
    · dsimp; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp;ring

/-- **The optimal exponential tilt of a unit-uniform upper tail is explicit.**
For independent uniform observations on $[0,1]$, set $g=1/(e-1)$. Among all real tilts $t$,
$t g-\log E[\exp(tX)]$ has its unique maximum at $t=1$, with positive value $g-\log(e-1)$
in nats. At every positive sample size $n$ the probability that the sample average reaches
$g$ is bounded by $\exp[-n(g-\log(e-1))]$. At the mean $1/2$ the corresponding conjugate
has value zero. These are exact optimizations of the bounds, not lower estimates of the tail.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.20, p. 334, asks for the exponential decay rate at
these two thresholds. The optimizing tilts, their values and the finite Chernoff upper bound
are proved here; a matching probability lower bound is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_mean_tilt_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hu : ∀ i, pdf.IsUniform (X i) (Icc (0 : ℝ) 1) P) :
    let g := 1/(exp 1-1)
    let a := g-log (exp 1-1)
    let J := fun t x => t*x-cgf (X 0) P t
    0<a ∧ (∀ t : ℝ, J t g ≤ a ∧ (J t g = a ↔ t=1)) ∧
      IsGreatest (Set.range (fun t => J t (1/2))) 0 ∧
      ∀ n : ℕ, 0<n → P.real {ω | (n:ℝ)*g ≤ ∑ i ∈ range n,X i ω} ≤ exp (-(n:ℝ)*a) := by
  intro g a J
  let Z := exp 1-1
  have zp : 0<Z := sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_one)
  have gp : 0<g := one_div_pos.mpr zp
  let m := fun t => ∫ x in (0:ℝ)..1, exp (t*x)
  have m1 : m 1=Z := by simp [m,Z]
  have m0 : m 0=1 := by simp [m]
  have mf t : mgf (X 0) P t=m t := by
    by_cases e : t=0
    · simp [e,m0]
    · rw [(hu 0).mgf_of_Icc zero_lt_one e];simp [m,intervalMgf t e]
  have fm : (∫ x in (0:ℝ)..1, exp x)=Z := by simpa [m] using m1
  have first : (∫ x in (0:ℝ)..1,x*exp x)=1 := by
    have d x : HasDerivAt (fun y : ℝ => (y-1)*exp y) (x*exp x) x := by
      have z := ((hasDerivAt_id x).sub_const 1).mul (hasDerivAt_exp x)
      change HasDerivAt (fun u : ℝ => (u-1)*exp u) _ x at z
      convert z using 1;change x*exp x=1*exp x+(x-1)*exp x;ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)];norm_num
  have sg (t : ℝ) (ne : t≠1) : exp ((t-1)*g)*Z < m t := by
    let f := fun x => exp ((t-1)*g)*exp x*(1+(t-1)*(x-g))
    have eval : (∫ x in (0:ℝ)..1,f x)=exp ((t-1)*g)*Z := by
      have eq x : f x=exp ((t-1)*g)*((1-(t-1)*g)*exp x+(t-1)*(x*exp x)) := by dsimp [f];ring
      simp_rw [eq];rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,first,fm]
      change _ = exp ((t-1)*g)*Z;dsimp only [g]
      field_simp [show exp 1-1≠0 from zp.ne'];dsimp [Z];ring
    have point x : exp (t*x)=exp ((t-1)*g)*exp x*exp ((t-1)*(x-g)) := by
      rw [← exp_add,← exp_add];congr 1;ring
    rw [← eval]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    · dsimp [f];fun_prop
    · fun_prop
    · intro x _;rw [point];apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [add_one_le_exp ((t-1)*(x-g))]
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩;rw [point];apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith [add_one_lt_exp (mul_ne_zero (sub_ne_zero.mpr ne) (by linarith : 0-g≠0))]
  have strict t (ne : t≠1) : J t g<a := by
    have l := log_lt_log (mul_pos (exp_pos _) zp) (sg t ne)
    rw [log_mul (exp_ne_zero _) zp.ne',log_exp] at l
    dsimp only [J,cgf,a];rw [mf];dsimp only [Z] at l;linarith
  have j0 x : J 0 x=0 := by simp [J,cgf]
  have j1 : J 1 g=a := by dsimp only [J,a,cgf];rw [mf,m1,one_mul]
  refine ⟨(j0 _).symm.trans_lt (strict 0 zero_ne_one),?_,?_,?_⟩
  · intro t;by_cases e : t=1
    · exact ⟨e ▸ j1.le,fun _ => e,fun _ => e ▸ j1⟩
    · exact ⟨(strict t e).le,fun h => ((strict t e).ne h).elim,fun h => (e h).elim⟩
  · refine ⟨⟨0,j0 _⟩,?_⟩;rintro _ ⟨t,rfl⟩
    have j : exp (t/2) ≤ m t := by
      have e : (∫ x in (0:ℝ)..1,exp (t/2)*(1+t*(x-1/2)))=exp (t/2) := by
        have eq x : exp (t/2)*(1+t*(x-1/2))=(exp (t/2)*t)*x+exp (t/2)*(1-t/2) := by ring
        simp_rw [eq];rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,integral_id,
          intervalIntegral.integral_const];simp;ring
      rw [← e];apply intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro x _
      rw [show exp (t*x)=exp (t/2)*exp (t*(x-1/2)) by rw [← exp_add];congr 1;ring]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le;linarith [add_one_le_exp (t*(x-1/2))]
    have l := log_le_log (exp_pos _) j;rw [log_exp] at l;dsimp only [J,cgf];rw [mf];linarith
  · intro n hn
    apply MathlibExt.Probability.CramerUpperBound.measure_empiricalMean_le_of_threshold hm hi
      (fun i => (hu i).identDistrib (hu 0)) (t := 1) _ hn
    · intro ω h;dsimp only [a];rw [mf,m1,one_mul];have nr : 0<(n:ℝ) := Nat.cast_pos.mpr hn
      have le := (le_div_iff₀ nr).mpr
        (by linarith only [show (n:ℝ)*g≤_ from h] : g*n ≤ ∑ i ∈ range n,X i ω)
      rw [div_eq_inv_mul] at le;linarith
    · apply Integrable.of_bound ((measurable_const.mul (hm 0)).exp.aestronglyMeasurable) (exp 1)
      have ae : ∀ᵐ ω ∂P, X 0 ω ∈ Icc (0 : ℝ) 1 :=
        ((hu 0).ae_iff (measurableSet_Icc.mem)).mpr (ae_cond_mem measurableSet_Icc)
      exact ae.mono fun ω h => by
        change ‖exp (1*X 0 ω)‖ ≤ exp 1
        rw [norm_eq_abs,abs_of_pos (exp_pos _),one_mul];exact exp_le_exp.mpr h.2

end InformationTheory
