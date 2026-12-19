/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.UniformMGF
import MathlibExt.Probability.CramerUpperBound
import MathlibExt.Probability.Distributions.Uniform
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology

private lemma intervalMgf (t : ℝ) (ht : t ≠ 0) :
    (∫ x in (0:ℝ)..1, exp (t*x)) = (exp t-1)/t := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => exp x) ht, integral_exp]
  simp [div_eq_inv_mul]

/-- **The optimal exponential tilt of a unit-uniform upper tail is explicit.**
Let $X_0, X_1, \dots$ be independent real random variables, each uniform on $[0,1]$. Set
$g=1/(e-1)$, $a=g-\log(e-1)$ and $J(t,x)=tx-\log E[\exp(tX_0)]$. Then $a>0$; for every real
$t$, $J(t,g)\le a$, with equality exactly when $t=1$, so $t=1$ is the unique optimizing tilt at
$g$; at the mean $1/2$, the largest value of $J(t,1/2)$ over real $t$ is $0$ (this clause names
no unique optimizer and is not a probability estimate); and for every $n>0$ the probability that
$\sum_{i<n}X_i\ge ng$ is at most $\exp(-na)$. This is a finite upper bound only; no matching
asymptotic rate is stated.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.20, p. 334, asks for the exponential decay rate at
these two thresholds. The unique optimizing tilt at $g$, the zero maximal conjugate value at
$1/2$ and the finite Chernoff upper bound at $g$ are proved here; the matching asymptotic
probability rate asked for by the exercise is not.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_mean_tilt_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hu : ∀ i, pdf.IsUniform (X i) (Icc (0 : ℝ) 1) P) :
    let g := 1/(exp 1-1)
    let a := g-log (exp 1-1)
    let J := fun t x => t*x-cgf (X 0) P t
    0<a ∧ (∀ t : ℝ, J t g ≤ a ∧ (J t g = a ↔ t=1)) ∧
      IsGreatest (Set.range (fun t => J t (1/2))) 0 ∧
      ∀ n : ℕ, 0<n → P.real {ω | (n:ℝ)*g ≤ ∑ i ∈ range n,X i ω} ≤ exp (-(n:ℝ)*a) := by
  intro g a J
  have := hi.isProbabilityMeasure
  have ae : ∀ᵐ ω ∂P, X 0 ω ∈ Icc (0 : ℝ) 1 :=
    ((hu 0).ae_iff (measurableSet_Icc.mem)).mpr (ae_cond_mem measurableSet_Icc)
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
    -- Jensen at the mean `1/2` of the uniform law.
    have cv : ConvexOn ℝ univ (fun x : ℝ => exp (t*x)) :=
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ t)
    have jen := cv.map_integral_le (by fun_prop) isClosed_univ (ae.mono fun _ _ => mem_univ _)
      (Integrable.of_mem_Icc 0 1 (hm 0).aemeasurable ae)
      (integrable_exp_mul_of_mem_Icc (hm 0).aemeasurable ae)
    rw [(hu 0).integral_of_Icc zero_lt_one] at jen
    have j : exp (t/2) ≤ mgf (X 0) P t := by
      rw [mgf]; convert jen using 2; ring
    have l := log_le_log (exp_pos _) j;rw [log_exp] at l;dsimp only [J,cgf];linarith
  · intro n hn
    apply MathlibExt.Probability.CramerUpperBound.measure_empiricalMean_le_of_threshold hm hi
      (fun i => (hu i).identDistrib (hu 0)) (t := 1) _ hn
    · intro ω h;dsimp only [a];rw [mf,m1,one_mul];have nr : 0<(n:ℝ) := Nat.cast_pos.mpr hn
      have le := (le_div_iff₀ nr).mpr
        (by linarith only [show (n:ℝ)*g≤_ from h] : g*n ≤ ∑ i ∈ range n,X i ω)
      rw [div_eq_inv_mul] at le;linarith
    · exact integrable_exp_mul_of_mem_Icc (hm 0).aemeasurable ae

end InformationTheory
