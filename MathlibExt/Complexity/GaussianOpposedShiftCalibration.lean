/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Contiguity
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.Statistics.Contiguity

/-- **Two opposed Gaussian calibration shifts have an attained null-variance bound.**
For unit variance, prescribe mean zero at location $0$ and means $a+b,a-b$ at nonzero
locations $h,-h$, respectively. The least standard-normal variance among square-integrable
scores is $a^2/(\cosh(h^2)-1)+b^2/\sinh(h^2)$. Even and odd parts of the two likelihood
ratios give an attaining score; every admissible score pays its squared distance from that
score as excess variance.

Source: L. Le Cam, [*On the Variance of Estimates with Prescribed
Expectations*](https://www.stat.berkeley.edu/~rice/LeCam/papers/tech393.pdf), Berkeley Statistics
Technical Report 393, §4, Lemmas 1 and 3 (least variance under $Q$ of an estimate with prescribed
expectations at finitely many measures with square-integrable densities with respect to $Q$,
attained in the span of the centered likelihood ratios), the problem of E. W. Barankin, *Locally
best unbiased estimates*, Ann. Math. Statist. 20 (1949) (not read; unverified). This theorem is
its case $Q=N(0,1)$ with prescribed expectations under $N(h,1)$ and $N(-h,1)$. R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Notation 11.1, p. 328, gives the standard Gaussian density, and eq. (11.7), p. 337, at $\rho=1$
gives the pairwise integrals of the likelihood ratios. -/
theorem gaussian_opposed_shift_calibration (h a b : ℝ) (shift : h ≠ 0) :
    let G := gaussianReal 0 1
    let L := fun (s x : ℝ) => exp (s*x-s^2/2)
    let E := (exp (h^2)+exp (-(h^2)))/2-1
    let O := (exp (h^2)-exp (-(h^2)))/2
    let c := (a/E+b/O)/2
    let d := (a/E-b/O)/2
    let best := fun x => c*L h x+d*L (-h) x-(c+d)
    let ok := fun f : ℝ → ℝ => MemLp f 2 G ∧ (∫ x,f x ∂G)=0 ∧
      (∫ x,f x ∂gaussianReal h 1)=a+b ∧ (∫ x,f x ∂gaussianReal (-h) 1)=a-b
    ok best ∧ (∫ x,best x^2 ∂G)=a^2/E+b^2/O ∧ ∀ f,ok f →
      (∫ x,f x^2 ∂G)=a^2/E+b^2/O+(∫ x,(f x-best x)^2 ∂G) := by
  classical
  intro G L E O c d best ok
  have tilt s (f : ℝ → ℝ) : (∫ x,L s x*f x ∂G)=∫ x,f x ∂gaussianReal s 1 := by
    have e := gaussianReal_withDensity_exp s 1
    simp only [NNReal.coe_one,mul_one] at e
    rw [←e,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [L,G,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
  have moment u s : (∫ x,L s x ∂gaussianReal u 1)=exp (u*s) := by
    have e := congrFun (mgf_id_gaussianReal (μ := u) (v := 1)) s
    dsimp only [mgf,id] at e; dsimp only [L]; simp_rw [Real.exp_sub,integral_div,e]
    simp only [NNReal.coe_one,one_mul,←exp_sub]; congr 1; ring
  have lp u s : MemLp (L s) 2 (gaussianReal u 1) := by
    apply (memLp_two_iff_integrable_sq (by dsimp only [L]; fun_prop)).mpr
    have id x : L s x^2=exp (-(s^2))*exp ((2*s)*x) := by
      dsimp only [L]; rw [←exp_nat_mul,←exp_add]; congr 1; push_cast; ring
    simp_rw [id]; exact (integrable_exp_mul_gaussianReal _).const_mul _
  have z := sq_pos_of_ne_zero shift
  have oPos : 0<O := half_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith only [z])))
  have ePos : 0<E := by
    dsimp only [E]; rw [exp_neg]; have p := exp_pos (h^2)
    have g : 1<exp (h^2) := one_lt_exp_iff.mpr z
    have s := sq_pos_of_pos (sub_pos.mpr g); field_simp; nlinarith only [s]
  have lbest u : MemLp best 2 (gaussianReal u 1) :=
    ((lp u h).const_mul c |>.add ((lp u (-h)).const_mul d)).sub (memLp_const _)
  have lin u : (∫ x,best x ∂gaussianReal u 1)=c*exp (u*h)+d*exp (u*(-h))-(c+d) := by
    let μ := gaussianReal u 1
    have i s : Integrable (L s) μ := (lp u s).integrable (by norm_num)
    have sumI : Integrable (fun x => c*L h x+d*L (-h) x) μ :=
      ((i h).const_mul c).add ((i (-h)).const_mul d)
    dsimp only [best]
    rw [integral_sub sumI (integrable_const (c+d)),
      integral_add ((i h).const_mul c) ((i (-h)).const_mul d),
      integral_const_mul,integral_const_mul,integral_const,moment,moment]; simp
  have base : (∫ x,best x ∂G)=0 := by dsimp only [G]; rw [lin]; simp
  have plus : (∫ x,best x ∂gaussianReal h 1)=a+b := by
    rw [lin,←sq,mul_neg,←sq]; dsimp only [c,d]; field_simp [ePos.ne',oPos.ne']
    dsimp only [E,O]; ring
  have minus : (∫ x,best x ∂gaussianReal (-h) 1)=a-b := by
    rw [lin,neg_mul,←sq,neg_mul_neg,←sq]; dsimp only [c,d]
    field_simp [ePos.ne',oPos.ne']; dsimp only [E,O]; ring
  have dot f (hf : MemLp f 2 G) : (∫ x,best x*f x ∂G)=
      c*(∫ x,f x ∂gaussianReal h 1)+d*(∫ x,f x ∂gaussianReal (-h) 1)-(c+d)*(∫ x,f x ∂G) := by
    have I s : Integrable (fun x => L s x*f x) G := (lp 0 s).integrable_mul hf
    have I0 := hf.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have id x : best x*f x=c*(L h x*f x)+d*(L (-h) x*f x)-(c+d)*f x := by dsimp only [best]; ring
    have si : Integrable (fun x => c*(L h x*f x)+d*(L (-h) x*f x)) G :=
      ((I h).const_mul c).add ((I (-h)).const_mul d)
    simp_rw [id]
    rw [integral_sub si (I0.const_mul (c+d)),
      integral_add ((I h).const_mul c) ((I (-h)).const_mul d),
      integral_const_mul,integral_const_mul,integral_const_mul,tilt,tilt]
  have fixed : ok best := ⟨lbest 0,base,plus,minus⟩
  have polar f (hf : ok f) : (∫ x,best x*f x ∂G)=a^2/E+b^2/O := by
    rw [dot f hf.1,hf.2.1,hf.2.2.1,hf.2.2.2]; dsimp only [c,d]; ring
  have energy : (∫ x,best x^2 ∂G)=a^2/E+b^2/O := by simpa only [sq] using polar best fixed
  refine ⟨fixed,energy,?_⟩; intro f hf
  have id x : (f x-best x)^2=f x^2+best x^2-2*(best x*f x) := by ring
  have i : Integrable (fun x => f x^2+best x^2) G := hf.1.integrable_sq.add fixed.1.integrable_sq
  have cross : Integrable (fun x => 2*(best x*f x)) G := (fixed.1.integrable_mul hf.1).const_mul 2
  simp_rw [id]; rw [integral_sub i cross,integral_add hf.1.integrable_sq fixed.1.integrable_sq,
    integral_const_mul,energy,polar f hf]; ring

end MathlibExt.Probability
