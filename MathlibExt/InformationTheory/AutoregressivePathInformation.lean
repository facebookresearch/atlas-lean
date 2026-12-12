/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset ProbabilityTheory MeasureTheory

/-- **A Gaussian autoregression has an explicit finite-horizon information coefficient.**
Start at zero and observe $n$ successive values under $X_{j+1}=aX_j+Z_{j+1}$, where the
innovations are independent standard Gaussians. For an alternative real slope $b$, the
expected log ratio of the path densities is $(a-b)^2J_n(a)/2$. The Fisher information
$J_n(a)$ is $\sum_{j=0}^{n-1}\sum_{k=0}^{j-1}a^{2k}$, with an empty inner sum at $j=0$.
In particular the log-ratio expectation has second derivative $J_n(a)$ in the alternative
slope. The nested transition integrals use the actual unit-variance normal densities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.2, displayed Fisher information for scalar system
identification, p. 660. The exercise asks for path divergence in the zero-start, unit-noise
Gaussian autoregression and displays a weighted sum for Fisher information. The exact
divergence, the nested-sum coefficient and its second-derivative formulation are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem autoregressive_path_information (n : ℕ) (a : ℝ) :
    let V := fun b : ℝ => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun _ f x =>
      ∫ y, log (gaussianPDFReal (a * x) 1 y / gaussianPDFReal (b * x) 1 y) +
        f y ∂gaussianReal (a * x) 1) n 0
    let J := ∑ j ∈ range n, ∑ k ∈ range j, (a ^ 2) ^ k
    (∀ b, V b = (a - b) ^ 2 * J / 2) ∧ (∀ b, HasDerivAt V ((b - a) * J) b) ∧
      (∀ b, HasDerivAt (deriv V) J b) := by
  intro V J
  let A := fun j => ∑ k ∈ range j, (a^2)^k
  let B := fun j => ∑ k ∈ range j, A k
  have next j : A (j+1)=1+a^2*A j := by
    dsimp only [A]
    rw [sum_range_succ']
    simp_rw [pow_succ',← mul_sum]
    ring
  have mean (s : ℝ) : (∫ y, y ∂gaussianReal s 1) = s := integral_id_gaussianReal
  have second (s : ℝ) : (∫ y, y^2 ∂gaussianReal s 1)=1+s^2 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := s) (v := 1) 2)
    rw [variance_id_gaussianReal] at h
    simp only [Pi.pow_apply,id_eq,integral_id_gaussianReal,NNReal.coe_one] at h
    linarith
  have poly s (u v w : ℝ) : (∫ y, u+v*y+w*y^2 ∂gaussianReal s 1)=u+v*s+w*(1+s^2) := by
    have i1 : Integrable (fun y : ℝ => v*y) (gaussianReal s 1) :=
      ((memLp_id_gaussianReal (μ := s) (v := 1) 1).integrable (by norm_num)).const_mul _
    have i2 : Integrable (fun y : ℝ => w*y^2) (gaussianReal s 1) :=
      (memLp_id_gaussianReal (μ := s) (v := 1) 2).integrable_sq.const_mul _
    have j1 : Integrable (fun y : ℝ => u+v*y) (gaussianReal s 1) := (integrable_const _).add i1
    rw [integral_add j1 i2,integral_add (integrable_const _) i1,integral_const_mul,
      integral_const_mul,mean,second,integral_const]; simp
  have ratio s t y : log (gaussianPDFReal s 1 y / gaussianPDFReal t 1 y) =
      (s-t)*y + (t^2-s^2)/2 := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one]
    rw [mul_div_mul_left _ _ (inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'),
      log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]; ring
  have calcV b : V b=(a-b)^2*J/2 := by
    let F := fun j => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun _ f x =>
      ∫ y, log (gaussianPDFReal (a*x) 1 y/gaussianPDFReal (b*x) 1 y)+f y ∂gaussianReal (a*x) 1) j
    have eq : ∀ j x, F j x = (a-b)^2/2*(A j*x^2+B j) := by
      intro j; induction j with
      | zero => intro x; simp [F,A,B]
      | succ j ih =>
        intro x
        change (∫ y, log (gaussianPDFReal _ _ y/gaussianPDFReal _ _ y)+F j y ∂gaussianReal _ _) = _
        simp_rw [ratio,ih]; let c := (a-b)^2/2
        have e y : (a*x-b*x)*y+((b*x)^2-(a*x)^2)/2+(a-b)^2/2*(A j*y^2+B j)=
            (((b*x)^2-(a*x)^2)/2+c*B j)+(a*x-b*x)*y+(c*A j)*y^2 := by dsimp [c]; ring
        simp_rw [e,poly,next,show B (j+1)=B j+A j from sum_range_succ _ _]; dsimp [c]; ring
    change F n 0=_; rw [eq]; change (a-b)^2/2*(A n*0^2+J)=(a-b)^2*J/2; ring
  have deriv1 b : HasDerivAt V ((b-a)*J) b := by
    rw [show V=fun b => (a-b)^2*J/2 from funext calcV]
    convert ((((hasDerivAt_id b).const_sub a).pow 2).mul_const J).div_const 2 using 1 <;> dsimp
    ring
  refine ⟨calcV,deriv1,?_⟩; intro b
  rw [show deriv V=fun b => (b-a)*J from funext fun b => (deriv1 b).deriv]
  simpa using ((hasDerivAt_id b).sub_const a).mul_const J

end InformationTheory
