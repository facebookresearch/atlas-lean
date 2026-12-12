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

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **Chernoff information of Gaussian shifts with equal variance.**
Let $P,Q$ have normal densities with means $a,b$ and the same positive variance $v$. For
real $t$, the geometric density $P^{1-t}Q^t$ is a normal density of variance $v$ and mean
$(1-t)a+tb$, multiplied by $\exp[-t(1-t)(a-b)^2/(2v)]$. Maximizing the negative logarithm
of its integral over $0\le t\le1$ gives $(a-b)^2/(8v)$ nats. The midpoint attains it and
is the unique maximizing parameter unless the means agree.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, (16.2), p. 315, and Exercise III.19(c), p. 334. The exercise asks for the
Chernoff exponent of the unit-variance shift from zero, with a log-base conversion factor.
The density identity for real tilts, arbitrary common variance, and all optimizers of the
Chernoff-information formula in nats are proved here, not an operational error limit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_shift_chernoff (a b : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    let F := fun t x => gaussianPDFReal a v x ^ (1 - t) * gaussianPDFReal b v x ^ t
    let C := fun t => -log (∫ x : ℝ, F t x)
    (∀ t x, F t x = exp (-(t * (1 - t) * (a - b) ^ 2) / (2 * v)) *
      gaussianPDFReal ((1 - t) * a + t * b) v x) ∧
      IsGreatest (C '' Icc 0 1) ((a - b) ^ 2 / (8 * v)) ∧
      ∀ t, C t = (a - b) ^ 2 / (8 * v) ↔ a = b ∨ t = 1 / 2 := by
  intro F C
  have v0 : 0 < (v:ℝ) := hv
  let k := (√(2*π*(v:ℝ)))⁻¹
  have kp : 0<k := by dsimp [k]; positivity
  have row t x : F t x = exp (-(t*(1-t)*(a-b)^2)/(2*v))*
      gaussianPDFReal ((1-t)*a+t*b) v x := by
    dsimp only [F,gaussianPDFReal_def]; change (k*_)^(_ : ℝ)*(k*_)^(_ : ℝ)=_* (k*_)
    rw [mul_rpow kp.le (exp_pos _).le,mul_rpow kp.le (exp_pos _).le,← exp_mul,← exp_mul]
    have e : (-(x-a)^2/(2*v))*(1-t)+(-(x-b)^2/(2*v))*t =
        -(t*(1-t)*(a-b)^2)/(2*v)+(-(x-((1-t)*a+t*b))^2/(2*v)) := by ring
    calc _ = (k^(1-t)*k^t)*exp ((-(x-a)^2/(2*v))*(1-t)+(-(x-b)^2/(2*v))*t) := by rw [exp_add]; ring
         _ = _ := by rw [← rpow_add kp,sub_add_cancel,rpow_one,e,exp_add]; ring
  have val t : C t = (a-b)^2/(2*v)*(t*(1-t)) := by
    dsimp only [C]; simp_rw [row]; rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ hv.ne',
      mul_one,log_exp]; ring
  have gap t : (a-b)^2/(8*v)-C t=((a-b)*(t-1/2))^2/(2*v) := by rw [val]; ring
  refine ⟨row,⟨⟨1/2,by constructor <;> norm_num,by rw [val]; ring⟩,?_⟩,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    linarith [gap t,div_nonneg (sq_nonneg ((a-b)*(t-1/2))) (by positivity : 0≤2*(v:ℝ))]
  · intro t; constructor
    · intro e; have h := gap t; rw [e,sub_self,eq_comm,div_eq_zero_iff] at h
      rcases h with h|h
      · rcases mul_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp h) with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      · exact ((show (0:ℝ)<2*v by positivity).ne' h).elim
    · rintro (rfl|rfl) <;> rw [val] <;> ring

end InformationTheory
