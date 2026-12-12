/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The best Gaussian reference matches the source mean and variance.**
Let $p$ be a nonnegative integrable Lebesgue density on the real line, of integral one,
mean $m$ and positive variance $s$. Assume integrability of $x p(x)$, $(x-m)^2p(x)$ and
$p(x)\log p(x)$. Among Gaussian reference laws with arbitrary real mean and positive
variance, $N(m,s)$ uniquely minimizes $D(p\Vert N)$. For $N(a,v)$, the excess in nats is
$[\log(v/s)+(s+(m-a)^2)/v-1]/2$. The density $p$ need not be Gaussian or strictly positive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.26(d), displayed Gaussian projection, p. 336. The
exercise asks for the Gaussian projection in the standardized case. The result for an arbitrary
density of given mean and positive variance, exact excess in nats and uniqueness are proved
here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_moment_projection (p : ℝ → ℝ) (hp : ∀ᵐ x, 0 ≤ p x) (pi : Integrable p)
    (pn : ∫ x, p x = 1) (xi : Integrable (fun x => p x * x)) (m : ℝ) (mean : ∫ x, p x * x = m)
    (s : ℝ≥0) (sp : 0 < s) (vi : Integrable (fun x => p x * (x - m) ^ 2))
    (var : ∫ x, p x * (x - m) ^ 2 = s) (ent : Integrable (fun x => p x * log (p x))) :
    let D := fun a v => ∫ x, p x * log (p x / gaussianPDFReal a v x)
    ∀ a (v : ℝ≥0), 0 < v →
      D a v - D m s = (log ((v : ℝ) / s) + ((s : ℝ) + (m - a) ^ 2) / v - 1) / 2 ∧
      D m s ≤ D a v ∧ (D a v = D m s ↔ a = m ∧ v = s) := by
  intro D
  let c := fun (v : ℝ≥0) => log (2*π*(v:ℝ))/2
  have val (a : ℝ) (v : ℝ≥0) (hv : 0<v) :
      D a v = (∫ x,p x*log (p x))+c v+((s:ℝ)+(m-a)^2)/(2*v) := by
    have v0 : 0<(v:ℝ) := hv
    have lg x : log (gaussianPDFReal a v x) = -c v-(x-a)^2/(2*v) := by
      have pos : 0 < 2*π*(v:ℝ) := by positivity
      rw [gaussianPDFReal_def,log_mul (inv_ne_zero (sqrt_pos.mpr pos).ne') (exp_pos _).ne',
        log_inv,log_sqrt pos.le,log_exp]; dsimp [c]; ring
    let z := fun x => p x*(x-a)^2
    have shift x : z x=p x*(x-m)^2+(2*(m-a))*(p x*x)+p x*(a^2-m^2) := by dsimp [z]; ring
    have i1 : Integrable (fun x => p x*(x-m)^2+(2*(m-a))*(p x*x)) := vi.add (xi.const_mul _)
    have iz : Integrable z := by
      simp_rw [show z=fun x => _ from funext shift]
      exact i1.add (pi.mul_const _)
    have ez : ∫ x,z x=(s:ℝ)+(m-a)^2 := by
      simp_rw [shift]; rw [integral_add i1 (pi.mul_const _),integral_add vi (xi.const_mul _),
        integral_const_mul,integral_mul_const,var,mean,pn]; ring
    have eq : (fun x => p x*log (p x/gaussianPDFReal a v x)) =ᵐ[volume]
        fun x => (p x*log (p x)+p x*c v)+z x/(2*v) := hp.mono fun x hx => by
      change p x*log (p x/gaussianPDFReal a v x) = p x*log (p x)+p x*c v+z x/(2*v)
      rcases hx.eq_or_lt with h|h
      · simp [z,← h]
      · rw [log_div h.ne' (gaussianPDFReal_pos _ _ _ hv.ne').ne',lg]; dsimp [z]; ring
    have j : Integrable (fun x => p x*log (p x)+p x*c v) := ent.add (pi.mul_const _)
    dsimp only [D]
    rw [integral_congr_ae eq,integral_add j (iz.div_const _),integral_add ent (pi.mul_const _),
      integral_mul_const,integral_div,ez,pn,one_mul]
  intro a v hv
  have s0 : 0<(s:ℝ) := sp; have v0 : 0<(v:ℝ) := hv
  have diff : D a v-D m s=(log ((v:ℝ)/s)+((s:ℝ)+(m-a)^2)/v-1)/2 := by
    rw [val a v hv,val m s sp,log_div v0.ne' s0.ne']
    dsimp [c]
    rw [log_mul (by positivity : 2*π≠0) v0.ne',log_mul (by positivity : 2*π≠0) s0.ne']
    field_simp
    ring
  have t := log_le_sub_one_of_pos (div_pos s0 v0); rw [log_div s0.ne' v0.ne'] at t
  have nn : D m s ≤ D a v := by
    rw [log_div v0.ne' s0.ne',add_div] at diff
    linarith [div_nonneg (sq_nonneg (m-a)) v0.le]
  refine ⟨diff,nn,?_⟩; constructor
  · intro eq; rw [eq,sub_self,log_div v0.ne' s0.ne',add_div] at diff
    have ve : v=s := by
      by_contra ne; have h := log_lt_sub_one_of_pos (div_pos s0 v0)
        (fun e => ne ((NNReal.coe_injective ((div_eq_one_iff_eq v0.ne').mp e)).symm))
      rw [log_div s0.ne' v0.ne'] at h; linarith [div_nonneg (sq_nonneg (m-a)) v0.le]
    subst v; have e : (m-a)^2/(s:ℝ)=0 := by rw [div_self s0.ne'] at diff; linarith
    exact ⟨by rcases div_eq_zero_iff.mp e with h|h <;> nlinarith [sq_nonneg (m-a)],rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
