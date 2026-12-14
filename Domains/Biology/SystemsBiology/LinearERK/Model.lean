/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CompartmentKinetics.Absorption.Model
public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reduced linear ERK model and its exact trajectory -/

open Set

@[expose] public section

namespace Domains.Biology.SystemsBiology.LinearERK

/-- The reduced rates and processivity of the linear ERK system.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eqs. (10)–(11)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
structure Parameters where
  /-- Effective first phosphorylation rate. -/
  k₁ : ℝ
  /-- Effective second phosphorylation rate. -/
  k₂ : ℝ
  /-- Fraction that passes directly from the unmodified to doubly modified form. -/
  processivity : ℝ

/-- The parameter domain of `prediction_injective_three`. The two rates may be
identical, and zero processivity is allowed. Processivity one is excluded.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (11) and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
def Admissible (P : Parameters) : Prop :=
  0 < P.k₁ ∧ 0 < P.k₂ ∧ 0 ≤ P.processivity ∧ P.processivity < 1

/-- The first-step coefficient `(1 - processivity) * k₁` into singly phosphorylated ERK.
See `eq_of_two_observations` for identifiability from observations.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10b)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
def influx (P : Parameters) : ℝ := (1 - P.processivity) * P.k₁

/-- The three combinations from Eq. (11) (not checked against the source here). The
definition is total, with `x / 0 = 0`; the reduction uses it where both denominator
sums are nonzero. This does not claim recovery of the microscopic parameters.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (11)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def reducedParameters (E f₁ c₁ r₁ f₂ c₂ r₂ : ℝ) : Parameters :=
  ⟨E * f₁ * c₁ / (c₁ + r₁), E * f₂ * c₂ / (c₂ + r₂), c₂ / (c₂ + r₂)⟩

/-- Integrating-factor kernel for the difference of the two decay rates. The value
at zero gap is the linear branch, not the totalized quotient by zero.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §4.4 and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This rewrites the distinct-rate solution in integrating-factor coordinates.

This is `MathlibExt.Biology.Epidemiology.SIS.growthIntegral` (also
`MathlibExt.Probability.FellerBranchingDiffusion.growth`); see `kernel_eq_growthIntegral`. -/
noncomputable def kernel (gap t : ℝ) : ℝ :=
  if gap = 0 then t else (Real.exp (gap * t) - 1) / gap

theorem kernel_eq_growthIntegral (gap t : ℝ) :
    kernel gap t = MathlibExt.Biology.Epidemiology.SIS.growthIntegral gap t := rfl

/-- The known zero initial condition of the singly modified compartment appears
as a zero of the kernel for every rate gap.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
theorem kernel_zero_time (gap : ℝ) : kernel gap 0 = 0 := by
  unfold kernel
  split <;> simp

private theorem hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (r * s)) (r * Real.exp (r * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul r).exp)

/-- The derivative of the kernel is a single exponential, including at equal rates.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Appendix A.4, Eqs. (16)–(17)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Differentiating the difference quotient cancels the nonzero gap. -/
theorem hasDerivAt_kernel (gap t : ℝ) : HasDerivAt (kernel gap) (Real.exp (gap * t)) t := by
  by_cases h : gap = 0
  · have hk : kernel gap = id := funext fun s => by simp [kernel, h]
    rw [hk, h, zero_mul, Real.exp_zero]
    exact hasDerivAt_id t
  · have hk : kernel gap = fun s => (Real.exp (gap * s) - 1) / gap :=
      funext fun s => by simp [kernel, h]
    rw [hk]
    simpa [mul_div_cancel_left₀ _ h] using
      (((hasDerivAt_exp_mul gap t).sub_const 1).div_const gap)

/-- The identity `exp (gap * t) = 1 + gap * kernel gap t`. Together with
`hasDerivAt_kernel`, it gives the integrating-factor equation `K' = 1 + gap * K`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

This is an algebraic identity in the two rate cases. -/
theorem exp_eq_one_add_gap_mul_kernel (gap t : ℝ) :
    Real.exp (gap * t) = 1 + gap * kernel gap t := by
  by_cases h : gap = 0
  · simp [h]
  · simp only [kernel, ite_eq_right h, mul_comm gap, div_mul_cancel₀ _ h]
    ring

/-- Unphosphorylated ERK under the experiment's known initial amount `5`.
This matches the oral-absorption depot amount with `D = 5` and `ka = k₁`;
see `s₀_eq_depotAmount`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10a) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def s₀ (P : Parameters) (t : ℝ) : ℝ := 5 * Real.exp (-P.k₁ * t)

/-- Singly phosphorylated ERK, including the repeated-rate branch. This matches the
oral-absorption canonical central amount with `F = 1 - processivity`, `D = 5`,
`ka = k₁`, and `k = k₂`; see `s₁_eq_centralAmountCanonical`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10b) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def s₁ (P : Parameters) (t : ℝ) : ℝ :=
  s₀ P t * influx P * kernel (P.k₁ - P.k₂) t

/-- Doubly phosphorylated ERK, using conservation of the initial amount.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10c) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
noncomputable def s₂ (P : Parameters) (t : ℝ) : ℝ := 5 - s₀ P t - s₁ P t

/-- The closed form for the singly modified compartment at equal and distinct rates
(the paper's two branches, not checked against the source here). This is the
closed form of the oral-absorption canonical central amount with
`F = 1 - processivity`, `D = 5`, `ka = k₁`, and `k = k₂`; see
`s₁_eq_centralAmountCanonical`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §4.4 and Appendix A.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Undo the integrating factor and simplify the exponential products. -/
theorem s₁_eq_branches (P : Parameters) (t : ℝ) :
    s₁ P t = if P.k₁ = P.k₂ then 5 * P.k₁ * (1 - P.processivity) * t * Real.exp (-P.k₁ * t)
      else 5 * P.k₁ * (1 - P.processivity) *
        (Real.exp (-P.k₂ * t) - Real.exp (-P.k₁ * t)) / (P.k₁ - P.k₂) := by
  by_cases h : P.k₁ = P.k₂
  · simp [s₁, s₀, influx, kernel, h]
    ring
  · have hn : P.k₁ - P.k₂ ≠ 0 := sub_ne_zero.mpr h
    have he : Real.exp (-P.k₁ * t) * Real.exp ((P.k₁ - P.k₂) * t) = Real.exp (-P.k₂ * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [s₁, s₀, influx, kernel, ite_eq_right hn, ite_eq_right h]
    rw [← mul_div_assoc, mul_sub]
    rw [show 5 * Real.exp (-P.k₁ * t) * ((1 - P.processivity) * P.k₁) *
        Real.exp ((P.k₁ - P.k₂) * t) =
        5 * ((1 - P.processivity) * P.k₁) *
          (Real.exp (-P.k₁ * t) * Real.exp ((P.k₁ - P.k₂) * t)) by ring, he]
    ring

/-- The initial values used to define the prediction map, not free nuisance parameters.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/). -/
theorem initial_values (P : Parameters) : s₀ P 0 = 5 ∧ s₁ P 0 = 0 ∧ s₂ P 0 = 0 := by
  simp [s₂, s₁, s₀, kernel_zero_time]

/-- The explicit unphosphorylated trajectory solves Eq. (10a).

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10a)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Differentiate the single exponential. -/
theorem hasDerivAt_s₀ (P : Parameters) (t : ℝ) : HasDerivAt (s₀ P) (-P.k₁ * s₀ P t) t := by
  have he : -P.k₁ * s₀ P t = 5 * (-P.k₁ * Real.exp (-P.k₁ * t)) := by
    unfold s₀
    ring
  rw [he]
  exact (hasDerivAt_exp_mul (-P.k₁) t).const_mul 5

/-- The explicit singly phosphorylated trajectory solves Eq. (10b).

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10b)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Use the product rule and the kernel equation, including the repeated-rate case. -/
theorem hasDerivAt_s₁ (P : Parameters) (t : ℝ) :
    HasDerivAt (s₁ P) (-P.k₂ * s₁ P t + influx P * s₀ P t) t := by
  have he : -P.k₂ * s₁ P t + influx P * s₀ P t =
      (-P.k₁ * s₀ P t * influx P) * kernel (P.k₁ - P.k₂) t +
        s₀ P t * influx P * Real.exp ((P.k₁ - P.k₂) * t) := by
    rw [exp_eq_one_add_gap_mul_kernel]
    unfold s₁
    ring
  rw [he]
  exact ((hasDerivAt_s₀ P t).mul_const (influx P)).mul (hasDerivAt_kernel (P.k₁ - P.k₂) t)

/-- Under initial amount `5` and first rate `k₁`, the unphosphorylated trajectory equals
the depot amount of the existing compartment model at every real time.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10a)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

The identification with the depot model is derived here. -/
theorem s₀_eq_depotAmount (P : Parameters) (t : ℝ) :
    s₀ P t = MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.depotAmount
      5 P.k₁ t := rfl

open MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model
  (centralAmountCanonical centralAmountCanonical_eq_of_forall_hasDerivAt)

/-- The singly phosphorylated trajectory equals the existing canonical central amount
with fraction `1 - processivity`, initial depot amount `5`, and rates `k₁` and `k₂`.
This holds at every real time, including when the rates coincide.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10b)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

The identification with the central amount is derived here by uniqueness for the
existing compartment equation. -/
theorem s₁_eq_centralAmountCanonical (P : Parameters) (t : ℝ) :
    s₁ P t = centralAmountCanonical (1 - P.processivity) 5 P.k₁ P.k₂ t := by
  refine (centralAmountCanonical_eq_of_forall_hasDerivAt ?_ (initial_values P).2.1 t).symm
  intro u
  convert hasDerivAt_s₁ P u using 1
  rw [s₀_eq_depotAmount]
  unfold influx
  ring

/-- The doubly phosphorylated trajectory solves Eq. (10c); the opposite signs of
the other two derivatives encode conservation.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10c)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Differentiate the conserved-total expression for `s₂`. -/
theorem hasDerivAt_s₂ (P : Parameters) (t : ℝ) :
    HasDerivAt (s₂ P) (P.processivity * P.k₁ * s₀ P t + P.k₂ * s₁ P t) t := by
  have he : P.processivity * P.k₁ * s₀ P t + P.k₂ * s₁ P t =
      0 - (-P.k₁ * s₀ P t) - (-P.k₂ * s₁ P t + influx P * s₀ P t) := by
    unfold influx
    ring
  rw [he]
  exact ((hasDerivAt_const t (5 : ℝ)).sub (hasDerivAt_s₀ P t)).sub (hasDerivAt_s₁ P t)

private theorem eq_at_zero_derivative {f : ℝ → ℝ} (hd : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have eq_of_lt {a b : ℝ} (h : a < b) : f a = f b := by
    obtain ⟨c, _, hz⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc.continuousOn
      (fun x _ => hd x)
    exact (sub_eq_zero.mp ((div_eq_iff (sub_ne_zero.mpr h.ne')).mp hz.symm |>.trans
      (zero_mul _))).symm
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact eq_of_lt h
  · rfl
  · exact (eq_of_lt h).symm

private theorem eq_of_decay {f : ℝ → ℝ} {r : ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (-r * f t) t) : f = 0 := by
  have he (t : ℝ) : HasDerivAt (fun x => Real.exp (r * x) * f x) 0 t := by
    have h := (hasDerivAt_exp_mul r t).mul (hd t)
    convert h using 1
    ring
  funext t
  have ht := eq_at_zero_derivative he t
  rw [h0, mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)

/-- The explicit trajectory is the unique solution of the reduced equations with
initial condition `(5,0,0)` among functions satisfying the derivative equations
at every real time. The statement includes a repeated rate but does not cover
solutions given only for `t ≥ 0`.

Source: Marsh, Dufresne, Byrne and Harrington, [PMC9588486, Eq. (10) and §4.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC9588486/).

Subtract the explicit solution and solve the resulting homogeneous equations in
compartment order by an integrating factor. -/
theorem trajectory_unique (P : Parameters) {x₀ x₁ x₂ : ℝ → ℝ}
    (h₀ : x₀ 0 = 5) (h₁ : x₁ 0 = 0) (h₂ : x₂ 0 = 0)
    (hd₀ : ∀ t, HasDerivAt x₀ (-P.k₁ * x₀ t) t)
    (hd₁ : ∀ t, HasDerivAt x₁ (-P.k₂ * x₁ t + influx P * x₀ t) t)
    (hd₂ : ∀ t, HasDerivAt x₂ (P.processivity * P.k₁ * x₀ t + P.k₂ * x₁ t) t) :
    x₀ = s₀ P ∧ x₁ = s₁ P ∧ x₂ = s₂ P := by
  obtain ⟨hs₀, hs₁, hs₂⟩ := initial_values P
  have e₀ : x₀ = s₀ P := by
    apply sub_eq_zero.mp
    apply eq_of_decay (r := P.k₁) (by simp [h₀, hs₀])
    intro t
    simpa only [Pi.sub_apply, mul_sub] using (hd₀ t).sub (hasDerivAt_s₀ P t)
  have e₁ : x₁ = s₁ P := by
    apply sub_eq_zero.mp
    apply eq_of_decay (r := P.k₂) (by simp [h₁, hs₁])
    intro t
    have h := (hd₁ t).sub (hasDerivAt_s₁ P t)
    rw [e₀] at h
    simpa only [Pi.sub_apply, mul_sub, add_sub_add_right_eq_sub] using h
  have e₂ : x₂ = s₂ P := by
    have h (t : ℝ) : HasDerivAt (x₂ - s₂ P) 0 t := by
      have he := (hd₂ t).sub (hasDerivAt_s₂ P t)
      rwa [e₀, e₁, sub_self] at he
    funext t
    have he := eq_at_zero_derivative h t
    simpa only [Pi.sub_apply, h₂, hs₂, sub_self, sub_eq_zero] using he
  exact ⟨e₀, e₁, e₂⟩

end Domains.Biology.SystemsBiology.LinearERK
