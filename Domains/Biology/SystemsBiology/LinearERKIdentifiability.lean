/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Calculus.ExponentialDerivativeSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global structural identifiability of the linear ERK model

A measurement comprises the three concentrations at a specified time, not derivatives or
an entire trajectory. The first component identifies the first rate. Removing its exponential
factor from the middle component gives a primitive of a single exponential, even when the two
rates coincide. Three values of this primitive identify its amplitude and exponent.
-/

@[expose] public section

namespace LinearERK

/-- For real effective parameters `(k, l, p)` and real time `t`, the concentrations are
`S₀ = 5 exp(-k t)`, `S₂ = 5 - S₀ - S₁`, and `S₁ = 5 k (1-p) t exp(-k t)` when `k = l`,
otherwise `S₁ = 5 k (1-p) (exp(-l t) - exp(-k t)) / (k-l)`. The analytic expression is
extended to all real parameters; the identifiability theorem restricts it to the model domain.

Sources: L. Marsh, E. Dufresne, H. M. Byrne and H. A. Harrington, *Algebra, Geometry and
Topology of ERK Kinetics*, Sect. 4, analytic solution of (10) from `(5,0,0)`,
https://doi.org/10.1007/s11538-022-01088-2. -/
noncomputable def concentrations (θ : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let (k, l, p) := θ
  let s₀ := 5 * Real.exp (-k * t)
  let s₁ := if k = l then 5 * k * (1 - p) * t * Real.exp (-k * t)
    else 5 * k * (1 - p) * (Real.exp (-l * t) - Real.exp (-k * t)) / (k - l)
  (s₀, s₁, 5 - s₀ - s₁)

private noncomputable def response (d : ℝ) : ℝ → ℝ :=
  if d = 0 then id else fun x => (Real.exp (d * x) - 1) / d

private theorem hasDerivAt_response (d x : ℝ) :
    HasDerivAt (response d) (Real.exp (d * x)) x := by
  by_cases hd : d = 0
  · subst d
    simpa [response] using hasDerivAt_id x
  · have h := (((hasDerivAt_id x).const_mul d).exp.sub_const 1).div_const d
    simpa [response, hd] using h

private theorem normalized_middle (k l p t : ℝ) :
    (concentrations (k, l, p) t).2.1 =
      (5 * Real.exp (-k * t)) * ((k * (1 - p)) * response (k - l) t) := by
  by_cases h : k = l
  · subst l
    simp only [concentrations, ite_true, sub_self, response, id_eq]
    ring
  · have he : Real.exp (-l * t) = Real.exp (-k * t) * Real.exp ((k - l) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [concentrations, ite_eq_right h, response, ite_eq_right (sub_ne_zero.mpr h), he]
    ring

/-- At time zero the concentrations are `(5,0,0)` for every real parameter triple `(k,l,p)`.

Sources: L. Marsh, E. Dufresne, H. M. Byrne and H. A. Harrington, *Algebra, Geometry and
Topology of ERK Kinetics*, Sect. 4, initial conditions for (10),
https://doi.org/10.1007/s11538-022-01088-2. -/
@[simp] theorem concentrations_zero (θ : ℝ × ℝ × ℝ) : concentrations θ 0 = (5, 0, 0) := by
  rcases θ with ⟨k, l, p⟩
  by_cases h : k = l <;> simp [concentrations, h]

/-- At any three distinct nonzero real times `t i`, the prediction map taking `(k,l,p)` to
all three concentrations at each `t i` is injective on `k > 0`, `l > 0`, `0 ≤ p < 1`.
The concentrations are the analytic solution with initial value `(5,0,0)` and include the
case of coincident rates. This concerns noiseless observations, not confidence regions.

Sources: L. Marsh, E. Dufresne, H. M. Byrne and H. A. Harrington, *Algebra, Geometry and
Topology of ERK Kinetics*, Sect. 4, Definition 5 and Appendix A.4, Proposition 20
(stated there for `0 < t₁ < t₂ < t₃`; the arbitrary nonzero real times form is derived here),
https://doi.org/10.1007/s11538-022-01088-2. -/
theorem predictionMap_injOn (t : Fin 3 → ℝ) (ht : Function.Injective t) (hn : ∀ i, t i ≠ 0) :
    Set.InjOn (fun (θ : ℝ × ℝ × ℝ) (i : Fin 3) => concentrations θ (t i))
      {θ | 0 < θ.1 ∧ 0 < θ.2.1 ∧ θ.2.2 ∈ Set.Ico 0 1} := by
  rintro ⟨k, l, p⟩ ⟨hk, _, _, hp⟩ ⟨k', l', p'⟩ _ he
  have hfirst := congrArg Prod.fst (congrFun he 0)
  change 5 * Real.exp (-k * t 0) = 5 * Real.exp (-k' * t 0) at hfirst
  have harg := Real.exp_injective (mul_left_cancel₀ (by norm_num : (5 : ℝ) ≠ 0) hfirst)
  have hrate : k = k' := neg_inj.mp (mul_right_cancel₀ (hn 0) harg)
  subst k'
  have hs (i : Fin 3) : (k * (1 - p)) * response (k - l) (t i) =
      (k * (1 - p')) * response (k - l') (t i) := by
    have hm := congrArg (fun s : ℝ × ℝ × ℝ => s.2.1) (congrFun he i)
    change (concentrations (k, l, p) (t i)).2.1 = (concentrations (k, l', p') (t i)).2.1 at hm
    rw [normalized_middle, normalized_middle] at hm
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)) hm
  obtain ⟨hamp, hexp⟩ := Real.exp_derivative_parameters_eq_of_three_values
    (mul_ne_zero hk.ne' (sub_ne_zero.mpr hp.ne'))
    (fun x => (hasDerivAt_response (k - l) x).const_mul (k * (1 - p)))
    (fun x => (hasDerivAt_response (k - l') x).const_mul (k * (1 - p'))) ht hs
  have hprocess := mul_left_cancel₀ hk.ne' hamp
  congr 2 <;> linarith

end LinearERK
