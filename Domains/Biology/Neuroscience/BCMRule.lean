/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Bienenstock–Cooper–Munro sliding-threshold plasticity

The linear response, quadratic modification, averaged drift fields, and within-interval
solution predicate describe the BCM system. For measurable input with finite fourth moments
under a probability measure and positive time constants and target activity scale, the main
theorem proves integrability, modification signs for a positive threshold `0 < θ` (zeros at
`0` and `θ`, depression for `0 < v < θ`, potentiation for `θ < v`), the averaged equations,
positivity of a threshold initially positive on `[0,T)`, the quasi-steady equilibrium, and
scaling by factors `1 < c`: the response scales by `c` and the quasi-steady threshold by `c²`.
Threshold positivity follows because `exp (t / τθ) * θ t` is monotone on `[0,T)`:
its derivative is `exp (t / τθ)` times the nonnegative quasi-steady threshold, divided by `τθ`.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual
cortical plasticity: statistical connections, stability conditions", Neural Networks 5(1)
(1992), 3–17, https://doi.org/10.1016/S0893-6080(05)80003-6.
-/

@[expose] public section

namespace WantedExt.Biology.BCMRuleWanted

open MeasureTheory Matrix

/-- The linear postsynaptic response v = w · x = ∑ᵢ wᵢ xᵢ of a neuron with synaptic weight vector
w ∈ ℝⁿ to the input pattern x ∈ ℝⁿ. -/
def response {n : ℕ} (w x : Fin n → ℝ) : ℝ := w ⬝ᵥ x

/-- The quadratic BCM modification function φ(v, θ) = v (v − θ) of the postsynaptic response v and
the modification threshold θ. -/
def modification (v θ : ℝ) : ℝ := v * (v - θ)

/-- The quasi-steady BCM threshold E[(w · u)²] / v₀ for the weight vector w: the expectation under μ
of the squared response to the random input u, divided by the target activity scale v₀. -/
noncomputable def quasiSteadyThreshold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (v₀ : ℝ) (w : Fin n → ℝ) : ℝ :=
  (∫ ω, (response w (u ω)) ^ 2 ∂μ) / v₀

/-- The averaged BCM weight drift (1/τw) E[φ(w · u, θ) u] for the weight vector w and the threshold
θ: the expectation under μ of the modification function at the response w · u times the input u,
divided by the weight time constant τw. -/
noncomputable def weightField {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τw : ℝ) (w : Fin n → ℝ)
    (θ : ℝ) : Fin n → ℝ :=
  τw⁻¹ • ∫ ω, modification (response w (u ω)) θ • u ω ∂μ

/-- The averaged BCM threshold drift (−θ + E[(w · u)²] / v₀) / τθ for the weight vector w and the
threshold θ: the quasi-steady threshold minus θ, divided by the threshold time constant τθ. -/
noncomputable def thresholdField {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τθ v₀ : ℝ) (w : Fin n → ℝ)
    (θ : ℝ) : ℝ :=
  (-θ + quasiSteadyThreshold μ u v₀ w) / τθ

/-- The curves w : ℝ → ℝⁿ and θ : ℝ → ℝ solve the averaged BCM system on [0, T): at every t in
[0, T), w has derivative (1/τw) E[φ(w(t) · u, θ(t)) u] and θ has derivative
(−θ(t) + E[(w(t) · u)²] / v₀) / τθ, both derivatives taken within [0, T), so one-sided at t = 0. -/
def IsBCMSolution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τw τθ v₀ T : ℝ)
    (w : ℝ → Fin n → ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt w (weightField μ u τw (w t) (θ t)) (Set.Ico 0 T) t ∧
      HasDerivWithinAt θ (thresholdField μ u τθ v₀ (w t) (θ t)) (Set.Ico 0 T) t

private theorem response_memLp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (hu₄ : MemLp u 4 μ) (w : Fin n → ℝ) :
    MemLp (fun ω => response w (u ω)) 4 μ := by
  simpa only [response, dotProduct] using
    memLp_finsetSum Finset.univ (fun i _ => (hu₄.eval i).const_mul (w i))

private theorem threshold_positive {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (u : Ω → Fin n → ℝ) (τw τθ v₀ T : ℝ)
    (hτθ : 0 < τθ) (hv₀ : 0 < v₀) (w : ℝ → Fin n → ℝ) (θ : ℝ → ℝ)
    (hsol : IsBCMSolution μ u τw τθ v₀ T w θ) (hθ₀ : 0 < θ 0)
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) : 0 < θ t := by
  have hq (r : ℝ) : 0 ≤ quasiSteadyThreshold μ u v₀ (w r) :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) hv₀.le
  have hd (r : ℝ) (hr : r ∈ Set.Ico 0 T) :
      HasDerivWithinAt (fun s => Real.exp (s / τθ) * θ s)
        (Real.exp (r / τθ) * quasiSteadyThreshold μ u v₀ (w r) / τθ)
        (Set.Ico 0 T) r := by
    convert (((hasDerivWithinAt_id r (Set.Ico 0 T)).div_const τθ).exp.mul
      (hsol r hr).2) using 1
    · rfl
    · simp only [thresholdField, id_eq]
      ring
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun r hr =>
    ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hm : MonotoneOn (fun s => Real.exp (s / τθ) * θ s) (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    · exact fun r hr => (hd r (hsub hr)).continuousWithinAt.mono hsub
    · intro r hr
      exact (hd r (hsub (interior_subset hr))).mono
        (interior_subset.trans hsub)
    · intro r _
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hq r)) hτθ.le
  have hle := hm (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
  have hp : 0 < Real.exp (t / τθ) * θ t :=
    lt_of_lt_of_le (by simpa using hθ₀) hle
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp

/-- The averaged quadratic Bienenstock–Cooper–Munro (BCM) model for a measurable random
input with finite fourth moments and positive time constants and target activity scale.
The modification function vanishes at zero and at the threshold, gives depression between
these values and potentiation above a positive threshold. The two expected drifts are
integrable and give the averaged weight and threshold equations. A solution starting at a
positive threshold retains a positive threshold throughout its interval of existence.

Finite fourth moments are expressed by `MemLp u 4 μ`; in finite dimension this is equivalent
to finite fourth moments of each input coordinate. The quasi-steady threshold is the
nonnegative second response moment divided by `v₀`. It is exactly the zero of the threshold
drift for a fixed weight. Scaling weights by `c > 1` scales the response by `c` and this
threshold by `c²`. This equilibrium identity represents the quasi-steady prescription in the
qualitative adiabatic regime; no singular-perturbation convergence or global existence is
asserted, and the quasi-steady threshold may be zero.

Sources: E. L. Bienenstock, L. N. Cooper, and P. W. Munro, "Theory for the development of neuron
selectivity: orientation specificity and binocular interaction in visual cortex", Journal of
Neuroscience 2(1) (1982), 32–48, https://doi.org/10.1523/JNEUROSCI.02-01-00032.1982;
N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual
cortical plasticity: statistical connections, stability conditions", Neural Networks 5(1)
(1992), 3–17, https://doi.org/10.1016/S0893-6080(05)80003-6. -/
public theorem quadratic_bcm_properties {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → Fin n → ℝ)
    (hu : Measurable u) (hu₄ : MemLp u 4 μ) (τw τθ v₀ : ℝ)
    (hτw : 0 < τw) (hτθ : 0 < τθ) (hv₀ : 0 < v₀) :
    (∀ v θ : ℝ, 0 < θ →
      modification 0 θ = 0 ∧ modification θ θ = 0 ∧
        (0 < v → v < θ → modification v θ < 0) ∧
        (θ < v → 0 < modification v θ)) ∧
    (∀ (w : Fin n → ℝ) (θ : ℝ),
      Integrable (fun ω => (response w (u ω)) ^ 2) μ ∧
        Integrable (fun ω => modification (response w (u ω)) θ • u ω) μ) ∧
    (∀ (w : Fin n → ℝ) (θ : ℝ),
      τw • weightField μ u τw w θ =
          ∫ ω, modification (response w (u ω)) θ • u ω ∂μ ∧
        τθ * thresholdField μ u τθ v₀ w θ =
          -θ + (∫ ω, (response w (u ω)) ^ 2 ∂μ) / v₀) ∧
    (∀ w : Fin n → ℝ, 0 ≤ ∫ ω, (response w (u ω)) ^ 2 ∂μ) ∧
    (∀ (T : ℝ), 0 < T → ∀ (w : ℝ → Fin n → ℝ) (θ : ℝ → ℝ),
      IsBCMSolution μ u τw τθ v₀ T w θ → 0 < θ 0 →
        ∀ t ∈ Set.Ico 0 T, 0 < θ t) ∧
    (∀ w : Fin n → ℝ,
      0 ≤ quasiSteadyThreshold μ u v₀ w ∧
        ∀ θ : ℝ, thresholdField μ u τθ v₀ w θ = 0 ↔
          θ = quasiSteadyThreshold μ u v₀ w) ∧
    (∀ (w : Fin n → ℝ) (c : ℝ), 1 < c →
      (∀ ω : Ω, response (c • w) (u ω) = c * response w (u ω)) ∧
        quasiSteadyThreshold μ u v₀ (c • w) = c ^ 2 * quasiSteadyThreshold μ u v₀ w)
    := by
  have : ENNReal.HolderTriple 4 4 2 :=
    ⟨by
      have hfour : (4 : ENNReal) = 2 * 2 := by norm_num
      rw [hfour, ENNReal.mul_inv, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one] <;> norm_num⟩
  have : ENNReal.HolderTriple 2 2 1 :=
    ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hq (w : Fin n → ℝ) : 0 ≤ ∫ ω, (response w (u ω)) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨?_, ?_, ?_, hq, ?_, ?_, ?_⟩
  · intro v θ hθ
    refine ⟨by simp [modification], by simp [modification], ?_, ?_⟩
    · intro hv hvθ
      exact mul_neg_of_pos_of_neg hv (sub_neg.mpr hvθ)
    · intro hθv
      exact mul_pos (lt_trans hθ hθv) (sub_pos.mpr hθv)
  · intro w θ
    have hr := response_memLp μ u hu₄ w
    have hs : MemLp (fun ω => (response w (u ω)) ^ 2) 2 μ := by
      simpa only [pow_two] using hr.fun_mul hr
    have hm : MemLp (fun ω => modification (response w (u ω)) θ) 2 μ :=
      hr.fun_mul (hr.sub (memLp_const θ))
    have hi : MemLp (fun ω => modification (response w (u ω)) θ • u ω) 1 μ :=
      hm.smul (hu₄.mono_exponent (p := 2) (by norm_num))
    exact ⟨hs.integrable (by norm_num),
      ⟨hm.aestronglyMeasurable.smul hu.aestronglyMeasurable, (hi.integrable le_rfl).2⟩⟩
  · intro w θ
    constructor
    · simp [weightField, smul_smul, hτw.ne']
    · unfold thresholdField quasiSteadyThreshold
      field_simp [hτθ.ne']
  · intro T _ w θ hsol hθ₀ t ht
    exact threshold_positive μ u τw τθ v₀ T hτθ hv₀ w θ hsol hθ₀ t ht
  · intro w
    refine ⟨div_nonneg (hq w) hv₀.le, ?_⟩
    intro θ
    rw [thresholdField, div_eq_zero_iff]
    simp only [hτθ.ne', or_false]
    constructor <;> intro h <;> linarith
  · intro w c _
    have hr (ω : Ω) : response (c • w) (u ω) = c * response w (u ω) := by
      exact smul_dotProduct c w (u ω)
    refine ⟨hr, ?_⟩
    unfold quasiSteadyThreshold
    simp_rw [hr, mul_pow]
    rw [integral_const_mul]
    ring

end WantedExt.Biology.BCMRuleWanted
