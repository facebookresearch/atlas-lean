/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TeamGame.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Solutions of the constrained adaptive dynamics of the team game

For `f₀ ∈ L^p[0, 1]`, `1 ≤ p ≤ ∞`, the constrained adaptive dynamics `∂ₜ f = A f`, `f(0) = f₀`
has a solution `α : [0, ∞) → L^p[0, 1]` (`adaptiveSolution`, `isAdaptiveSolution`), built as in the
source: if `w(f₀) ≥ 0`, it is the flow of the projected gradient `A_c`, which keeps `w` constant;
if `w(f₀) < 0`, it is the flow of the selection gradient until `w` first reaches `0`, and the flow
of `A_c` from then on. Each flow is the exponential `t ↦ exp(t L) f` of a bounded operator
(`linearFlow`).

## Main definitions

* `IsAdaptiveSolution f₀ α`: `α` is continuous, `α 0 = f₀`, and at every `t ≥ 0` it has the right
  derivative `A (α t)`.

## Implementation notes

The results of this module are undocumented; the page theorem
`Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` collects them.

* `isAdaptiveSolution`: the solution exists for every `f₀`.
* `mcaFunctional_adaptiveSolution_le`: if `w(f₀) ≤ 0`, then `w(α t) ≤ 0` for all `t ≥ 0`.
* `meanAbility_adaptiveSolution`: if `∫₀¹ f₀ ≠ 0` and `MCA(f₀) = 1/2`, then `MCA(α t) = 1/2`.
* `eLpNorm_two_adaptiveSolution`: if `w(f₀) = 0` and `p ≥ 2`, then `‖α t‖_{L²} = ‖f₀‖_{L²}`,
  since `∫₀¹ f A_c f = E[f, f] - 12 w(∇E(f)) w(f) = 0` on `{w = 0}`.

At the switching time the solution has only a right derivative, since the selection gradient and
the projected gradient differ there in general. Like the source, this module claims no
uniqueness.

## References

* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  Theorem 3.8 and its proof.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Domains.Biology.Ecology.TeamGame

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

local notation "E" => Lp ℝ p unitMeasure

/-! ### Flows of bounded operators -/

-- The flow `t ↦ exp(t L) f` of a bounded operator `L`.
noncomputable def linearFlow (L : E →L[ℝ] E) (t : ℝ) (f : E) : E :=
  NormedSpace.exp (t • L) f

-- The flow starts at its initial value.
theorem linearFlow_zero (L : E →L[ℝ] E) (f : E) : linearFlow L 0 f = f := by
  change NormedSpace.exp ((0 : ℝ) • L) f = f
  rw [zero_smul ℝ L, NormedSpace.exp_zero]
  rfl

-- The flow of `L` solves `∂ₜ f = L f`.
theorem hasDerivAt_linearFlow (L : E →L[ℝ] E) (f : E) (t : ℝ) :
    HasDerivAt (fun s => linearFlow L s f) (L (linearFlow L t f)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  have := (ContinuousLinearMap.apply ℝ E f).hasFDerivAt.comp_hasDerivAt t h
  simpa [linearFlow, Function.comp_def] using this

-- The flow is continuous in time.
theorem continuous_linearFlow (L : E →L[ℝ] E) (f : E) : Continuous fun s => linearFlow L s f :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_linearFlow L f t).continuousAt

-- A bounded linear functional `φ` with `φ ∘ L = 0` is constant along the flow of `L`.
theorem apply_linearFlow_eq {L : E →L[ℝ] E} {φ : E →L[ℝ] ℝ} (hφ : ∀ g, φ (L g) = 0) (f : E)
    (t : ℝ) : φ (linearFlow L t f) = φ f := by
  have hd : ∀ s, HasDerivAt (fun s => φ (linearFlow L s f)) 0 s := fun s => by
    have := φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linearFlow L f s)
    simpa [Function.comp_def, hφ] using this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) fun s => (hd s).deriv
  rw [this t 0, linearFlow_zero]

/-! ### The solution -/

/-- **Solution of the constrained adaptive dynamics.** `α : ℝ → L^p[0, 1]` solves `∂ₜ f = A f`,
`f(0) = f₀`, on `[0, ∞)`: it is continuous, `α 0 = f₀`, and at every `t ≥ 0` it has the right
derivative `A (α t)`.

Source: introduced here, for the solutions of the initial value problem of C.-J. Karlsson,
P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution",
Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §3.3, Eq. (23),
which is stated there for curves `α : [0, ∞) → L^p[0, 1]` (Theorem 3.8). -/
def IsAdaptiveSolution (f₀ : E) (α : ℝ → E) : Prop :=
  Continuous α ∧ α 0 = f₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt α (adaptiveOperator (α t)) (Ici t) t

-- The times `t ≥ 0` at which the selection-gradient flow has `w ≥ 0`.
def reachingTimes (f₀ : E) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 ≤ mcaFunctional (linearFlow gradient t f₀)}

-- The first time the selection-gradient flow reaches `w = 0`.
noncomputable def hittingTime (f₀ : E) : ℝ := sInf (reachingTimes f₀)

open Classical in
-- The solution of the source's proof of Theorem 3.8.
noncomputable def adaptiveSolution (f₀ : E) (t : ℝ) : E :=
  if 0 ≤ mcaFunctional f₀ then linearFlow projectedGradient t f₀
  else if (reachingTimes f₀).Nonempty then
    (if t ≤ hittingTime f₀ then linearFlow gradient t f₀
      else linearFlow projectedGradient (t - hittingTime f₀)
        (linearFlow gradient (hittingTime f₀) f₀))
  else linearFlow gradient t f₀

-- The flow of the projected gradient keeps `w` constant.
theorem mcaFunctional_linearFlow_projectedGradient (t : ℝ) (f : E) :
    mcaFunctional (linearFlow projectedGradient t f) = mcaFunctional f :=
  apply_linearFlow_eq mcaFunctional_projectedGradient f t

-- Properties of the hitting time.
theorem hittingTime_spec {f₀ : E} (hw : mcaFunctional f₀ < 0) (hne : (reachingTimes f₀).Nonempty) :
    0 < hittingTime f₀ ∧ mcaFunctional (linearFlow gradient (hittingTime f₀) f₀) = 0 ∧
      ∀ t, 0 ≤ t → t < hittingTime f₀ → mcaFunctional (linearFlow gradient t f₀) < 0 := by
  have hc : Continuous fun t => mcaFunctional (linearFlow gradient t f₀) :=
    mcaFunctional.continuous.comp (continuous_linearFlow gradient f₀)
  have hclosed : IsClosed (reachingTimes f₀) :=
    isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hbdd : BddBelow (reachingTimes f₀) := ⟨0, fun t ht => ht.1⟩
  have hmem : hittingTime f₀ ∈ reachingTimes f₀ := hclosed.csInf_mem hne hbdd
  have hbefore : ∀ t, 0 ≤ t → t < hittingTime f₀ → mcaFunctional (linearFlow gradient t f₀) < 0 :=
    fun t ht htτ => by
      by_contra! h
      exact absurd (csInf_le hbdd ⟨ht, h⟩) (not_le.2 htτ)
  have hpos : 0 < hittingTime f₀ := by
    rcases eq_or_lt_of_le hmem.1 with h | h
    · have := hmem.2
      rw [← h, linearFlow_zero] at this
      linarith
    · exact h
  refine ⟨hpos, le_antisymm ?_ hmem.2, hbefore⟩
  have hlim : Tendsto (fun t => mcaFunctional (linearFlow gradient t f₀)) (𝓝[<] hittingTime f₀)
      (𝓝 (mcaFunctional (linearFlow gradient (hittingTime f₀) f₀))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
  exact (hbefore t ht.1.le ht.2).le

-- The solution solves the constrained adaptive dynamics.
theorem isAdaptiveSolution (f₀ : E) : IsAdaptiveSolution f₀ (adaptiveSolution f₀) := by
  by_cases hw : 0 ≤ mcaFunctional f₀
  · have heq : adaptiveSolution f₀ = fun t => linearFlow projectedGradient t f₀ := by
      funext t; simp [adaptiveSolution, hw]
    rw [heq]
    refine ⟨continuous_linearFlow _ _, linearFlow_zero _ _, fun t _ => ?_⟩
    have hA : adaptiveOperator (linearFlow projectedGradient t f₀) =
        projectedGradient (linearFlow projectedGradient t f₀) := by
      rw [adaptiveOperator, ite_eq_left (by rwa [mcaFunctional_linearFlow_projectedGradient])]
    rw [hA]
    exact (hasDerivAt_linearFlow _ _ t).hasDerivWithinAt
  push Not at hw
  by_cases hne : (reachingTimes f₀).Nonempty
  · obtain ⟨hτ0, hτw, hbefore⟩ := hittingTime_spec hw hne
    set τ := hittingTime f₀
    set g₁ := linearFlow gradient τ f₀
    have heq : adaptiveSolution f₀ = fun t =>
        if t ≤ τ then linearFlow gradient t f₀ else linearFlow projectedGradient (t - τ) g₁ := by
      funext t; simp [adaptiveSolution, not_le.2 hw, hne, τ, g₁]
    rw [heq]
    have hcont : Continuous fun t =>
        if t ≤ τ then linearFlow gradient t f₀ else linearFlow projectedGradient (t - τ) g₁ :=
      Continuous.if_le (continuous_linearFlow _ _)
        ((continuous_linearFlow _ _).comp (continuous_id.sub continuous_const)) continuous_id
        continuous_const fun t ht => by simp [ht, linearFlow_zero, g₁]
    refine ⟨hcont, by simp [hτ0.le, linearFlow_zero], fun t ht => ?_⟩
    beta_reduce
    rcases lt_or_ge t τ with htτ | htτ
    · -- before the switch
      have hval : (if t ≤ τ then linearFlow gradient t f₀
          else linearFlow projectedGradient (t - τ) g₁) = linearFlow gradient t f₀ := by
        simp [htτ.le]
      rw [hval, adaptiveOperator, ite_eq_right (not_le.2 (hbefore t ht htτ))]
      refine ((hasDerivAt_linearFlow gradient f₀ t).hasDerivWithinAt
        (s := Ici t)).congr_of_eventuallyEq ?_ (by simp [htτ.le])
      filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds htτ)] with s hs
      simp [hs.2.le]
    · -- after the switch
      have hγ : ∀ s, τ ≤ s → (if s ≤ τ then linearFlow gradient s f₀
          else linearFlow projectedGradient (s - τ) g₁) = linearFlow projectedGradient (s - τ) g₁ :=
        fun s hs => by
          rcases eq_or_lt_of_le hs with h | h
          · simp [← h, linearFlow_zero, g₁]
          · simp [not_le.2 h]
      rw [hγ t htτ]
      have hA : adaptiveOperator (linearFlow projectedGradient (t - τ) g₁) =
          projectedGradient (linearFlow projectedGradient (t - τ) g₁) := by
        rw [adaptiveOperator, ite_eq_left (by
          rw [mcaFunctional_linearFlow_projectedGradient, hτw])]
      rw [hA]
      have hd : HasDerivAt (fun s => linearFlow projectedGradient (s - τ) g₁)
          (projectedGradient (linearFlow projectedGradient (t - τ) g₁)) t := by
        have := (hasDerivAt_linearFlow projectedGradient g₁ (t - τ)).scomp t
          ((hasDerivAt_id' t).sub_const τ)
        simpa [Function.comp_def] using this
      refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hγ t htτ)
      filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      exact hγ s (htτ.trans hs)
  · -- the constraint is never reached
    have heq : adaptiveSolution f₀ = fun t => linearFlow gradient t f₀ := by
      funext t; simp [adaptiveSolution, not_le.2 hw, hne]
    rw [heq]
    refine ⟨continuous_linearFlow _ _, linearFlow_zero _ _, fun t ht => ?_⟩
    have hneg : mcaFunctional (linearFlow gradient t f₀) < 0 := by
      by_contra! h
      exact hne ⟨t, ht, h⟩
    rw [adaptiveOperator, ite_eq_right (not_le.2 hneg)]
    exact (hasDerivAt_linearFlow _ _ t).hasDerivWithinAt

-- Along the solution, `w ≤ 0` holds for all `t ≥ 0` if it holds at `0`.
theorem mcaFunctional_adaptiveSolution_le {f₀ : E} (hw : mcaFunctional f₀ ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) : mcaFunctional (adaptiveSolution f₀ t) ≤ 0 := by
  by_cases hw0 : 0 ≤ mcaFunctional f₀
  · simp only [adaptiveSolution, hw0, ↓reduceIte, mcaFunctional_linearFlow_projectedGradient]
    exact hw
  push Not at hw0
  by_cases hne : (reachingTimes f₀).Nonempty
  · obtain ⟨hτ0, hτw, hbefore⟩ := hittingTime_spec hw0 hne
    simp only [adaptiveSolution, not_le.2 hw0, hne, ↓reduceIte]
    split_ifs with h
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h', hτw]
      · exact (hbefore t ht h').le
    · rw [mcaFunctional_linearFlow_projectedGradient, hτw]
  · simp only [adaptiveSolution, not_le.2 hw0, hne, ↓reduceIte]
    by_contra! h
    exact hne ⟨t, ht, h.le⟩

-- If `w(f₀) = 0`, the solution is the flow of the projected gradient.
theorem adaptiveSolution_of_mcaFunctional_eq_zero {f₀ : E} (hw : mcaFunctional f₀ = 0) :
    adaptiveSolution f₀ = fun t => linearFlow projectedGradient t f₀ := by
  funext t; simp [adaptiveSolution, hw]

-- The mean competitive ability of an element of `L^p[0, 1]` is `1/2` exactly when `w = 0`, for a
-- nonzero mass.
theorem meanAbility_eq_half_iff (f : E) (h0 : massFunctional f ≠ 0) :
    meanAbility f = 1 / 2 ↔ mcaFunctional f = 0 := by
  rw [massFunctional_apply] at h0
  have hf : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact integrable_of_lp f
  have hy : IntervalIntegrable (fun y => y * f y) volume 0 1 :=
    hf.continuousOn_mul (continuousOn_id' _)
  have hw : mcaFunctional f = (∫ x in (0 : ℝ)..1, x * f x) - 1 / 2 * ∫ x in (0 : ℝ)..1, f x := by
    rw [mcaFunctional_apply, mcaExcess, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hy (hf.const_mul _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [meanAbility, div_eq_iff h0, hw, sub_eq_zero]

-- If `∫₀¹ f₀ ≠ 0` and `MCA(f₀) = 1/2`, the solution keeps `MCA = 1/2`.
theorem meanAbility_adaptiveSolution {f₀ : E} (h0 : massFunctional f₀ ≠ 0)
    (h : meanAbility f₀ = 1 / 2) (t : ℝ) : meanAbility (adaptiveSolution f₀ t) = 1 / 2 := by
  have hw := (meanAbility_eq_half_iff f₀ h0).1 h
  rw [adaptiveSolution_of_mcaFunctional_eq_zero hw]
  have hmass : massFunctional (linearFlow projectedGradient t f₀) = massFunctional f₀ := by
    have hd : ∀ s, HasDerivAt (fun s => massFunctional (linearFlow projectedGradient s f₀)) 0 s :=
      fun s => by
        have := massFunctional.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_linearFlow projectedGradient f₀ s)
        simpa [Function.comp_def, massFunctional_projectedGradient,
          mcaFunctional_linearFlow_projectedGradient, hw] using this
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) fun s => (hd s).deriv
    rw [this t 0, linearFlow_zero]
  rw [meanAbility_eq_half_iff _ (by rwa [hmass]), mcaFunctional_linearFlow_projectedGradient, hw]


/-! ### Conservation of the `L²` norm on the constraint surface -/

section L2

-- The inclusion of `L^p[0, 1]` into `L²[0, 1]` for `p ≥ 2`.
noncomputable def toL2 (hp2 : 2 ≤ p) : E →L[ℝ] Lp ℝ 2 unitMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_exponent hp2).toLp f
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    1 fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_def]
      rw [eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp2))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le hp2)

-- The inclusion into `L²[0, 1]` keeps the function.
theorem coeFn_toL2 (hp2 : 2 ≤ p) (f : E) : toL2 hp2 f =ᵐ[unitMeasure] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp2)

-- The `L²` inner product of two inclusions is `∫₀¹ f g`.
theorem inner_toL2 (hp2 : 2 ≤ p) (f g : E) :
    inner ℝ (toL2 hp2 f) (toL2 hp2 g) = ∫ x, f x * g x ∂unitMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hp2 f, coeFn_toL2 hp2 g] with x h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real, real_inner_comm]
  simp

-- On `{w = 0}`, `∫₀¹ f A_c f = 0`.
theorem integral_mul_projectedGradient (hp2 : 2 ≤ p) {f : E} (hw : mcaFunctional f = 0) :
    ∫ x, f x * projectedGradient f x ∂unitMeasure = 0 := by
  rw [← inner_toL2 hp2, projectedGradient_apply, map_sub, map_smul, inner_sub_right,
    inner_smul_right, inner_toL2, inner_toL2]
  have h1 : ∫ x, f x * gradient f x ∂unitMeasure = 0 := by
    rw [← integral_mul_gradientFun f]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gradient f] with x hx
    rw [hx]
  have h2 : ∫ x, f x * (centered : E) x ∂unitMeasure = mcaFunctional f := by
    rw [mcaFunctional, weightedIntegral_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_centered (p := p)] with x hx
    rw [hx, mul_comm]
  rw [h1, h2, hw]
  simp

-- If `w(f₀) = 0` and `p ≥ 2`, the solution keeps its `L²` norm.
theorem eLpNorm_two_adaptiveSolution (hp2 : 2 ≤ p) {f₀ : E} (hw : mcaFunctional f₀ = 0)
    (t : ℝ) : eLpNorm (adaptiveSolution f₀ t) 2 unitMeasure = eLpNorm f₀ 2 unitMeasure := by
  rw [adaptiveSolution_of_mcaFunctional_eq_zero hw]
  set α := fun s => linearFlow projectedGradient s f₀
  have hd : ∀ s, HasDerivAt (fun s => ‖toL2 hp2 (α s)‖ ^ 2) 0 s := fun s => by
    have h := ((toL2 hp2).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_linearFlow projectedGradient f₀ s)).norm_sq
    have h0 : inner ℝ (toL2 hp2 (α s)) (toL2 hp2 (projectedGradient (α s))) = 0 := by
      rw [inner_toL2, integral_mul_projectedGradient hp2]
      exact (mcaFunctional_linearFlow_projectedGradient s f₀).trans hw
    simpa [Function.comp_def, α, h0] using h
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) fun s => (hd s).deriv
  have hnorm : ∀ g : E, ‖toL2 hp2 g‖ = (eLpNorm g 2 unitMeasure).toReal := fun g => by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_toL2 hp2 g)]
  have hfin : ∀ g : E, eLpNorm g 2 unitMeasure ≠ ⊤ := fun g =>
    ((Lp.memLp g).mono_exponent hp2).eLpNorm_ne_top
  have := hc t 0
  simp only [α, linearFlow_zero, hnorm] at this
  rw [← ENNReal.ofReal_toReal (hfin (linearFlow projectedGradient t f₀)),
    ← ENNReal.ofReal_toReal (hfin f₀)]
  congr 1
  have h1 := ENNReal.toReal_nonneg (a := eLpNorm (linearFlow projectedGradient t f₀) 2 unitMeasure)
  have h2 := ENNReal.toReal_nonneg (a := eLpNorm f₀ 2 unitMeasure)
  nlinarith [sq_nonneg ((eLpNorm (linearFlow projectedGradient t f₀) 2 unitMeasure).toReal -
    (eLpNorm f₀ 2 unitMeasure).toReal), sq_nonneg ((eLpNorm (linearFlow projectedGradient t f₀) 2
    unitMeasure).toReal + (eLpNorm f₀ 2 unitMeasure).toReal)]

end L2

end Domains.Biology.Ecology.TeamGame
