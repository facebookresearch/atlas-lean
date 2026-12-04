/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Equilibria
public import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Sensitivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.MeasureTheory.Integral.TwoPointMixture

/-!
# Equity-constrained equilibria of the two-type social distancing game

The agents share a bound `V ≤ C` on the population variance of their costs (`Model.costVariance`).
Since one agent cannot change the variance, equilibrium is defined through deviations of a
vanishing mass `ε` of type-`j` agents from the type's mixed strategy `μ j / n j` to a mixed
strategy `ν` (`Model.deviate`): the cost change `𝒦ʲ δμ j = ∫ J j d(ν - μ j / n j)`
(`Model.costChange`) and the variance change `ℒʲ δμ j`, the right derivative of the variance in
`ε` (`Model.varianceChange`). A generalized Nash equilibrium (`Model.IsGNE`) has either `V < C`
and no cost-reducing deviation, or `V = C` and only variance-increasing cost-reducing deviations.

## Main results

* `tendsto_deviation_cost`: for action distributions, the cost change is the limit of the
  deviators' change of mean cost.
* `exists_hasDerivWithinAt_costVariance`: for action distributions, the variance change exists and
  is `∫ f d(ν - μ j / n j)` for one continuous `f`.
* `isNashEquilibrium_iff_costChange_nonneg`: action distributions form a Nash equilibrium iff no
  deviation lowers a cost.
* `isGNE_iff_of_not_isVarianceStationary`: Lemma 2 of the source, for action distributions that
  are not variance stationary.
* `isGNE_iff_twoPoint`: Corollary 4 of the source: for action distributions that are not variance
  stationary and lie on the constraint boundary `V = C`, deviations to mixtures of two actions
  suffice.
* `nashEquilibria_costVarianceConstraint`: the well-posedness, unconstrained and equity-constrained
  results of the source in one statement.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity
  Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146,
  Section 4 and Appendices B–C.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.EquityConstrainedDistancing

namespace Model

variable (M : Model)

/-- **Mixed strategy in the two-type distancing game.** A probability measure on `ℝ` that
vanishes off `[u_m, u_M]`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 4. -/
def IsMixedStrategy (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Icc M.um M.uM)ᶜ = 0

-- The mean cost `J̄ = (∫ J 0 dμ 0 + ∫ J 1 dμ 1) / (n 0 + n 1)` of all agents.
noncomputable def meanCost (μ : Fin 2 → Measure ℝ) : ℝ :=
  ((∫ u, M.cost μ 0 u ∂μ 0) + ∫ u, M.cost μ 1 u ∂μ 1) / (M.n 0 + M.n 1)

/-- **Cost variance in the two-type distancing game.** For action distributions `μ`,
`V(μ) = (∫ (J 0 u - J̄)² dμ 0(u) + ∫ (J 1 u - J̄)² dμ 1(u)) / (n 0 + n 1)`, where `J j = cost M μ j`
and `J̄ = (∫ J 0 dμ 0 + ∫ J 1 dμ 1) / (n 0 + n 1)`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 4. -/
noncomputable def costVariance (μ : Fin 2 → Measure ℝ) : ℝ :=
  ((∫ u, (M.cost μ 0 u - M.meanCost μ) ^ 2 ∂μ 0) +
    ∫ u, (M.cost μ 1 u - M.meanCost μ) ^ 2 ∂μ 1) / (M.n 0 + M.n 1)

/-- **Cost change of a deviating group in the two-type distancing game.** For a type `j` and a
mixed strategy `ν`, `𝒦ʲ δμ j = ∫ J j dν - (∫ J j dμ j) / n j`, the integral of the cost
`J j = cost M μ j` against `δμ j = ν - μ j / n j`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Lemma 1(i). -/
noncomputable def costChange (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ) : ℝ :=
  (∫ u, M.cost μ j u ∂ν) - (∫ u, M.cost μ j u ∂μ j) / M.n j

/-- **Variance change of a deviating group in the two-type distancing game.** For a type `j` and
a mixed strategy `ν`, `ℒʲ δμ j` is the right derivative at `ε = 0` of the cost variance of the
deviation `deviate M μ j ν ε` (`derivWithin` on `[0, ∞)`, which is `0` where no right derivative
exists).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Lemma 1(ii), which
takes the two-sided directional derivative; the right derivative is taken here, since a deviating
group has nonnegative mass. -/
noncomputable def varianceChange (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ) : ℝ :=
  derivWithin (fun ε => M.costVariance (M.deviate μ j ν ε)) (Ici 0) 0

/-- **Generalized Nash equilibrium of the variance-constrained distancing game.** Action
distributions `μ` form a GNE with variance bound `C` if either `V(μ) < C` and every deviation
`ν` of either type has `𝒦ʲ δμ j ≥ 0`, or `V(μ) = C` and every deviation with `𝒦ʲ δμ j < 0` has
`ℒʲ δμ j > 0` (deviations range over mixed strategies).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Definition 1. -/
def IsGNE (C : ℝ) (μ : Fin 2 → Measure ℝ) : Prop :=
  (M.costVariance μ < C ∧ ∀ j ν, M.IsMixedStrategy ν → 0 ≤ M.costChange μ j ν) ∨
    (M.costVariance μ = C ∧ ∀ j ν, M.IsMixedStrategy ν →
      M.costChange μ j ν < 0 → 0 < M.varianceChange μ j ν)

/-- **Variance-stationary pair in the variance-constrained distancing game.** Action
distributions `μ` are variance stationary if for some type `j`, every deviation `ν` has
`ℒʲ δμ j ≥ 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Definition 2. -/
def IsVarianceStationary (μ : Fin 2 → Measure ℝ) : Prop :=
  ∃ j, ∀ ν, M.IsMixedStrategy ν → 0 ≤ M.varianceChange μ j ν

/-! ### Mixtures of deviations -/

section Mixtures

variable {M}

-- A point mass of `[u_m, u_M]` is a mixed strategy.
private theorem isMixedStrategy_dirac {u : ℝ} (hu : u ∈ Icc M.um M.uM) :
    M.IsMixedStrategy (Measure.dirac u) :=
  ⟨inferInstance, by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact indicator_of_notMem (by rw [mem_compl_iff, not_not]; exact hu) _⟩

-- The mixture `θ ν + (1 - θ) ν'` of two mixed strategies.
private noncomputable def mix (θ : ℝ) (ν ν' : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal θ • ν + ENNReal.ofReal (1 - θ) • ν'

private theorem isMixedStrategy_mix {ν ν' : Measure ℝ} (hν : M.IsMixedStrategy ν)
    (hν' : M.IsMixedStrategy ν') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    M.IsMixedStrategy (mix θ ν ν') := by
  have := hν.1
  have := hν'.1
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hθ.1 (sub_nonneg.2 hθ.2)]
    simp
  · simp [mix, hν.2, hν'.2]

private theorem integral_mix {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {g : ℝ → ℝ}
    (hg : Integrable g ν) (hg' : Integrable g ν') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ u, g u ∂mix θ ν ν' = θ * ∫ u, g u ∂ν + (1 - θ) * ∫ u, g u ∂ν' := by
  rw [mix, integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
    (hg'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hθ.1, ENNReal.toReal_ofReal (sub_nonneg.2 hθ.2), smul_eq_mul,
    smul_eq_mul]

end Mixtures

/-! ### Costs as functions of the infection pressure and the mean actions -/

section CostAt

variable {M}

-- The cost of a type-`k` agent playing `u` when the infection pressure is `z.1` and
-- `s k 0 ū 0 + s k 1 ū 1 = z.2`.
private noncomputable def costAt (k : Fin 2) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  M.G k - M.G k * (1 - M.I₀) * Real.exp (-(u * z.1)) - u * z.2

-- The weighted mean action `s k 0 ū 0 + s k 1 ū 1` faced by type `k`.
private noncomputable def meanFaced (μ : Fin 2 → Measure ℝ) (k : Fin 2) : ℝ :=
  M.s k 0 * M.meanAction μ 0 + M.s k 1 * M.meanAction μ 1

private theorem cost_eq_costAt (μ : Fin 2 → Measure ℝ) (k : Fin 2) :
    M.cost μ k = M.costAt k (M.infectionPressure μ, M.meanFaced μ k) := by
  funext u
  rw [M.cost_eq μ k u]
  rfl

private theorem continuous_costAt (k : Fin 2) (z : ℝ × ℝ) : Continuous (M.costAt k z) := by
  unfold costAt
  fun_prop

private theorem continuous_cost (μ : Fin 2 → Measure ℝ) (k : Fin 2) : Continuous (M.cost μ k) := by
  rw [cost_eq_costAt]
  exact continuous_costAt k _

-- `∫ costAt k z dρ` and `∫ (costAt k z)² dρ` as functions of `z`.
private noncomputable def costInt (k : Fin 2) (ρ : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ u, M.costAt k z u ∂ρ

private noncomputable def costSqInt (k : Fin 2) (ρ : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ u, M.costAt k z u ^ 2 ∂ρ

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

private theorem integrable_of_continuous' (h : ρ (Icc M.um M.uM)ᶜ = 0) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f ρ :=
  integrable_of_continuousOn h hf.continuousOn hf.measurable

private theorem costInt_eq (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : Fin 2) (z : ℝ × ℝ) :
    M.costInt k ρ z = M.G k * ρ.real univ - M.G k * (1 - M.I₀) * expMoment ρ 0 (-z.1) -
      z.2 * expMoment ρ 1 0 := by
  have h1 : Integrable (fun u : ℝ => M.G k * (1 - M.I₀) * Real.exp (-(u * z.1))) ρ :=
    integrable_of_continuous' h (by fun_prop)
  have h2 : Integrable (fun u : ℝ => u * z.2) ρ := integrable_of_continuous' h (by fun_prop)
  have h0 : Integrable (fun _ : ℝ => M.G k) ρ := integrable_const _
  simp only [costInt, costAt, expMoment]
  rw [integral_sub _ h2, integral_sub h0 h1, integral_const, integral_const_mul,
    smul_eq_mul, mul_comm (ρ.real univ)]
  · have e1 : ∫ u, Real.exp (-(u * z.1)) ∂ρ = ∫ u, u ^ 0 * Real.exp (-z.1 * u) ∂ρ := by
      congr 1; funext u; simp only [pow_zero, one_mul]; ring_nf
    have e2 : ∫ u, u * z.2 ∂ρ = z.2 * ∫ u, u ^ 1 * Real.exp (0 * u) ∂ρ := by
      rw [← integral_const_mul]; congr 1; funext u
      simp only [pow_one, zero_mul, Real.exp_zero]
      ring
    rw [e1, e2]
  · exact h0.sub h1

private theorem costSqInt_eq (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : Fin 2) (z : ℝ × ℝ) :
    M.costSqInt k ρ z = M.G k ^ 2 * ρ.real univ -
      2 * M.G k * (M.G k * (1 - M.I₀)) * expMoment ρ 0 (-z.1) -
      2 * M.G k * z.2 * expMoment ρ 1 0 + (M.G k * (1 - M.I₀)) ^ 2 * expMoment ρ 0 (-(2 * z.1)) +
      2 * (M.G k * (1 - M.I₀)) * z.2 * expMoment ρ 1 (-z.1) + z.2 ^ 2 * expMoment ρ 2 0 := by
  set G := M.G k
  set B := M.G k * (1 - M.I₀)
  have hpt : ∀ u, M.costAt k z u ^ 2 = G ^ 2 - 2 * G * B * (u ^ 0 * Real.exp (-z.1 * u)) -
      2 * G * z.2 * (u ^ 1 * Real.exp (0 * u)) + B ^ 2 * (u ^ 0 * Real.exp (-(2 * z.1) * u)) +
      2 * B * z.2 * (u ^ 1 * Real.exp (-z.1 * u)) + z.2 ^ 2 * (u ^ 2 * Real.exp (0 * u)) := by
    intro u
    simp only [costAt, pow_zero, pow_one, one_mul, zero_mul, Real.exp_zero, mul_one]
    have : Real.exp (-(2 * z.1) * u) = Real.exp (-(u * z.1)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this, show -z.1 * u = -(u * z.1) by ring]
    ring
  have hi : ∀ (m : ℕ) (t : ℝ), Integrable (fun u : ℝ => u ^ m * Real.exp (t * u)) ρ :=
    fun m t => integrable_of_continuous' h (by fun_prop)
  simp only [costSqInt]
  simp_rw [hpt]
  rw [integral_add _ ((hi 2 0).const_mul _), integral_add _ ((hi 1 _).const_mul _),
    integral_add _ ((hi 0 _).const_mul _), integral_sub _ ((hi 1 0).const_mul _),
    integral_sub (integrable_const _) ((hi 0 _).const_mul _)]
  · simp only [integral_const, integral_const_mul, smul_eq_mul, expMoment]
    ring
  · exact (integrable_const _).sub ((hi 0 _).const_mul _)
  · exact ((integrable_const _).sub ((hi 0 _).const_mul _)).sub ((hi 1 0).const_mul _)
  · exact (((integrable_const _).sub ((hi 0 _).const_mul _)).sub
      ((hi 1 0).const_mul _)).add ((hi 0 _).const_mul _)
  · exact ((((integrable_const _).sub ((hi 0 _).const_mul _)).sub
      ((hi 1 0).const_mul _)).add ((hi 0 _).const_mul _)).add ((hi 1 _).const_mul _)

private theorem differentiable_expMoment (h : ρ (Icc M.um M.uM)ᶜ = 0) (m : ℕ) :
    Differentiable ℝ (expMoment ρ m) := fun t => (hasDerivAt_expMoment h m t).differentiableAt

private theorem differentiable_costInt (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : Fin 2) :
    Differentiable ℝ (M.costInt k ρ) := by
  have hd0 := differentiable_expMoment h 0
  have : M.costInt k ρ = fun z => M.G k * ρ.real univ -
      M.G k * (1 - M.I₀) * expMoment ρ 0 (-z.1) - z.2 * expMoment ρ 1 0 :=
    funext (costInt_eq h k)
  rw [this]
  fun_prop

private theorem differentiable_costSqInt (h : ρ (Icc M.um M.uM)ᶜ = 0) (k : Fin 2) :
    Differentiable ℝ (M.costSqInt k ρ) := by
  have hd0 := differentiable_expMoment h 0
  have hd1 := differentiable_expMoment h 1
  have : M.costSqInt k ρ = fun z => M.G k ^ 2 * ρ.real univ -
      2 * M.G k * (M.G k * (1 - M.I₀)) * expMoment ρ 0 (-z.1) -
      2 * M.G k * z.2 * expMoment ρ 1 0 + (M.G k * (1 - M.I₀)) ^ 2 * expMoment ρ 0 (-(2 * z.1)) +
      2 * (M.G k * (1 - M.I₀)) * z.2 * expMoment ρ 1 (-z.1) + z.2 ^ 2 * expMoment ρ 2 0 :=
    funext (costSqInt_eq h k)
  rw [this]
  fun_prop

end CostAt

/-! ### The variance change -/

section VarianceChange

variable {M} {μ : Fin 2 → Measure ℝ}

private theorem costVariance_eq (hμ : M.IsActionDistribution μ) :
    M.costVariance μ = ((∫ u, M.cost μ 0 u ^ 2 ∂μ 0) + ∫ u, M.cost μ 1 u ^ 2 ∂μ 1) /
      (M.n 0 + M.n 1) - M.meanCost μ ^ 2 := by
  have hfin := hμ.isFiniteMeasure
  have hN : 0 < M.n 0 + M.n 1 := add_pos (M.n_pos 0) (M.n_pos 1)
  have hk : ∀ k, ∫ u, (M.cost μ k u - M.meanCost μ) ^ 2 ∂μ k =
      (∫ u, M.cost μ k u ^ 2 ∂μ k) - 2 * M.meanCost μ * (∫ u, M.cost μ k u ∂μ k) +
        M.meanCost μ ^ 2 * M.n k := by
    intro k
    have hc := M.continuous_cost μ k
    have h1 : Integrable (fun u => M.cost μ k u ^ 2) (μ k) :=
      integrable_of_continuous' (hμ k).2 (hc.pow 2)
    have h2 : Integrable (fun u => 2 * M.meanCost μ * M.cost μ k u) (μ k) :=
      integrable_of_continuous' (hμ k).2 (continuous_const.mul hc)
    have hpt : (fun u => (M.cost μ k u - M.meanCost μ) ^ 2) = fun u =>
        M.cost μ k u ^ 2 - 2 * M.meanCost μ * M.cost μ k u + M.meanCost μ ^ 2 := by
      funext u; ring
    rw [hpt, integral_add _ (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const, smul_eq_mul, hμ.real_univ k]
    · ring
    · exact h1.sub h2
  rw [costVariance, hk 0, hk 1]
  simp only [meanCost]
  field_simp
  ring

private theorem meanAction_deviate_self (hμ : M.IsActionDistribution μ) {j : Fin 2} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j)) :
    M.meanAction (M.deviate μ j ν ε) j =
      M.meanAction μ j + ε * (((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) / M.n j) := by
  have := hμ.isFiniteMeasure j
  rw [meanAction, meanAction, integral_deviate_self (f := fun u => u)
    (integrable_of_continuous' (hμ j).2 continuous_id) (integrable_of_continuous' hν continuous_id)
    hε]
  field_simp [(M.n_pos j).ne']
  ring

private theorem hasDerivWithinAt_meanAction_deviate (hμ : M.IsActionDistribution μ) (j : Fin 2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc M.um M.uM)ᶜ = 0) (l : Fin 2) :
    HasDerivWithinAt (fun ε => M.meanAction (M.deviate μ j ν ε) l)
      (if l = j then ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) / M.n j else 0) (Ici 0) 0 := by
  by_cases hl : l = j
  · subst hl
    simp only [↓reduceIte]
    have hlin : HasDerivWithinAt (fun ε : ℝ => M.meanAction μ l +
        ε * (((∫ u, u ∂ν) - (∫ u, u ∂μ l) / M.n l) / M.n l))
        (((∫ u, u ∂ν) - (∫ u, u ∂μ l) / M.n l) / M.n l) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (((∫ u, u ∂ν) - (∫ u, u ∂μ l) / M.n l) / M.n l)).const_add
        (M.meanAction μ l) |>.hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Icc_mem_nhdsGE (M.n_pos l)] with ε hε
    exact M.meanAction_deviate_self hμ hν hε
  · simp only [hl, ↓reduceIte]
    have : (fun ε => M.meanAction (M.deviate μ j ν ε) l) = fun _ => M.meanAction μ l := by
      funext ε; simp [meanAction, deviate_of_ne hl]
    rw [this]
    exact hasDerivWithinAt_const _ _ _

private theorem hasDerivWithinAt_meanFaced_deviate (hμ : M.IsActionDistribution μ) (j : Fin 2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc M.um M.uM)ᶜ = 0) (k : Fin 2) :
    HasDerivWithinAt (fun ε => M.meanFaced (M.deviate μ j ν ε) k)
      (M.s k j * (((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) / M.n j)) (Ici 0) 0 := by
  set D := ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) / M.n j
  have hv : (M.s k 0 * (if (0 : Fin 2) = j then D else 0) +
      M.s k 1 * (if (1 : Fin 2) = j then D else 0)) = M.s k j * D := by
    fin_cases j <;> simp
  have h := ((M.hasDerivWithinAt_meanAction_deviate hμ j hν 0).const_mul (M.s k 0)).add
    ((M.hasDerivWithinAt_meanAction_deviate hμ j hν 1).const_mul (M.s k 1))
  rw [hv] at h
  exact h


private theorem costInt_deviate (hμ : M.IsActionDistribution μ) {j : Fin 2} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j))
    (k : Fin 2) (z : ℝ × ℝ) :
    M.costInt k (M.deviate μ j ν ε k) z = M.costInt k (μ k) z +
      ε * (if k = j then M.costInt k ν z - M.costInt k (μ k) z / M.n j else 0) := by
  by_cases hk : k = j
  · subst hk
    have := hμ.isFiniteMeasure k
    simp only [costInt, ↓reduceIte]
    rw [integral_deviate_self (integrable_of_continuous' (hμ k).2 (M.continuous_costAt k z))
      (integrable_of_continuous' hν (M.continuous_costAt k z)) hε]
    ring
  · simp [deviate_of_ne hk, hk]

private theorem costSqInt_deviate (hμ : M.IsActionDistribution μ) {j : Fin 2} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j))
    (k : Fin 2) (z : ℝ × ℝ) :
    M.costSqInt k (M.deviate μ j ν ε k) z = M.costSqInt k (μ k) z +
      ε * (if k = j then M.costSqInt k ν z - M.costSqInt k (μ k) z / M.n j else 0) := by
  by_cases hk : k = j
  · subst hk
    have := hμ.isFiniteMeasure k
    simp only [costSqInt, ↓reduceIte]
    rw [integral_deviate_self (f := fun u => M.costAt k z u ^ 2)
      (integrable_of_continuous' (hμ k).2 ((M.continuous_costAt k z).pow 2))
      (integrable_of_continuous' hν ((M.continuous_costAt k z).pow 2)) hε]
    ring
  · simp [deviate_of_ne hk, hk]

private theorem integral_cost_eq_costInt (μ' : Fin 2 → Measure ℝ) (k : Fin 2) (ρ : Measure ℝ) :
    ∫ u, M.cost μ' k u ∂ρ = M.costInt k ρ (M.infectionPressure μ', M.meanFaced μ' k) := by
  rw [cost_eq_costAt]
  rfl

private theorem integral_cost_sq_eq_costSqInt (μ' : Fin 2 → Measure ℝ) (k : Fin 2) (ρ : Measure ℝ) :
    ∫ u, M.cost μ' k u ^ 2 ∂ρ = M.costSqInt k ρ (M.infectionPressure μ', M.meanFaced μ' k) := by
  rw [cost_eq_costAt]
  rfl

/-- **The variance change is an integral.** For action distributions `μ` of the two-type
distancing model and a type `j`, there is a continuous function `f` such that for every mixed
strategy `ν`, the cost variance of the deviation `deviate M μ j ν ε` has right derivative
`∫ f dν - (∫ f dμ j) / n j` at `ε = 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Lemma 1(ii) and its
proof in Appendix B. Not stated in the cited source: the one-sided derivative. -/
theorem exists_hasDerivWithinAt_costVariance (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ν, M.IsMixedStrategy ν →
      HasDerivWithinAt (fun ε => M.costVariance (M.deviate μ j ν ε))
        ((∫ u, f u ∂ν) - (∫ u, f u ∂μ j) / M.n j) (Ici 0) 0 := by
  have hfin := hμ.isFiniteMeasure
  obtain ⟨φ, hφc, hφ⟩ := M.hasDerivWithinAt_infectionPressure_deviate hμ j
  set w : Fin 2 → ℝ × ℝ := fun k => (M.infectionPressure μ, M.meanFaced μ k) with hw
  set L1 : Fin 2 → ℝ × ℝ →L[ℝ] ℝ := fun k => fderiv ℝ (M.costInt k (μ k)) (w k) with hL1
  set L2 : Fin 2 → ℝ × ℝ →L[ℝ] ℝ := fun k => fderiv ℝ (M.costSqInt k (μ k)) (w k) with hL2
  set N := M.n 0 + M.n 1 with hN
  have hNpos : 0 < N := add_pos (M.n_pos 0) (M.n_pos 1)
  set m := M.meanCost μ with hm
  set a1 := L1 0 (1, 0) + L1 1 (1, 0) with ha1
  set b1 := (L1 0 (0, 1) * M.s 0 j + L1 1 (0, 1) * M.s 1 j) / M.n j with hb1
  set a2 := L2 0 (1, 0) + L2 1 (1, 0) with ha2
  set b2 := (L2 0 (0, 1) * M.s 0 j + L2 1 (0, 1) * M.s 1 j) / M.n j with hb2
  set c := M.cost μ j with hc
  have hcc : Continuous c := M.continuous_cost μ j
  set f : ℝ → ℝ := fun u =>
    (c u ^ 2 + a2 * φ u + b2 * u) / N - 2 * m * (c u + a1 * φ u + b1 * u) / N with hf
  have hfc : Continuous f := by
    simp only [hf]
    fun_prop
  refine ⟨f, hfc, fun ν hν => ?_⟩
  obtain ⟨hνp, hνs⟩ := hν
  set Dφ := (∫ u, φ u ∂ν) - (∫ u, φ u ∂μ j) / M.n j with hDφ
  set Dι := (∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j with hDι
  -- the path of the arguments of the costs along the deviation
  set path : Fin 2 → ℝ → ℝ × ℝ := fun k ε =>
    (M.infectionPressure (M.deviate μ j ν ε), M.meanFaced (M.deviate μ j ν ε) k) with hpath
  have hpath0 : ∀ k, path k 0 = w k := fun k => by simp [hpath, hw]
  have hpathd : ∀ k, HasDerivWithinAt (path k) (Dφ, M.s k j * (Dι / M.n j)) (Ici 0) 0 :=
    fun k => (hφ ν hνs).prodMk (M.hasDerivWithinAt_meanFaced_deviate hμ j hνs k)
  -- the first and second moments of the costs along the deviation
  set δ1 : Fin 2 → ℝ × ℝ → ℝ := fun k z =>
    if k = j then M.costInt k ν z - M.costInt k (μ k) z / M.n j else 0 with hδ1
  set δ2 : Fin 2 → ℝ × ℝ → ℝ := fun k z =>
    if k = j then M.costSqInt k ν z - M.costSqInt k (μ k) z / M.n j else 0 with hδ2
  have hδ1d : ∀ k, Differentiable ℝ (δ1 k) := by
    intro k
    by_cases hk : k = j
    · simp only [hδ1, hk, ↓reduceIte]
      have h1 := differentiable_costInt hνs j
      have h2 := differentiable_costInt (hμ j).2 j
      fun_prop
    · simp only [hδ1, hk, ↓reduceIte]
      exact differentiable_const _
  have hδ2d : ∀ k, Differentiable ℝ (δ2 k) := by
    intro k
    by_cases hk : k = j
    · simp only [hδ2, hk, ↓reduceIte]
      have h1 := differentiable_costSqInt hνs j
      have h2 := differentiable_costSqInt (hμ j).2 j
      fun_prop
    · simp only [hδ2, hk, ↓reduceIte]
      exact differentiable_const _
  set P : Fin 2 → ℝ → ℝ := fun k ε =>
    M.costInt k (μ k) (path k ε) + ε * δ1 k (path k ε) with hP
  set Q : Fin 2 → ℝ → ℝ := fun k ε =>
    M.costSqInt k (μ k) (path k ε) + ε * δ2 k (path k ε) with hQ
  have hcompd : ∀ (g : ℝ × ℝ → ℝ) (k : Fin 2), Differentiable ℝ g →
      HasDerivWithinAt (fun ε => g (path k ε))
        (fderiv ℝ g (w k) (Dφ, M.s k j * (Dι / M.n j))) (Ici 0) 0 := by
    intro g k hg
    have hl : HasFDerivAt g (fderiv ℝ g (w k)) (path k 0) := by
      rw [hpath0]; exact (hg (w k)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivWithinAt (l := g) (f := path k) (0 : ℝ) hl (hpathd k)
  have hPd : ∀ k, HasDerivWithinAt (P k)
      (L1 k (Dφ, M.s k j * (Dι / M.n j)) + δ1 k (w k)) (Ici 0) 0 := by
    intro k
    have h1 := hcompd _ k (differentiable_costInt (hμ k).2 k)
    have h2 := (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul (hcompd _ k (hδ1d k))
    have h := h1.add h2
    simp only [id, one_mul, zero_mul, add_zero, hpath0] at h
    exact h
  have hQd : ∀ k, HasDerivWithinAt (Q k)
      (L2 k (Dφ, M.s k j * (Dι / M.n j)) + δ2 k (w k)) (Ici 0) 0 := by
    intro k
    have h1 := hcompd _ k (differentiable_costSqInt (hμ k).2 k)
    have h2 := (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul (hcompd _ k (hδ2d k))
    have h := h1.add h2
    simp only [id, one_mul, zero_mul, add_zero, hpath0] at h
    exact h
  -- the variance along the deviation
  have hVeq : ∀ ε ∈ Icc 0 (M.n j), M.costVariance (M.deviate μ j ν ε) =
      (Q 0 ε + Q 1 ε) / N - ((P 0 ε + P 1 ε) / N) ^ 2 := by
    intro ε hε
    have hdev := M.isActionDistribution_deviate hμ hνs hε
    rw [costVariance_eq hdev, meanCost, M.integral_cost_eq_costInt, M.integral_cost_eq_costInt,
      M.integral_cost_sq_eq_costSqInt, M.integral_cost_sq_eq_costSqInt,
      costInt_deviate hμ hνs hε, costInt_deviate hμ hνs hε, costSqInt_deviate hμ hνs hε,
      costSqInt_deviate hμ hνs hε]
  have hV := (((hQd 0).add (hQd 1)).div_const N).sub ((((hPd 0).add (hPd 1)).div_const N).pow 2)
  have hev : (fun ε => M.costVariance (M.deviate μ j ν ε)) =ᶠ[𝓝[Ici 0] 0]
      fun ε => (Q 0 ε + Q 1 ε) / N - ((P 0 ε + P 1 ε) / N) ^ 2 := by
    filter_upwards [Icc_mem_nhdsGE (M.n_pos j)] with ε hε using hVeq ε hε
  refine (hV.congr_of_eventuallyEq hev (hVeq 0 ⟨le_rfl, (M.n_pos j).le⟩)).congr_deriv ?_
  -- the value of the derivative
  have clm_apply_prod : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ),
      L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    intro L a b
    have : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hP0 : P 0 0 + P 1 0 = N * m := by
    simp only [hP, hpath0, zero_mul, add_zero, hw]
    rw [← M.integral_cost_eq_costInt, ← M.integral_cost_eq_costInt, hm, meanCost, hN,
      mul_div_cancel₀ _ (add_pos (M.n_pos 0) (M.n_pos 1)).ne']
  have hδ1s : δ1 0 (w 0) + δ1 1 (w 1) = (∫ u, c u ∂ν) - (∫ u, c u ∂μ j) / M.n j := by
    simp only [hc, M.integral_cost_eq_costInt, hδ1, hw]
    fin_cases j <;> simp
  have hδ2s : δ2 0 (w 0) + δ2 1 (w 1) = (∫ u, c u ^ 2 ∂ν) - (∫ u, c u ^ 2 ∂μ j) / M.n j := by
    simp only [hc, M.integral_cost_sq_eq_costSqInt, hδ2, hw]
    fin_cases j <;> simp
  have hintf : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Icc M.um M.uM)ᶜ = 0 →
      ∫ u, f u ∂ρ = ((∫ u, c u ^ 2 ∂ρ) + a2 * (∫ u, φ u ∂ρ) + b2 * ∫ u, u ∂ρ) / N -
        2 * m * ((∫ u, c u ∂ρ) + a1 * (∫ u, φ u ∂ρ) + b1 * ∫ u, u ∂ρ) / N := by
    intro ρ _ h
    have e : ∀ r : ℝ, ∫ a, r * a ∂ρ = r * ∫ a, a ∂ρ := fun r => integral_const_mul r (fun a => a)
    simp only [hf]
    rw [integral_sub _ _, integral_div, integral_div, integral_add _ _, integral_add _ _,
      integral_const_mul (2 * m), integral_add _ _, integral_add _ _]
    · simp only [integral_const_mul, e]
    all_goals exact integrable_of_continuous' h (by fun_prop)
  rw [Pi.add_apply, hP0, mul_div_cancel_left₀ _ hNpos.ne', hintf ν hνs, hintf (μ j) (hμ j).2,
    clm_apply_prod (L1 0), clm_apply_prod (L1 1), clm_apply_prod (L2 0), clm_apply_prod (L2 1)]
  simp only [ha1, hb1, ha2, hb2, hDφ, hDι, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
    pow_one]
  linear_combination (1 / N) * hδ2s - (2 * m / N) * hδ1s

end VarianceChange

/-! ### Cost and variance changes as integrals over point masses -/

section Representation

variable {M} {μ : Fin 2 → Measure ℝ}

private theorem varianceChange_eq (hμ : M.IsActionDistribution μ) (j : Fin 2) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ν, M.IsMixedStrategy ν →
      M.varianceChange μ j ν = (∫ u, f u ∂ν) - (∫ u, f u ∂μ j) / M.n j := by
  obtain ⟨f, hfc, hf⟩ := exists_hasDerivWithinAt_costVariance hμ j
  exact ⟨f, hfc, fun ν hν => (hf ν hν).derivWithin (uniqueDiffWithinAt_Ici 0)⟩

private theorem costChange_eq_integral (j : Fin 2) {ν : Measure ℝ} (hν : M.IsMixedStrategy ν) :
    M.costChange μ j ν = ∫ u, M.costChange μ j (Measure.dirac u) ∂ν := by
  have := hν.1
  simp only [costChange, integral_dirac]
  rw [integral_sub (integrable_of_continuous' hν.2 (M.continuous_cost μ j)) (integrable_const _),
    integral_const]
  simp

private theorem varianceChange_eq_integral (hμ : M.IsActionDistribution μ) (j : Fin 2)
    {ν : Measure ℝ} (hν : M.IsMixedStrategy ν) :
    M.varianceChange μ j ν = ∫ u, M.varianceChange μ j (Measure.dirac u) ∂ν := by
  have := hν.1
  obtain ⟨f, hfc, hf⟩ := varianceChange_eq hμ j
  have hae : (fun u => M.varianceChange μ j (Measure.dirac u)) =ᵐ[ν]
      fun u => f u - (∫ u, f u ∂μ j) / M.n j := by
    filter_upwards [ae_mem_Icc hν.2] with u hu
    rw [hf _ (isMixedStrategy_dirac hu), integral_dirac]
  rw [integral_congr_ae hae, integral_sub (integrable_of_continuous' hν.2 hfc)
    (integrable_const _), integral_const, hf ν hν]
  simp

private theorem costChange_mix (j : Fin 2) {ν ν' : Measure ℝ} (hν : M.IsMixedStrategy ν)
    (hν' : M.IsMixedStrategy ν') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    M.costChange μ j (mix θ ν ν') = θ * M.costChange μ j ν + (1 - θ) * M.costChange μ j ν' := by
  have := hν.1
  have := hν'.1
  simp only [costChange]
  rw [integral_mix (integrable_of_continuous' hν.2 (M.continuous_cost μ j))
    (integrable_of_continuous' hν'.2 (M.continuous_cost μ j)) hθ]
  ring

private theorem varianceChange_mix (hμ : M.IsActionDistribution μ) (j : Fin 2) {ν ν' : Measure ℝ}
    (hν : M.IsMixedStrategy ν) (hν' : M.IsMixedStrategy ν') {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    M.varianceChange μ j (mix θ ν ν') =
      θ * M.varianceChange μ j ν + (1 - θ) * M.varianceChange μ j ν' := by
  have := hν.1
  have := hν'.1
  obtain ⟨f, hfc, hf⟩ := varianceChange_eq hμ j
  rw [hf _ (isMixedStrategy_mix hν hν' hθ), hf ν hν, hf ν' hν',
    integral_mix (integrable_of_continuous' hν.2 hfc) (integrable_of_continuous' hν'.2 hfc) hθ]
  ring

end Representation

/-! ### Main results -/

section Main

variable {M} {μ : Fin 2 → Measure ℝ}

/-- **The cost change is the limit of the deviators' change of mean cost.** For action
distributions `μ` of the two-type distancing model, a type `j` and a mixed strategy `ν`, the mean
cost `∫ J j(u; deviate M μ j ν ε) dν(u)` of the deviating group minus the mean cost
`(∫ J j(u; μ) dμ j(u)) / n j` of type `j` before the deviation tends to `𝒦ʲ δμ j` as `ε → 0⁺`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Lemma 1(i). -/
theorem tendsto_deviation_cost (hμ : M.IsActionDistribution μ) (j : Fin 2) {ν : Measure ℝ}
    (hν : M.IsMixedStrategy ν) :
    Tendsto (fun ε => (∫ u, M.cost (M.deviate μ j ν ε) j u ∂ν) - (∫ u, M.cost μ j u ∂μ j) / M.n j)
      (𝓝[>] 0) (𝓝 (M.costChange μ j ν)) := by
  have := hν.1
  have hfin := hμ.isFiniteMeasure
  obtain ⟨φ, -, hφ⟩ := M.hasDerivWithinAt_infectionPressure_deviate hμ j
  have hpath : ContinuousWithinAt (fun ε => (M.infectionPressure (M.deviate μ j ν ε),
      M.meanFaced (M.deviate μ j ν ε) j)) (Ici 0) 0 :=
    ((hφ ν hν.2).prodMk (M.hasDerivWithinAt_meanFaced_deviate hμ j hν.2 j)).continuousWithinAt
  have hc : ContinuousWithinAt (fun ε => ∫ u, M.cost (M.deviate μ j ν ε) j u ∂ν) (Ici 0) 0 := by
    simp only [M.integral_cost_eq_costInt]
    exact (differentiable_costInt hν.2 j).continuous.continuousAt.comp_continuousWithinAt hpath
  have h := (hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).sub_const
    ((∫ u, M.cost μ j u ∂μ j) / M.n j)
  simpa [costChange] using h

/-- **No cost-reducing deviation means Nash equilibrium.** For action distributions `μ` of the
two-type distancing model, `μ` is a Nash equilibrium iff `𝒦ʲ δμ j ≥ 0` for both types `j` and
every mixed strategy `ν`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 4 (the
remark after Definition 1 that its case (i) is a Nash equilibrium with `V < C`). -/
theorem isNashEquilibrium_iff_costChange_nonneg (hμ : M.IsActionDistribution μ) :
    M.IsNashEquilibrium μ ↔ ∀ j ν, M.IsMixedStrategy ν → 0 ≤ M.costChange μ j ν := by
  have hfin := hμ.isFiniteMeasure
  constructor
  · intro hNE j ν hν
    have := hν.1
    have hn := M.n_pos j
    have hle : ∀ v ∈ Icc M.um M.uM, (∫ u, M.cost μ j u ∂μ j) / M.n j ≤ M.cost μ j v := by
      intro v hv
      rw [div_le_iff₀ hn]
      have h1 : ∫ u, M.cost μ j u ∂μ j ≤ ∫ _u, M.cost μ j v ∂μ j :=
        integral_mono_ae (integrable_of_continuous' (hμ j).2 (M.continuous_cost μ j))
          (integrable_const _) (by filter_upwards [hNE j] with u hu using hu v hv)
      rwa [integral_const, smul_eq_mul, hμ.real_univ j, mul_comm] at h1
    rw [costChange, sub_nonneg]
    have h2 : ∫ _u, (∫ u, M.cost μ j u ∂μ j) / M.n j ∂ν ≤ ∫ u, M.cost μ j u ∂ν :=
      integral_mono_ae (integrable_const _)
        (integrable_of_continuous' hν.2 (M.continuous_cost μ j))
        (by filter_upwards [ae_mem_Icc hν.2] with u hu using hle u hu)
    simpa using h2
  · intro h j
    set K := (∫ u, M.cost μ j u ∂μ j) / M.n j with hK
    have hge : ∀ v ∈ Icc M.um M.uM, K ≤ M.cost μ j v := by
      intro v hv
      have := h j _ (isMixedStrategy_dirac hv)
      rw [costChange, integral_dirac] at this
      linarith
    have hint : Integrable (fun u => M.cost μ j u - K) (μ j) :=
      integrable_of_continuous' (hμ j).2 ((M.continuous_cost μ j).sub continuous_const)
    have hnn : 0 ≤ᵐ[μ j] fun u => M.cost μ j u - K := by
      filter_upwards [ae_mem_Icc (hμ j).2] with u hu
      simpa using hge u hu
    have hzero : ∫ u, (M.cost μ j u - K) ∂μ j = 0 := by
      rw [integral_sub (integrable_of_continuous' (hμ j).2 (M.continuous_cost μ j))
        (integrable_const _), integral_const, smul_eq_mul, hμ.real_univ j, hK]
      field_simp [(M.n_pos j).ne']
      ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
    filter_upwards [hae] with u hu v hv
    have : M.cost μ j u = K := by simpa [sub_eq_zero] using hu
    rw [this]
    exact hge v hv

/-- **Generalized Nash equilibria off variance stationarity.** For action distributions `μ` of the
two-type distancing model that are not variance stationary, `μ` is a generalized Nash equilibrium
with variance bound `C` iff either `V(μ) < C` and `𝒦ʲ δμ j ≥ 0` for every deviation, or
`V(μ) = C` and every deviation with `𝒦ʲ δμ j < 0` has `ℒʲ δμ j ≥ 0` (deviations range over both
types and all mixed strategies).

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Lemma 2. -/
theorem isGNE_iff_of_not_isVarianceStationary (hμ : M.IsActionDistribution μ) {C : ℝ}
    (hns : ¬ M.IsVarianceStationary μ) :
    M.IsGNE C μ ↔
      (M.costVariance μ < C ∧ ∀ j ν, M.IsMixedStrategy ν → 0 ≤ M.costChange μ j ν) ∨
        (M.costVariance μ = C ∧ ∀ j ν, M.IsMixedStrategy ν →
          M.costChange μ j ν < 0 → 0 ≤ M.varianceChange μ j ν) := by
  constructor
  · rintro (h | ⟨hV, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hV, fun j ν hν hK => (h j ν hν hK).le⟩
  · rintro (h | ⟨hV, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hV, fun j ν hν hK => ?_⟩
      rcases (h j ν hν hK).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        simp only [IsVarianceStationary, not_exists, not_forall, not_le] at hns
        obtain ⟨ν', hν', hL'⟩ := hns j
        set a := M.costChange μ j ν
        set b := M.costChange μ j ν'
        set t := -a / (2 * (-a + |b| + 1)) with ht
        have hden : 0 < -a + |b| + 1 := by linarith [abs_nonneg b]
        have ht0 : 0 < t := div_pos (by linarith) (by linarith)
        have ht1 : t ≤ 1 / 2 := by
          rw [ht, div_le_iff₀ (by linarith)]
          linarith [abs_nonneg b]
        have hθ : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hmixK : M.costChange μ j (mix (1 - t) ν ν') < 0 := by
          rw [costChange_mix j hν hν' hθ, sub_sub_cancel]
          have hb : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht0.le
          have key : t * (|b| - a) ≤ -a / 2 := by
            rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
            nlinarith [abs_nonneg b]
          nlinarith
        have hmixL := h j _ (isMixedStrategy_mix hν hν' hθ) hmixK
        rw [varianceChange_mix hμ j hν hν' hθ, ← heq, sub_sub_cancel] at hmixL
        nlinarith

/-- **Two-point deviations suffice on the constraint boundary.** For action distributions `μ` of
the two-type distancing model that are not variance stationary and have `V(μ) = C`, `μ` is a
generalized Nash equilibrium with variance bound `C` iff for both types `j`, all
`u', u'' ∈ [u_m, u_M]` and `ρ ∈ [0, 1]`, `ρ gᴷ(u') + (1 - ρ) gᴷ(u'') < 0` implies
`ρ gᴸ(u') + (1 - ρ) gᴸ(u'') ≥ 0`, where `gᴷ(u) = 𝒦ʲ(δ_u - μ j / n j)` and
`gᴸ(u) = ℒʲ(δ_u - μ j / n j)` are the cost and variance changes of the point mass at `u`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Corollary 4 and
Proposition 3, under the assumption `V = C` made before Proposition 3. -/
theorem isGNE_iff_twoPoint (hμ : M.IsActionDistribution μ) {C : ℝ}
    (hns : ¬ M.IsVarianceStationary μ) (hV : M.costVariance μ = C) :
    M.IsGNE C μ ↔ ∀ j, ∀ u' ∈ Icc M.um M.uM, ∀ u'' ∈ Icc M.um M.uM, ∀ ρ ∈ Icc (0 : ℝ) 1,
      ρ * M.costChange μ j (Measure.dirac u') + (1 - ρ) * M.costChange μ j (Measure.dirac u'') <
        0 →
      0 ≤ ρ * M.varianceChange μ j (Measure.dirac u') +
        (1 - ρ) * M.varianceChange μ j (Measure.dirac u'') := by
  rw [isGNE_iff_of_not_isVarianceStationary hμ hns]
  constructor
  · rintro (⟨hlt, -⟩ | ⟨-, h⟩)
    · exact absurd hV hlt.ne
    · intro j u' hu' u'' hu'' ρ hρ hK
      have hmix := isMixedStrategy_mix (isMixedStrategy_dirac hu') (isMixedStrategy_dirac hu'') hρ
      have := h j _ hmix (by rwa [costChange_mix j (isMixedStrategy_dirac hu')
        (isMixedStrategy_dirac hu'') hρ])
      rwa [varianceChange_mix hμ j (isMixedStrategy_dirac hu') (isMixedStrategy_dirac hu'')
        hρ] at this
  · intro h
    refine Or.inr ⟨hV, fun j ν hν hK => ?_⟩
    have := hν.1
    obtain ⟨f, hfc, hf⟩ := varianceChange_eq hμ j
    have hgK : Integrable (fun u => M.costChange μ j (Measure.dirac u)) ν := by
      simp only [costChange, integral_dirac]
      exact integrable_of_continuous' hν.2 ((M.continuous_cost μ j).sub continuous_const)
    have hgL : Integrable (fun u => M.varianceChange μ j (Measure.dirac u)) ν := by
      have hae : (fun u => M.varianceChange μ j (Measure.dirac u)) =ᵐ[ν]
          fun u => f u - (∫ u, f u ∂μ j) / M.n j := by
        filter_upwards [ae_mem_Icc hν.2] with u hu
        rw [hf _ (isMixedStrategy_dirac hu), integral_dirac]
      exact (integrable_of_continuous' hν.2 (hfc.sub continuous_const)).congr hae.symm
    rw [varianceChange_eq_integral hμ j hν]
    rw [costChange_eq_integral j hν] at hK
    exact integral_nonneg_of_twoPoint (h j) (ae_mem_Icc hν.2) hgK hgL hK


/-- **Nash equilibria of two-type social distancing games with a cost-variance constraint.** In the
two-type distancing model `M` (`r > 0`, `0 < I₀ < 1`, `0 ≤ u_m ≤ u_M`, `T ≥ 0`, masses `n j > 0`,
`0 < G 0 < G 1`, `s j l ≥ 0`):
1. for action distributions `μ`, the system has a solution, any two solutions agree on
   `[u_m, u_M] × [0, T]`, and every solution is jointly continuous in `(u, t)` there;
2. for any pair of measures `μ`, each cost `J j = cost M μ j` is concave in `u`, and the smaller of
   `J j(u_m)` and `J j(u_M)` is its minimum over `[u_m, u_M]`; if `F(μ) > 0`, every `u` strictly
   between `u_m` and `u_M` costs more;
3. a two-point profile `ũ ∈ [0, 1]²` (a fraction `ũ j` of type `j` at `u_M`, the rest at `u_m`) is
   a Nash equilibrium iff for each `j`, `Δ_j = 0` if `0 < ũ j < 1`, `Δ_j ≥ 0` if `ũ j = 0` and
   `Δ_j ≤ 0` if `ũ j = 1`, where `Δ_j = costDiff M ũ j`;
4. if `T > 0`, every action distribution that is a Nash equilibrium is a two-point profile; if
   moreover `u_m < u_M` and both types value interaction equally (`s 0 0 = s 1 0`,
   `s 0 1 = s 1 1`), every two-point profile `ũ ∈ [0, 1]²` that is a Nash equilibrium has one of
   the forms `(0, 0)`, `(ũ 0, 0)`, `(1, 0)`, `(1, ũ 1)`, `(1, 1)`;
5. if `u_m = 0`, the profile `(0, 0)` is a Nash equilibrium;
6. for action distributions `μ` and a type `j`: for every mixed strategy `ν`, the deviators'
   change of mean cost tends to the cost change `𝒦ʲ δμ j` as `ε → 0⁺`; and for one continuous `f`
   and every mixed strategy `ν`, the cost variance along the deviation has right derivative
   `∫ f d(ν - μ j / n j)` at `ε = 0`;
7. action distributions that are not variance stationary form a generalized Nash equilibrium iff
   either they form a Nash equilibrium with `V < C`, or `V = C` and every deviation with
   `𝒦ʲ δμ j < 0` has `ℒʲ δμ j ≥ 0`;
8. if moreover `V = C`, they form a generalized Nash equilibrium iff for both `j`, all
   `u', u'' ∈ [u_m, u_M]` and `ρ ∈ [0, 1]`, `ρ gᴷ(u') + (1 - ρ) gᴷ(u'') < 0` implies
   `ρ gᴸ(u') + (1 - ρ) gᴸ(u'') ≥ 0`, with `gᴷ(u)` and `gᴸ(u)` the cost and variance changes of the
   point mass at `u`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146: Proposition 1
(clause 1), Section 2 (clause 2, from the concavity of the cost), Proposition 2 (clause 3),
Section 2 and Corollary 1 (clause 4: equilibria are sought among distributions carried by
`{u_m, u_M}`, and their forms), Corollary 2 (clause 5), Lemma 1 (clause 6), Lemma 2 (clause 7) and
Corollary 4 with Proposition 3 (clause 8). Not stated in the cited source: the hypotheses
`F(μ) > 0` in clause 2 and `T > 0`, `u_m < u_M` in clause 4, and the one-sided limit and right
derivatives (deviations of nonnegative mass) in clauses 6–8. -/
theorem nashEquilibria_costVarianceConstraint (M : Model) :
    (∀ μ, M.IsActionDistribution μ →
      (∃ S I, M.IsSolution μ S I) ∧
      (∀ S I S' I', M.IsSolution μ S I → M.IsSolution μ S' I' →
        ∀ j, ∀ u ∈ Icc M.um M.uM, ∀ t ∈ Icc 0 M.T, S j u t = S' j u t ∧ I j u t = I' j u t) ∧
      (∀ S I, M.IsSolution μ S I → ∀ j,
        ContinuousOn (fun p : ℝ × ℝ => S j p.1 p.2) (Icc M.um M.uM ×ˢ Icc 0 M.T) ∧
        ContinuousOn (fun p : ℝ × ℝ => I j p.1 p.2) (Icc M.um M.uM ×ˢ Icc 0 M.T))) ∧
    (∀ μ j, ConcaveOn ℝ univ (M.cost μ j) ∧
      (∀ u ∈ Icc M.um M.uM, min (M.cost μ j M.um) (M.cost μ j M.uM) ≤ M.cost μ j u) ∧
      (0 < M.infectionPressure μ → ∀ u ∈ Ioo M.um M.uM,
        min (M.cost μ j M.um) (M.cost μ j M.uM) < M.cost μ j u)) ∧
    (∀ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) →
      (M.IsNashEquilibrium (M.twoPoint ũ) ↔ ∀ j,
        (0 < ũ j ∧ ũ j < 1 → M.costDiff ũ j = 0) ∧ (ũ j = 0 → 0 ≤ M.costDiff ũ j) ∧
          (ũ j = 1 → M.costDiff ũ j ≤ 0))) ∧
    (0 < M.T →
      (∀ μ, M.IsActionDistribution μ → M.IsNashEquilibrium μ →
        ∃ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) ∧ μ = M.twoPoint ũ) ∧
      (M.um < M.uM → M.s 0 0 = M.s 1 0 ∧ M.s 0 1 = M.s 1 1 →
        ∀ ũ : Fin 2 → ℝ, (∀ j, ũ j ∈ Icc (0 : ℝ) 1) →
          M.IsNashEquilibrium (M.twoPoint ũ) →
          (ũ 0 = 0 ∧ ũ 1 = 0) ∨ (0 < ũ 0 ∧ ũ 0 < 1 ∧ ũ 1 = 0) ∨ (ũ 0 = 1 ∧ ũ 1 = 0) ∨
            (ũ 0 = 1 ∧ 0 < ũ 1 ∧ ũ 1 < 1) ∨ (ũ 0 = 1 ∧ ũ 1 = 1))) ∧
    (M.um = 0 → M.IsNashEquilibrium (M.twoPoint 0)) ∧
    (∀ μ, M.IsActionDistribution μ → ∀ j,
      (∀ ν, M.IsMixedStrategy ν →
        Tendsto (fun ε => (∫ u, M.cost (M.deviate μ j ν ε) j u ∂ν) -
          (∫ u, M.cost μ j u ∂μ j) / M.n j) (𝓝[>] 0) (𝓝 (M.costChange μ j ν))) ∧
      ∃ f : ℝ → ℝ, Continuous f ∧ ∀ ν, M.IsMixedStrategy ν →
        HasDerivWithinAt (fun ε => M.costVariance (M.deviate μ j ν ε))
          ((∫ u, f u ∂ν) - (∫ u, f u ∂μ j) / M.n j) (Ici 0) 0) ∧
    (∀ μ, M.IsActionDistribution μ → ∀ C, ¬ M.IsVarianceStationary μ →
      (M.IsGNE C μ ↔ (M.IsNashEquilibrium μ ∧ M.costVariance μ < C) ∨
        (M.costVariance μ = C ∧ ∀ j ν, M.IsMixedStrategy ν →
          M.costChange μ j ν < 0 → 0 ≤ M.varianceChange μ j ν))) ∧
    (∀ μ, M.IsActionDistribution μ → ∀ C, ¬ M.IsVarianceStationary μ → M.costVariance μ = C →
      (M.IsGNE C μ ↔ ∀ j, ∀ u' ∈ Icc M.um M.uM, ∀ u'' ∈ Icc M.um M.uM, ∀ ρ ∈ Icc (0 : ℝ) 1,
        ρ * M.costChange μ j (Measure.dirac u') +
            (1 - ρ) * M.costChange μ j (Measure.dirac u'') < 0 →
          0 ≤ ρ * M.varianceChange μ j (Measure.dirac u') +
            (1 - ρ) * M.varianceChange μ j (Measure.dirac u''))) := by
  refine ⟨fun μ hμ => M.existsUnique_solution hμ, fun μ j =>
    ⟨M.concaveOn_cost μ j, M.bestResponse_endpoints μ j⟩,
    fun ũ hũ => isNashEquilibrium_twoPoint_iff hũ, fun hT =>
    ⟨fun μ hμ hne => M.eq_twoPoint_of_isNashEquilibrium hT hμ hne,
      fun hlt hs ũ hũ hne => twoPoint_forms hT hlt hs hũ hne⟩,
    fun hum => isNashEquilibrium_twoPoint_zero hum, fun μ hμ j =>
    ⟨fun ν hν => tendsto_deviation_cost hμ j hν, exists_hasDerivWithinAt_costVariance hμ j⟩,
    fun μ hμ C hns => ?_, fun μ hμ C hns hV => isGNE_iff_twoPoint hμ hns hV⟩
  rw [isGNE_iff_of_not_isVarianceStationary hμ hns, isNashEquilibrium_iff_costChange_nonneg hμ]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr h

end Main

end Model

end Domains.Biology.Epidemiology.EquityConstrainedDistancing
