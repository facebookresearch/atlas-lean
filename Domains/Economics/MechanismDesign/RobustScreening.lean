/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-!
# Joint screening with known marginals

A principal screens an agent with quasilinear utility. A screening environment has compact metric
spaces of types and of allocations and a Lipschitz utility; a mechanism assigns to each type a
random allocation and a payment, so that every type prefers its own option to any other type's
(IC) and to nothing (IR). With finitely many components, each with its own environment and prior,
the joint environment has the product of the type spaces and the sum of the utilities, and the
principal knows only the marginal priors. Carroll shows that screening each component separately
is a mechanism of the joint environment whose expected payment is the same for every joint prior
with these marginals: the sum of the component revenues.

## Main definitions

* `ScreeningEnvironment`, `ScreeningEnvironment.expectedUtility`,
  `ScreeningEnvironment.IsMechanism`: screening environments, expected utility under a random
  allocation, and mechanisms, by (IC) and (IR).
* `ScreeningEnvironment.optimalRevenue`, `ScreeningEnvironment.IsOptimalMechanism`: the optimal
  revenue `R*` of a screening problem, as a supremum, and optimal mechanisms.
* `jointEnvironment`, `jointExpectedUtility`, `IsJointMechanism`: the joint environment of finitely
  many components, its expected utility under a family of random allocations, and its mechanisms.
* `marginalSet`, `worstCaseRevenue`: the set `Π` of joint priors with given marginals, and the
  worst-case expected payment over it.
* `separateAllocation`, `separatePayment`, `separateOptimalRevenue`: the separate-screening
  mechanism and the sum `R*` of the component revenues.

## Main results

* `isJointMechanism_separate_and_integral_separatePayment_eq`: the separate-screening mechanism is
  a mechanism of the joint environment, its expected payment under every joint prior with the
  given marginals is the sum of the component expected payments, and it is `R*` when the component
  mechanisms are optimal.

## Implementation notes

The probability distributions are `ProbabilityMeasure`s, and an expected utility is a Bochner
integral. The joint type and allocation spaces are dependent function types over a finite type of
components, with the maximum of the component distances as metric and the product σ-algebra, which
is the Borel σ-algebra of the product. A mechanism of the joint environment assigns to each type a
family of random allocations, one for each component, as in the source: under a random allocation
of the product, the expected utility depends only on its marginals
(`expectedUtility_jointEnvironment`).

The utility is continuous on a compact space, so it is bounded, and so are expected utilities. The
payments of a mechanism are then bounded too, by (IR) above and by (IC) below, so they are
integrable under every finite measure. The optimal revenue is the supremum of the expected payments
of the mechanisms, a set that (IR) bounds above; it is `0` when there is no mechanism, which happens
only when there are types but no allocations.

Public helpers: `ScreeningEnvironment.exists_abs_utility_le`,
`ScreeningEnvironment.abs_expectedUtility_le`, `ScreeningEnvironment.exists_abs_le_of_isMechanism`,
`ScreeningEnvironment.integrable_of_isMechanism`, `ScreeningEnvironment.integral_le_optimalRevenue`,
`ScreeningEnvironment.integral_eq_optimalRevenue`, `integral_comp_eval_of_mem_marginalSet`,
`integral_sum_comp_eval_of_mem_marginalSet`, `pi_mem_marginalSet`,
`worstCaseRevenue_eq_of_forall`, `isJointMechanism_separate` and
`expectedUtility_jointEnvironment`.

## References

* G. Carroll, *Robustness and separation in multidimensional screening*, Econometrica 85(2)
  (2017), 453–488, https://doi.org/10.3982/ECTA14165 (the version read: the published version, on
  the author's page).
-/

@[expose] public section

open MeasureTheory Finset NNReal

namespace Domains.Economics.MechanismDesign.RobustScreening

/-! ### Screening problems -/

/-- **Screening environment.** A screening environment on compact metric spaces `Θ` of types and
`X` of allocations, with their Borel σ-algebras, is a utility function `u` that gives the agent's
utility `u a θ` from the allocation `a` when his type is `θ`, and is Lipschitz in the pair
`(a, θ)` for the maximum of the two distances (equivalently, for their sum).

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.1, screening environments. -/
structure ScreeningEnvironment (Θ X : Type*) [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] where
  /-- The agent's utility from each allocation for each type. -/
  utility : X → Θ → ℝ
  /-- The utility is Lipschitz in the allocation and the type jointly. -/
  exists_lipschitzWith : ∃ K, LipschitzWith K fun p : X × Θ => utility p.1 p.2

namespace ScreeningEnvironment

variable {Θ X : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (E : ScreeningEnvironment Θ X)

/-- **Expected utility in a screening environment.** For a screening environment with utility `u`,
a probability distribution `p` on the allocations and a type `θ`, the expected utility
`Eu(p, θ) = ∫ u(a, θ) dp(a)` of the random allocation `p`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.1, the extension `Eu` of the utility by expectation. -/
noncomputable def expectedUtility (p : ProbabilityMeasure X) (θ : Θ) : ℝ :=
  ∫ a, E.utility a θ ∂(p : Measure X)

/-- **Mechanism of a screening environment.** For a screening environment with utility `u`, a pair
`(x, t)` of an allocation rule `x`, which assigns to each type `θ` a probability distribution
`x(θ)` on the allocations, and a payment rule `t`, which assigns to each type a real payment, is a
mechanism when `t` is measurable and

* (IC) `Eu(x(θ'), θ) - t(θ') ≤ Eu(x(θ), θ) - t(θ)` for all types `θ` and `θ'`;
* (IR) `Eu(x(θ), θ) - t(θ) ≥ 0` for every type `θ`,

where `Eu(p, θ) = ∫ u(a, θ) dp(a)` is the expected utility of a random allocation `p`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.1, mechanisms, conditions (2.1) and (2.2). -/
def IsMechanism (x : Θ → ProbabilityMeasure X) (t : Θ → ℝ) : Prop :=
  Measurable t ∧ (∀ θ θ', E.expectedUtility (x θ') θ - t θ' ≤ E.expectedUtility (x θ) θ - t θ) ∧
    ∀ θ, 0 ≤ E.expectedUtility (x θ) θ - t θ

/-- **Optimal revenue of a screening problem.** For a screening environment and a probability
distribution `π` on the types, the optimal revenue `R*` is the supremum, over the mechanisms
`(x, t)`, of the expected payment `∫ t dπ`; it is `0` when there is no mechanism.

Source: introduced here, for the optimal profit `R^{*g}` of a screening problem of G. Carroll,
"Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488
(the version read: the published version, on the author's page), Sections 2.1 and 2.2, which is
stated there as the maximum expected payment, a maximum whose existence it cites. -/
noncomputable def optimalRevenue (π : ProbabilityMeasure Θ) : ℝ :=
  sSup {r | ∃ x t, E.IsMechanism x t ∧ ∫ θ, t θ ∂(π : Measure Θ) = r}

/-- **Optimal mechanism of a screening problem.** For a screening environment and a probability
distribution `π` on the types, a mechanism `(x, t)` is optimal when `∫ t' dπ ≤ ∫ t dπ` for every
mechanism `(x', t')`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Sections 2.1 and 2.2, mechanisms maximizing expected payment. -/
def IsOptimalMechanism (π : ProbabilityMeasure Θ) (x : Θ → ProbabilityMeasure X) (t : Θ → ℝ) :
    Prop :=
  E.IsMechanism x t ∧
    ∀ x' t', E.IsMechanism x' t' → ∫ θ, t' θ ∂(π : Measure Θ) ≤ ∫ θ, t θ ∂(π : Measure Θ)

-- The utility is bounded.
theorem exists_abs_utility_le : ∃ M, ∀ a θ, |E.utility a θ| ≤ M := by
  obtain ⟨K, hK⟩ := E.exists_lipschitzWith
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  exact ⟨M, fun a θ => by simpa [Real.norm_eq_abs] using hM (a, θ) (Set.mem_univ _)⟩

-- An expected utility is bounded by any bound on the utility.
theorem abs_expectedUtility_le {M : ℝ} (hM : ∀ a θ, |E.utility a θ| ≤ M)
    (p : ProbabilityMeasure X) (θ : Θ) : |E.expectedUtility p θ| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := (p : Measure X))
    (f := fun a => E.utility a θ) (C := M)
    (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hM a θ)
  simpa [expectedUtility, Real.norm_eq_abs] using h

-- The payments of a mechanism are bounded: by (IR) above, and by (IC) below.
theorem exists_abs_le_of_isMechanism {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (h : E.IsMechanism x t) : ∃ C, ∀ θ, |t θ| ≤ C := by
  obtain ⟨M, hM⟩ := E.exists_abs_utility_le
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · exact ⟨0, fun θ => (IsEmpty.false θ).elim⟩
  refine ⟨max M (|t θ₀| + 2 * M), fun θ => abs_le.2 ⟨?_, ?_⟩⟩
  · have hic := h.2.1 θ₀ θ
    have h1 := (abs_le.1 (E.abs_expectedUtility_le hM (x θ) θ₀)).1
    have h2 := (abs_le.1 (E.abs_expectedUtility_le hM (x θ₀) θ₀)).2
    have h3 := neg_abs_le (t θ₀)
    have h4 := le_max_right M (|t θ₀| + 2 * M)
    linarith
  · have hir := h.2.2 θ
    have h1 := (abs_le.1 (E.abs_expectedUtility_le hM (x θ) θ)).2
    have h2 := le_max_left M (|t θ₀| + 2 * M)
    linarith

-- The payments of a mechanism are integrable for every finite measure on the types.
theorem integrable_of_isMechanism {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (h : E.IsMechanism x t) (μ : Measure Θ) [IsFiniteMeasure μ] : Integrable t μ := by
  obtain ⟨C, hC⟩ := E.exists_abs_le_of_isMechanism h
  exact Integrable.of_bound h.1.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hC θ)

-- The expected payment of a mechanism is at most the optimal revenue.
theorem integral_le_optimalRevenue {x : Θ → ProbabilityMeasure X} {t : Θ → ℝ}
    (h : E.IsMechanism x t) (π : ProbabilityMeasure Θ) :
    ∫ θ, t θ ∂(π : Measure Θ) ≤ E.optimalRevenue π := by
  obtain ⟨M, hM⟩ := E.exists_abs_utility_le
  refine le_csSup ⟨M, ?_⟩ ⟨x, t, h, rfl⟩
  rintro r ⟨x', t', h', rfl⟩
  have hb : ∀ θ, t' θ ≤ M := fun θ => by
    have hir := h'.2.2 θ
    have h1 := (abs_le.1 (E.abs_expectedUtility_le hM (x' θ) θ)).2
    linarith
  calc ∫ θ, t' θ ∂(π : Measure Θ) ≤ ∫ _, M ∂(π : Measure Θ) :=
        integral_mono (E.integrable_of_isMechanism h' _) (integrable_const M) fun θ => hb θ
    _ = M := by simp

-- An optimal mechanism earns the optimal revenue.
theorem integral_eq_optimalRevenue {π : ProbabilityMeasure Θ} {x : Θ → ProbabilityMeasure X}
    {t : Θ → ℝ} (h : E.IsOptimalMechanism π x t) :
    ∫ θ, t θ ∂(π : Measure Θ) = E.optimalRevenue π := by
  refine le_antisymm (E.integral_le_optimalRevenue h.1 π) (csSup_le ⟨_, x, t, h.1, rfl⟩ ?_)
  rintro r ⟨x', t', h', rfl⟩
  exact h.2 x' t' h'

end ScreeningEnvironment

/-! ### Joint distributions with given marginals -/

section Marginals

variable {G : Type*} [Fintype G] {Θ : G → Type*} [∀ g, MeasurableSpace (Θ g)]

/-- **Joint distributions with given marginals.** For probability distributions `π^g`, one on
each of a family of measurable spaces `Θ^g`, the set `Π` of the probability distributions on
`∏_g Θ^g`, with the product σ-algebra, whose marginal on each `Θ^g` is `π^g`.

Source: introduced here, for the set `Π` of G. Carroll, "Robustness and separation in
multidimensional screening", *Econometrica* 85(2) (2017), 453–488 (the version read: the
published version, on the author's page), Section 2.2, which is stated there for the finitely
many type spaces of a joint screening problem, compact metric spaces with their Borel
σ-algebras. -/
def marginalSet (π : (g : G) → ProbabilityMeasure (Θ g)) :
    Set (ProbabilityMeasure ((g : G) → Θ g)) :=
  {μ | ∀ g, (μ : Measure ((g : G) → Θ g)).map (fun θ => θ g) = (π g : Measure (Θ g))}

/-- **Worst-case revenue in joint screening.** For probability distributions `π^g`, one on each of
a family of measurable spaces `Θ^g`, and a payment rule `t` on `∏_g Θ^g`, the infimum of the
expected payment `∫ t dπ` over the probability distributions `π` on `∏_g Θ^g` whose marginal on
each `Θ^g` is `π^g`; it is `0` when these expected payments are not bounded below.

Source: introduced here, for the objective (2.3) of the joint screening problem of G. Carroll,
"Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488
(the version read: the published version, on the author's page), Section 2.2, which is stated
there for the mechanisms of a joint screening problem. -/
noncomputable def worstCaseRevenue (π : (g : G) → ProbabilityMeasure (Θ g))
    (t : ((g : G) → Θ g) → ℝ) : ℝ :=
  sInf ((fun μ : ProbabilityMeasure ((g : G) → Θ g) => ∫ θ, t θ ∂(μ : Measure ((g : G) → Θ g))) ''
    marginalSet π)

/-! #### Helpers -/

omit [Fintype G] in
-- Under a joint distribution with the given marginals, a function of one component has the
-- integral of that function under the component's marginal.
theorem integral_comp_eval_of_mem_marginalSet {π : (g : G) → ProbabilityMeasure (Θ g)}
    {μ : ProbabilityMeasure ((g : G) → Θ g)} (hμ : μ ∈ marginalSet π) (g : G) {f : Θ g → ℝ}
    (hf : Measurable f) :
    ∫ θ, f (θ g) ∂(μ : Measure ((g : G) → Θ g)) = ∫ s, f s ∂(π g : Measure (Θ g)) := by
  have hm : AEStronglyMeasurable f ((μ : Measure ((g : G) → Θ g)).map (fun θ => θ g)) := by
    rw [hμ g]
    exact hf.aestronglyMeasurable
  rw [← hμ g, integral_map (measurable_pi_apply g).aemeasurable hm]

-- Under a joint distribution with the given marginals, a sum of bounded measurable functions of
-- single components has the sum of their integrals under the marginals.
theorem integral_sum_comp_eval_of_mem_marginalSet {π : (g : G) → ProbabilityMeasure (Θ g)}
    {μ : ProbabilityMeasure ((g : G) → Θ g)} (hμ : μ ∈ marginalSet π) {f : ∀ g, Θ g → ℝ}
    (hf : ∀ g, Measurable (f g)) (hb : ∀ g, ∃ C, ∀ s, |f g s| ≤ C) :
    ∫ θ, ∑ g, f g (θ g) ∂(μ : Measure ((g : G) → Θ g)) =
      ∑ g, ∫ s, f g s ∂(π g : Measure (Θ g)) := by
  rw [integral_finsetSum _ fun g _ => ?_]
  · exact Finset.sum_congr rfl fun g _ => integral_comp_eval_of_mem_marginalSet hμ g (hf g)
  · obtain ⟨C, hC⟩ := hb g
    exact Integrable.of_bound ((hf g).comp (measurable_pi_apply g)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hC (θ g))

-- The product of the marginals is a joint distribution with these marginals.
theorem pi_mem_marginalSet (π : (g : G) → ProbabilityMeasure (Θ g)) :
    (⟨Measure.pi fun g => (π g : Measure (Θ g)), inferInstance⟩ :
      ProbabilityMeasure ((g : G) → Θ g)) ∈ marginalSet π :=
  fun g => (measurePreserving_eval (fun g => (π g : Measure (Θ g))) g).map_eq

omit [Fintype G] in
-- A payment rule with the same expected payment `c` under every joint distribution with the
-- given marginals has worst-case revenue `c`.
theorem worstCaseRevenue_eq_of_forall [Finite G] {π : (g : G) → ProbabilityMeasure (Θ g)}
    {t : ((g : G) → Θ g) → ℝ} {c : ℝ}
    (h : ∀ μ ∈ marginalSet π, ∫ θ, t θ ∂(μ : Measure ((g : G) → Θ g)) = c) :
    worstCaseRevenue π t = c := by
  have := Fintype.ofFinite G
  have himage : (fun μ : ProbabilityMeasure ((g : G) → Θ g) =>
      ∫ θ, t θ ∂(μ : Measure ((g : G) → Θ g))) '' marginalSet π = {c} := by
    ext r
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact h μ hμ
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      exact ⟨_, pi_mem_marginalSet π, (h _ (pi_mem_marginalSet π)).trans hr.symm⟩
  rw [worstCaseRevenue, himage, csInf_singleton]

end Marginals

/-! ### Joint screening -/

-- A finite sum of Lipschitz real functions is Lipschitz, with the sum of the constants.
private theorem lipschitzWith_sum {α ι : Type*} [PseudoEMetricSpace α] (s : Finset ι)
    {K : ι → ℝ≥0} {f : ι → α → ℝ} (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LipschitzWith.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

variable {G : Type*} [Fintype G] {Θ X : G → Type*} [∀ g, MetricSpace (Θ g)]
  [∀ g, CompactSpace (Θ g)] [∀ g, MeasurableSpace (Θ g)] [∀ g, BorelSpace (Θ g)]
  [∀ g, MetricSpace (X g)] [∀ g, CompactSpace (X g)] [∀ g, MeasurableSpace (X g)]
  [∀ g, BorelSpace (X g)]

/-- **Joint screening environment.** For finitely many screening environments, one for each
component `g`, with type spaces `Θ^g`, allocation spaces `X^g` and utilities `u^g`, the joint
environment has the types `θ = (θ^g)` in `∏_g Θ^g`, the allocations `a = (a^g)` in `∏_g X^g`,
both with the maximum of the component distances, and the utility
`u(a, θ) = ∑_g u^g(a^g, θ^g)`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.2, the joint screening environment. -/
noncomputable def jointEnvironment (E : ∀ g, ScreeningEnvironment (Θ g) (X g)) :
    ScreeningEnvironment ((g : G) → Θ g) ((g : G) → X g) where
  utility a θ := ∑ g, (E g).utility (a g) (θ g)
  exists_lipschitzWith := by
    choose K hK using fun g => (E g).exists_lipschitzWith
    refine ⟨∑ g, K g, lipschitzWith_sum univ fun g _ => ?_⟩
    have h1 : LipschitzWith 1 fun p : ((g : G) → X g) × ((g : G) → Θ g) => (p.1 g, p.2 g) := by
      simpa using ((LipschitzWith.eval g).comp LipschitzWith.prod_fst).prodMk
        ((LipschitzWith.eval g).comp LipschitzWith.prod_snd)
    have h2 := (hK g).comp h1
    rw [mul_one] at h2
    exact h2

/-- **Expected utility in the joint environment.** For finitely many screening environments with
utilities `u^g`, a family `p = (p^g)` of probability distributions, `p^g` on the allocations of
component `g`, and a type `θ = (θ^g)`, the expected utility
`Eu(p, θ) = ∑_g ∫ u^g(a, θ^g) dp^g(a)`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.2, the expected utility of a family of random allocations, one for each component. -/
noncomputable def jointExpectedUtility (E : ∀ g, ScreeningEnvironment (Θ g) (X g))
    (p : (g : G) → ProbabilityMeasure (X g)) (θ : (g : G) → Θ g) : ℝ :=
  ∑ g, (E g).expectedUtility (p g) (θ g)

/-- **Mechanism of the joint environment.** For finitely many screening environments with
utilities `u^g`, a pair `(x, t)` of an allocation rule `x`, which assigns to each type
`θ = (θ^g)` a family `x(θ) = (x^g(θ))` of probability distributions, `x^g(θ)` on the allocations
of component `g`, and a payment rule `t`, which assigns to each type a real payment, is a
mechanism of the joint environment when `t` is measurable and

* (IC) `Eu(x(θ'), θ) - t(θ') ≤ Eu(x(θ), θ) - t(θ)` for all types `θ` and `θ'`;
* (IR) `Eu(x(θ), θ) - t(θ) ≥ 0` for every type `θ`,

where `Eu(p, θ) = ∑_g ∫ u^g(a, θ^g) dp^g(a)`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.2, mechanisms in the joint environment, with conditions (2.1) and (2.2). -/
def IsJointMechanism (E : ∀ g, ScreeningEnvironment (Θ g) (X g))
    (x : ((g : G) → Θ g) → (g : G) → ProbabilityMeasure (X g)) (t : ((g : G) → Θ g) → ℝ) :
    Prop :=
  Measurable t ∧
    (∀ θ θ', jointExpectedUtility E (x θ') θ - t θ' ≤ jointExpectedUtility E (x θ) θ - t θ) ∧
    ∀ θ, 0 ≤ jointExpectedUtility E (x θ) θ - t θ

/-- **Allocation rule of separate screening.** For finitely many allocation rules `x^g`, each of
which assigns to every type of component `g` a probability distribution on the allocations of
component `g`, the allocation rule of the joint environment that assigns to the type
`θ = (θ^g)` the family `(x^g(θ^g))`.

Source: introduced here, for the allocation rule `x*` of the separate-screening mechanism of
G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2)
(2017), 453–488 (the version read: the published version, on the author's page), Section 2.2,
which is stated there for optimal mechanisms of the components. -/
def separateAllocation (x : ∀ g, Θ g → ProbabilityMeasure (X g)) (θ : (g : G) → Θ g) :
    (g : G) → ProbabilityMeasure (X g) :=
  fun g => x g (θ g)

/-- **Payment rule of separate screening.** For finitely many payment rules `t^g`, each of which
assigns to every type of component `g` a real payment, the payment rule of the joint environment
`t*(θ) = ∑_g t^g(θ^g)` for the type `θ = (θ^g)`.

Source: introduced here, for the payment rule `t*` of the separate-screening mechanism of
G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2)
(2017), 453–488 (the version read: the published version, on the author's page), Section 2.2,
which is stated there for optimal mechanisms of the components. -/
def separatePayment (t : ∀ g, Θ g → ℝ) (θ : (g : G) → Θ g) : ℝ :=
  ∑ g, t g (θ g)

/-- **Sum of the optimal component revenues.** For finitely many screening environments, one for
each component `g`, and probability distributions `π^g` on their types, `R* = ∑_g R^{*g}`, where
`R^{*g}` is the supremum, over the mechanisms `(x, t)` of component `g`, of the expected payment
`∫ t dπ^g` (`0` when component `g` has no mechanism).

Source: introduced here, for the sum `R*` of the optimal profits `R^{*g}` of G. Carroll,
"Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488
(the version read: the published version, on the author's page), Section 2.2, which is stated
there with each `R^{*g}` the maximum expected payment. -/
noncomputable def separateOptimalRevenue (E : ∀ g, ScreeningEnvironment (Θ g) (X g))
    (π : (g : G) → ProbabilityMeasure (Θ g)) : ℝ :=
  ∑ g, (E g).optimalRevenue (π g)

/-! #### Helpers -/

-- Screening each component separately with one of its mechanisms is a mechanism of the joint
-- environment.
theorem isJointMechanism_separate (E : ∀ g, ScreeningEnvironment (Θ g) (X g))
    {x : ∀ g, Θ g → ProbabilityMeasure (X g)} {t : ∀ g, Θ g → ℝ}
    (h : ∀ g, (E g).IsMechanism (x g) (t g)) :
    IsJointMechanism E (separateAllocation x) (separatePayment t) := by
  refine ⟨?_, fun θ θ' => ?_, fun θ => ?_⟩
  · have hm : Measurable fun θ : (g : G) → Θ g => ∑ g, t g (θ g) :=
      Finset.measurable_sum _ fun g _ => (h g).1.comp (measurable_pi_apply g)
    exact hm
  · simp only [jointExpectedUtility, separateAllocation, separatePayment, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun g _ => (h g).2.1 (θ g) (θ' g)
  · simp only [jointExpectedUtility, separateAllocation, separatePayment, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun g _ => (h g).2.2 (θ g)

-- The joint environment's expected utility under a random allocation of the product is the
-- joint expected utility of its marginals.
theorem expectedUtility_jointEnvironment (E : ∀ g, ScreeningEnvironment (Θ g) (X g))
    (ρ : ProbabilityMeasure ((g : G) → X g)) (θ : (g : G) → Θ g) :
    (jointEnvironment E).expectedUtility ρ θ =
      jointExpectedUtility E (fun g => ρ.map fun a => a g) θ := by
  have hmarg : ρ ∈ marginalSet fun g => ρ.map fun a => a g := fun g => rfl
  have hcont : ∀ g, Continuous fun a : X g => (E g).utility a (θ g) := fun g => by
    obtain ⟨K, hK⟩ := (E g).exists_lipschitzWith
    exact hK.continuous.comp (continuous_id.prodMk continuous_const)
  refine integral_sum_comp_eval_of_mem_marginalSet hmarg (fun g => (hcont g).measurable)
    fun g => ?_
  obtain ⟨M, hM⟩ := (E g).exists_abs_utility_le
  exact ⟨M, fun a => hM a (θ g)⟩

/-! ### Joint screening with known marginals -/

/-- **Joint screening with known marginals.** Let `G` be a finite set of components and, for each
component `g`, let `(Θ^g, X^g, u^g)` be a screening environment: compact metric spaces `Θ^g` of
types and `X^g` of allocations, with their Borel σ-algebras, and a utility
`u^g : X^g × Θ^g → ℝ` that is Lipschitz, with expected utility `Eu^g(p, θ) = ∫ u^g(a, θ) dp(a)`
for a probability distribution `p` on `X^g`. A mechanism `(x^g, t^g)` of component `g` assigns to
each type `θ` a probability distribution `x^g(θ)` on `X^g` and a payment `t^g(θ)`, with `t^g`
measurable, (IC) `Eu^g(x^g(θ'), θ) - t^g(θ') ≤ Eu^g(x^g(θ), θ) - t^g(θ)` for all types `θ` and
`θ'`, and (IR) `Eu^g(x^g(θ), θ) - t^g(θ) ≥ 0` for every type `θ`. A mechanism `(x, t)` of the
joint environment assigns to each type `θ = (θ^g)` in `∏_g Θ^g` a family `x(θ)` of probability
distributions, one on each `X^g`, and a payment `t(θ)`, with `t` measurable and (IC) and (IR) for
the expected utility `∑_g Eu^g(x(θ)^g, θ^g)`. For each `g` let `π^g` be a probability
distribution on `Θ^g`; let `Π` be the set of probability distributions on `∏_g Θ^g` whose marginal
on each `Θ^g` is `π^g`, let `R^{*g}` be the supremum of the expected payment `∫ t dπ^g` over the
mechanisms `(x, t)` of component `g`, and let `R* = ∑_g R^{*g}`. For a mechanism `(x^g, t^g)` of
each component `g`, the separate-screening mechanism `(x*, t*)` has `x*(θ) = (x^g(θ^g))` and
`t*(θ) = ∑_g t^g(θ^g)`. Then:

1. `(x*, t*)` is a mechanism of the joint environment;
2. `∫ t* dπ = ∑_g ∫ t^g dπ^g` for every `π ∈ Π`, so that the worst-case expected payment
   `inf_{π ∈ Π} ∫ t* dπ` is `∑_g ∫ t^g dπ^g`;
3. if each `(x^g, t^g)` is optimal, with `∫ t dπ^g ≤ ∫ t^g dπ^g` for every mechanism `(x, t)` of
   component `g`, then `∫ t* dπ = R*` for every `π ∈ Π`, and the worst-case expected payment is
   `R*`.

Source's version: the source takes each `(x^g, t^g)` to be an optimal mechanism, whose existence
it cites, and `R^{*g}` to be the maximum expected payment; parts 1 and 2 hold here for any
mechanisms of the components, and `R^{*g}` is the supremum, as on the page. The worst-case
expected payments in parts 2 and 3 follow from the equalities for every `π ∈ Π`, as `Π` contains
the product of the `π^g`.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.2, the separate-screening mechanism and the equality `E_π[t*(θ)] = R*` before
Theorem 2.1. -/
theorem isJointMechanism_separate_and_integral_separatePayment_eq
    (E : ∀ g, ScreeningEnvironment (Θ g) (X g)) (π : (g : G) → ProbabilityMeasure (Θ g))
    {x : ∀ g, Θ g → ProbabilityMeasure (X g)} {t : ∀ g, Θ g → ℝ}
    (h : ∀ g, (E g).IsMechanism (x g) (t g)) :
    IsJointMechanism E (separateAllocation x) (separatePayment t) ∧
      ((∀ μ ∈ marginalSet π, ∫ θ, separatePayment t θ ∂(μ : Measure ((g : G) → Θ g)) =
          ∑ g, ∫ s, t g s ∂(π g : Measure (Θ g))) ∧
        worstCaseRevenue π (separatePayment t) = ∑ g, ∫ s, t g s ∂(π g : Measure (Θ g))) ∧
      ((∀ g, (E g).IsOptimalMechanism (π g) (x g) (t g)) →
        (∀ μ ∈ marginalSet π, ∫ θ, separatePayment t θ ∂(μ : Measure ((g : G) → Θ g)) =
            separateOptimalRevenue E π) ∧
          worstCaseRevenue π (separatePayment t) = separateOptimalRevenue E π) := by
  have h2 : ∀ μ ∈ marginalSet π, ∫ θ, separatePayment t θ ∂(μ : Measure ((g : G) → Θ g)) =
      ∑ g, ∫ s, t g s ∂(π g : Measure (Θ g)) := fun μ hμ =>
    integral_sum_comp_eval_of_mem_marginalSet hμ (fun g => (h g).1)
      fun g => (E g).exists_abs_le_of_isMechanism (h g)
  refine ⟨isJointMechanism_separate E h, ⟨h2, worstCaseRevenue_eq_of_forall h2⟩, fun hopt => ?_⟩
  have hsum : ∑ g, ∫ s, t g s ∂(π g : Measure (Θ g)) = separateOptimalRevenue E π :=
    Finset.sum_congr rfl fun g _ => (E g).integral_eq_optimalRevenue (hopt g)
  have h3 : ∀ μ ∈ marginalSet π, ∫ θ, separatePayment t θ ∂(μ : Measure ((g : G) → Θ g)) =
      separateOptimalRevenue E π := fun μ hμ => (h2 μ hμ).trans hsum
  exact ⟨h3, worstCaseRevenue_eq_of_forall h3⟩

end Domains.Economics.MechanismDesign.RobustScreening
