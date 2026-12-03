/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.Probability.Causality.MissingData.Definitions
import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi

/-!
# The Poisson Markov network

For a finite linearly ordered set `V` of nodes, node parameters `θ : V → ℝ` and a matrix `Θ` of
pair parameters, the Poisson Markov network (the pairwise Poisson graphical model of Yang,
Ravikumar, Allen and Liu, the auto-Poisson model) gives a configuration of counts `x : V → ℕ`
the weight

$$w(x) = \exp\Big(\sum_{s} \theta_s x_s + \sum_{s < t} \Theta_{st} x_s x_t
  - \sum_s \log x_s!\Big).$$

* `weight θ Θ`: the weight `w`; `joint θ Θ h`: the normalized law, when `w` is summable.
* `summable_weight_iff`: `w` is summable over `ℕ^V` iff `Θ s t ≤ 0` for all `s < t`; for
  symmetric `Θ`, iff `Θ s t ≤ 0` for all `s ≠ t` (`summable_weight_iff_of_isSymm`).
  `tendsto_weight_update_update`: if `Θ a b > 0` for some `a < b`, the weight of the
  configuration that is `n` at `a` and at `b` and `0` elsewhere tends to infinity.
* `cond_map_eval_joint`: for symmetric `Θ`, the law of `X_s` given the other variables is
  Poisson with mean `condMean θ Θ s x = exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`.
* `CondIndepGivenRest`, `PairwiseMarkovMeasure`: conditional independence of two variables
  given all the others, Mathlib's `CondIndepFun` given the σ-algebra of the other coordinates,
  and the pairwise Markov property of a finite measure on `V → α`, for a countable `V` and a
  standard Borel `α`. `condIndepGivenRest_toMeasure_iff` characterizes the first, for the law of
  a probability mass function on `V → α` with `V` finite and `α` countable, by cross-ratio
  identities of the mass function; its proof computes the conditional probabilities given the
  other coordinates with
  `MathlibExt.Probability.Causality.MissingData.condExp_indicator_comap_ae_eq`.
  `PairwiseMarkov` (`MarkovRandomField`) states the pairwise Markov property for weights on
  finite configuration spaces; the two are not compared here.
* `condIndepGivenRest_joint_iff`, `pairwiseMarkovMeasure_joint_iff`: for symmetric `Θ`, `X_s`
  and `X_t` are conditionally independent given the rest iff `Θ s t = 0`, so the joint law is
  pairwise Markov with respect to `G` iff `markovGraph Θ ≤ G`.
* `eq_joint_of_cond`, `exists_cond_eq_poissonMeasure_iff`: a law on `ℕ^V` whose node
  conditionals are these Poisson laws is `joint θ Θ h`, so one exists iff `Θ s t ≤ 0` for all
  `s ≠ t`.

## References

* E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
  models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open MathlibExt.Probability.Causality (propensity)
open MathlibExt.Probability.Causality.MissingData (condExp_indicator_comap_ae_eq)
open scoped NNReal ENNReal Nat

namespace Cslib.MachineLearning.GraphicalModels

/-! ### Conditional independence given all other variables -/

-- ENNReal algebra for the product form of a conditional law.
private lemma inv_mul_eq_iff {Z u v w : ℝ≥0∞} (hZ : Z ≠ 0) (hZt : Z ≠ ⊤) :
    Z⁻¹ * u = Z⁻¹ * v * (Z⁻¹ * w) ↔ u * Z = v * w := by
  have hi : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZt
  have hit : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ
  rw [mul_assoc, ENNReal.mul_right_inj hi hit, ← mul_assoc, mul_comm v, mul_assoc,
    ← ENNReal.div_eq_inv_mul, ENNReal.eq_div_iff hZ hZt, mul_comm]

private lemma marginal_iff_cross {β : Type*} (f : β → β → ℝ≥0∞) (hZ : ∑' a, ∑' b, f a b ≠ 0)
    (hZt : ∑' a, ∑' b, f a b ≠ ⊤) :
    (∀ a b, f a b * ∑' a, ∑' b, f a b = (∑' b', f a b') * ∑' a', f a' b) ↔
      ∀ a a' b b', f a b * f a' b' = f a b' * f a' b := by
  set Z := ∑' a, ∑' b, f a b
  constructor
  · intro h a a' b b'
    have h1 := h a b; have h2 := h a' b'; have h3 := h a b'; have h4 := h a' b
    have hZZ : Z * Z ≠ 0 := mul_ne_zero hZ hZ
    have hZZt : Z * Z ≠ ⊤ := ENNReal.mul_ne_top hZt hZt
    rw [← ENNReal.mul_left_inj hZZ hZZt]
    calc f a b * f a' b' * (Z * Z) = (f a b * Z) * (f a' b' * Z) := by ring
      _ = ((∑' b'', f a b'') * ∑' a'', f a'' b) * ((∑' b'', f a' b'') * ∑' a'', f a'' b') := by
          rw [h1, h2]
      _ = ((∑' b'', f a b'') * ∑' a'', f a'' b') * ((∑' b'', f a' b'') * ∑' a'', f a'' b) := by
          ring
      _ = (f a b' * Z) * (f a' b * Z) := by rw [h3, h4]
      _ = f a b' * f a' b * (Z * Z) := by ring
  · intro h a b
    calc f a b * Z = ∑' a', ∑' b', f a b * f a' b' := by
          simp only [Z, ENNReal.tsum_mul_left]
      _ = ∑' a', ∑' b', f a b' * f a' b := by simp_rw [h a]
      _ = (∑' b', f a b') * ∑' a', f a' b := by
          rw [tsum_comm, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun b' => ?_
          rw [ENNReal.tsum_mul_left]

section CondIndep

variable {V α : Type*} [MeasurableSpace α]

/-- **Conditional independence of two variables given all the others.** Let `V` be a countable set
of nodes, `α` a standard Borel space, `μ` a finite measure on the configurations `x : V → α`, and
`s`, `t` nodes. The variables `X_s` and `X_t` are conditionally independent given all other
variables under `μ` when the maps `y ↦ y s` and `y ↦ y t` are conditionally independent
(`ProbabilityTheory.CondIndepFun`) given the σ-algebra generated by the restriction
`y ↦ (y v)_{v ≠ s, v ≠ t}` of a configuration to the other nodes.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.1.1. -/
def CondIndepGivenRest [Countable V] [StandardBorelSpace α] (μ : Measure (V → α))
    [IsFiniteMeasure μ] (s t : V) : Prop :=
  CondIndepFun
    (MeasurableSpace.comap (({v | v ≠ s ∧ v ≠ t} : Set V).domRestrict (π := fun _ => α))
      inferInstance)
    (Set.measurable_restrict _).comap_le (fun y : V → α => y s) (fun y => y t) μ

/-- **Pairwise Markov property of a law on configurations.** Let `V` be a countable set of nodes,
`α` a standard Borel space and `μ` a finite measure on the configurations `V → α`. Then `μ` is
pairwise Markov with respect to a simple graph `G` on `V` when, for any two distinct nodes `s`
and `t` that are not adjacent in `G`, the variables `X_s` and `X_t` are conditionally independent
given all the other variables (`CondIndepGivenRest`, through `ProbabilityTheory.CondIndepFun`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.1.1. -/
def PairwiseMarkovMeasure [Countable V] [StandardBorelSpace α] (G : SimpleGraph V)
    (μ : Measure (V → α)) [IsFiniteMeasure μ] : Prop :=
  ∀ ⦃s t : V⦄, s ≠ t → ¬ G.Adj s t → CondIndepGivenRest μ s t

-- At a value `x` of positive mass, the product rule for the propensities of `A`, `B` and `A ∩ B`
-- given `X` is the cross-multiplied product rule for their masses within `{X = x}`.
private lemma propensity_inter_eq_mul_iff {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Set Ω} {X : Ω → 𝒳} {x : 𝒳}
    (hx : μ (X ⁻¹' {x}) ≠ 0) :
    propensity μ (A ∩ B) X x = propensity μ A X x * propensity μ B X x ↔
      μ (X ⁻¹' {x} ∩ (A ∩ B)) * μ (X ⁻¹' {x}) = μ (X ⁻¹' {x} ∩ A) * μ (X ⁻¹' {x} ∩ B) := by
  have hx' : μ.real (X ⁻¹' {x}) ≠ 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).not.2 hx
  rw [propensity, propensity, propensity, div_mul_div_comm,
    div_eq_div_iff hx' (mul_ne_zero hx' hx'), ← mul_assoc, mul_left_inj' hx']
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  rw [ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    Set.inter_comm (A ∩ B) (X ⁻¹' {x}), Set.inter_comm A (X ⁻¹' {x}),
    Set.inter_comm B (X ⁻¹' {x})]

-- Conditional independence given a countably valued variable `X` is independence under every
-- conditional law `μ[|X ⁻¹' {x}]`. The conditional probabilities given `σ(X)` are
-- `MathlibExt.Probability.Causality.MissingData.condExp_indicator_comap_ae_eq`.
private lemma condIndepFun_comap_iff_forall_indepFun_cond {Ω 𝒳 β γ : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [m𝒳 : MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → 𝒳} (hX : Measurable X) {f : Ω → β} {g : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) :
    CondIndepFun (m𝒳.comap X) hX.comap_le f g μ ↔ ∀ x, IndepFun f g (μ[|X ⁻¹' {x}]) := by
  have hae : ∀ F G : 𝒳 → ℝ, ((fun ω => F (X ω)) =ᵐ[μ] fun ω => G (X ω)) ↔
      ∀ x, μ (X ⁻¹' {x}) ≠ 0 → F x = G x := by
    intro F G
    change (∀ᵐ ω ∂μ, F (X ω) = G (X ω)) ↔ _
    rw [← ae_map_iff (p := fun y => F y = G y) hX.aemeasurable MeasurableSet.of_discrete,
      ae_iff_of_countable]
    refine forall_congr' fun x => ?_
    rw [Measure.map_apply hX (measurableSet_singleton x)]
  have hind : ∀ x, IndepFun f g (μ[|X ⁻¹' {x}]) ↔ ∀ s t, MeasurableSet s → MeasurableSet t →
      μ (X ⁻¹' {x}) ≠ 0 → μ (X ⁻¹' {x} ∩ (f ⁻¹' s ∩ g ⁻¹' t)) * μ (X ⁻¹' {x}) =
        μ (X ⁻¹' {x} ∩ f ⁻¹' s) * μ (X ⁻¹' {x} ∩ g ⁻¹' t) := by
    intro x
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    refine forall₄_congr fun s t hs ht => ?_
    by_cases h0 : μ (X ⁻¹' {x}) = 0
    · simp [cond_eq_zero_of_meas_eq_zero h0, h0]
    · simp only [cond_apply (hX (measurableSet_singleton x)), ne_eq, h0, not_false_eq_true,
        forall_const]
      exact inv_mul_eq_iff h0 (measure_ne_top _ _)
  have key : ∀ s t, MeasurableSet s → MeasurableSet t →
      (((μ⟦f ⁻¹' s ∩ g ⁻¹' t | m𝒳.comap X⟧) =ᵐ[μ]
          fun ω => (μ⟦f ⁻¹' s | m𝒳.comap X⟧) ω * (μ⟦g ⁻¹' t | m𝒳.comap X⟧) ω) ↔
        ∀ x, μ (X ⁻¹' {x}) ≠ 0 → μ (X ⁻¹' {x} ∩ (f ⁻¹' s ∩ g ⁻¹' t)) * μ (X ⁻¹' {x}) =
          μ (X ⁻¹' {x} ∩ f ⁻¹' s) * μ (X ⁻¹' {x} ∩ g ⁻¹' t)) := by
    intro s t hs ht
    have h1 := condExp_indicator_comap_ae_eq (μ := μ) hX ((hf hs).inter (hg ht))
    have h2 := (condExp_indicator_comap_ae_eq (μ := μ) hX (hf hs)).mul
      (condExp_indicator_comap_ae_eq (μ := μ) hX (hg ht))
    have hiff : ((μ⟦f ⁻¹' s ∩ g ⁻¹' t | m𝒳.comap X⟧) =ᵐ[μ]
          fun ω => (μ⟦f ⁻¹' s | m𝒳.comap X⟧) ω * (μ⟦g ⁻¹' t | m𝒳.comap X⟧) ω) ↔
        (fun ω => propensity μ (f ⁻¹' s ∩ g ⁻¹' t) X (X ω)) =ᵐ[μ]
          fun ω => propensity μ (f ⁻¹' s) X (X ω) * propensity μ (g ⁻¹' t) X (X ω) :=
      ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
    rw [hiff, hae (fun x => propensity μ (f ⁻¹' s ∩ g ⁻¹' t) X x)
      (fun x => propensity μ (f ⁻¹' s) X x * propensity μ (g ⁻¹' t) X x)]
    exact forall_congr' fun x => imp_congr_right fun hx => propensity_inter_eq_mul_iff hx
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg]
  simp only [hind]
  exact ⟨fun H x s t hs ht hx => (key s t hs ht).1 (H s t hs ht) x hx,
    fun H s t hs ht => (key s t hs ht).2 fun x hx => H x s t hs ht hx⟩

variable [MeasurableSingletonClass α] [Countable α] [Finite V] [DecidableEq V]

private lemma toMeasure_restPair (P : PMF (V → α)) {s t : V} (hst : s ≠ t) (x : V → α)
    (S : Set (α × α)) :
    P.toMeasure ({y | ∀ v, v ≠ s → v ≠ t → y v = x v} ∩ {y | (y s, y t) ∈ S}) =
      ∑' p : α × α, S.indicator (fun p => P (update (update x s p.1) t p.2)) p := by
  set g : α × α → (V → α) := fun p => update (update x s p.1) t p.2
  have hgs : ∀ p, g p s = p.1 := fun p => by simp [g, update_of_ne hst]
  have hgt : ∀ p, g p t = p.2 := fun p => by simp [g]
  have hgE : ∀ p v, v ≠ s → v ≠ t → g p v = x v := fun p v hvs hvt => by
    simp [g, update_of_ne hvs, update_of_ne hvt]
  have hinj : Injective g := fun p q h =>
    Prod.ext (by rw [← hgs p, h, hgs]) (by rw [← hgt p, h, hgt])
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← hinj.tsum_eq]
  · refine tsum_congr fun p => ?_
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem]
      exact ⟨hgE p, by simpa [hgs, hgt] using hp⟩
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem]
      exact fun h => hp (by simpa [hgs, hgt] using h.2)
  · intro y hy
    have hy' : y ∈ {y | ∀ v, v ≠ s → v ≠ t → y v = x v} ∩ {y | (y s, y t) ∈ S} := by
      by_contra hc; exact hy (Set.indicator_of_notMem hc _)
    refine ⟨(y s, y t), funext fun v => ?_⟩
    by_cases hvt : v = t
    · subst hvt; simp [g]
    · by_cases hvs : v = s
      · subst hvs; simp [g, update_of_ne hvt]
      · rw [hgE _ v hvs hvt]; exact (hy'.1 v hvs hvt).symm

-- Under the law of `P` conditioned on the other variables agreeing with `x`, the variables `X_s`
-- and `X_t` are independent iff `P` satisfies the cross-ratio identities at `x`.
private lemma indepFun_cond_restEvent_iff (P : PMF (V → α)) {s t : V} (hst : s ≠ t) (x : V → α) :
    IndepFun (fun y : V → α => y s) (fun y => y t)
        (P.toMeasure[|{y | ∀ v, v ≠ s → v ≠ t → y v = x v}]) ↔
      ∀ a a' b b' : α, P (update (update x s a) t b) * P (update (update x s a') t b') =
        P (update (update x s a) t b') * P (update (update x s a') t b) := by
  set E : Set (V → α) := {y | ∀ v, v ≠ s → v ≠ t → y v = x v}
  set f : α → α → ℝ≥0∞ := fun a b => P (update (update x s a) t b)
  set μ := P.toMeasure
  have hE : μ E = ∑' a, ∑' b, f a b := by
    have := toMeasure_restPair P hst x Set.univ
    simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, Set.indicator_univ] at this
    rw [this, tsum_prod']
  have hab : ∀ a b, μ (E ∩ (fun y : V → α => (y s, y t)) ⁻¹' {(a, b)}) = f a b := by
    intro a b
    rw [show (fun y : V → α => (y s, y t)) ⁻¹' {(a, b)} = {y | (y s, y t) ∈ ({(a, b)} : Set _)}
      from rfl, toMeasure_restPair P hst x]
    rw [tsum_eq_single (a, b)]
    · simp [f]
    · intro p hp; simp [hp]
  have ha : ∀ a, μ (E ∩ (fun y : V → α => y s) ⁻¹' {a}) = ∑' b, f a b := by
    intro a
    rw [show (fun y : V → α => y s) ⁻¹' {a} = {y | (y s, y t) ∈ {p : α × α | p.1 = a}} by
      ext y; simp, toMeasure_restPair P hst x, tsum_prod', tsum_eq_single a]
    · refine tsum_congr fun b => ?_; simp [f]
    · intro a' ha'; simp [ha']
  have hb : ∀ b, μ (E ∩ (fun y : V → α => y t) ⁻¹' {b}) = ∑' a, f a b := by
    intro b
    rw [show (fun y : V → α => y t) ⁻¹' {b} = {y | (y s, y t) ∈ {p : α × α | p.2 = b}} by
      ext y; simp, toMeasure_restPair P hst x, tsum_prod']
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single b]
    · simp [f]
    · intro b' hb'; simp [hb']
  have hms : Measurable fun y : V → α => y s := measurable_pi_apply s
  have hmt : Measurable fun y : V → α => y t := measurable_pi_apply t
  rw [indepFun_iff_map_prod_eq_prod_map_map hms.aemeasurable hmt.aemeasurable,
    Measure.ext_iff_singleton]
  simp only [Prod.forall]
  have key : ∀ a b, (Measure.map (fun y => (y s, y t)) (μ[|E])) {(a, b)} =
        (Measure.map (fun y => y s) (μ[|E])).prod (Measure.map (fun y => y t) (μ[|E])) {(a, b)} ↔
      (μ E)⁻¹ * f a b = (μ E)⁻¹ * (∑' b', f a b') * ((μ E)⁻¹ * ∑' a', f a' b) := by
    intro a b
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply (hms.prodMk hmt) (MeasurableSet.of_discrete),
      Measure.map_apply hms (measurableSet_singleton a),
      Measure.map_apply hmt (measurableSet_singleton b),
      cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete,
      cond_apply MeasurableSet.of_discrete, Set.singleton_prod_singleton, hab, ha, hb]
  simp only [key]
  by_cases hZ : μ E = 0
  · have hf0 : ∀ a b, f a b = 0 := fun a b => by
      have : f a b ≤ μ E := by
        rw [hE]
        exact (le_tsum (fun b' => f a b') b).trans (le_tsum (fun a' => ∑' b', f a' b') a)
      rw [hZ] at this; exact nonpos_iff_eq_zero.1 this
    have hf0' : ∀ a b, P (update (update x s a) t b) = 0 := hf0
    constructor <;> intro _ <;> intros <;> simp [hf0, hf0']
  · have hZt : μ E ≠ ⊤ := measure_ne_top _ _
    simp only [inv_mul_eq_iff hZ hZt]
    rw [hE] at hZ hZt ⊢
    exact marginal_iff_cross f hZ hZt

/-- **Cross-ratio criterion for conditional independence given the rest.** Let `α` be a
countable type with measurable singletons, `V` a finite type, `P` a probability mass function on
the configurations `V → α`, and `s ≠ t` two nodes. Write `x[s ↦ a, t ↦ b]` for the configuration
`x` with its values at `s` and `t` replaced by `a` and `b`. Then `X_s` and `X_t` are
conditionally independent given all other variables under the law of `P` (`CondIndepGivenRest`,
through `ProbabilityTheory.CondIndepFun`) iff

$$P(x[s \mapsto a, t \mapsto b])\, P(x[s \mapsto a', t \mapsto b'])
  = P(x[s \mapsto a, t \mapsto b'])\, P(x[s \mapsto a', t \mapsto b])$$

for every configuration `x` and all values `a, a', b, b'`.

Source: the conditional form of independence in M. Žitnik and B. Zupan, "Gene network inference
by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239,
Section 3.1.1; the criterion is the standard factorization of a two-way table. -/
theorem condIndepGivenRest_toMeasure_iff (P : PMF (V → α)) {s t : V} (hst : s ≠ t) :
    CondIndepGivenRest P.toMeasure s t ↔
      ∀ (x : V → α) (a a' b b' : α),
        P (update (update x s a) t b) * P (update (update x s a') t b') =
          P (update (update x s a) t b') * P (update (update x s a') t b) := by
  set R := ({v | v ≠ s ∧ v ≠ t} : Set V).domRestrict (π := fun _ => α) with hR'
  have hR : Measurable R := Set.measurable_restrict _
  have hfib : ∀ x, R ⁻¹' {R x} = {y | ∀ v, v ≠ s → v ≠ t → y v = x v} := fun x => by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h v hvs hvt
      exact congrFun h ⟨v, hvs, hvt⟩
    · intro h
      funext v
      exact h v.1 v.2.1 v.2.2
  rw [CondIndepGivenRest, condIndepFun_comap_iff_forall_indepFun_cond hR (measurable_pi_apply s)
    (measurable_pi_apply t)]
  constructor
  · intro h x
    have hx := h (R x)
    rw [hfib] at hx
    exact (indepFun_cond_restEvent_iff P hst x).1 hx
  · intro h r
    by_cases hr : (R ⁻¹' {r}).Nonempty
    · obtain ⟨y, hy⟩ := hr
      rw [show r = R y from (Set.mem_singleton_iff.1 hy).symm, hfib]
      exact (indepFun_cond_restEvent_iff P hst y).2 (h y)
    · rw [Set.not_nonempty_iff_eq_empty.1 hr, cond_empty]
      exact indepFun_iff_measure_inter_preimage_eq_mul.2 fun _ _ _ _ => by simp

private lemma toMeasure_restEvent (P : PMF (V → α)) (s : V) (x : V → α) :
    P.toMeasure {y | ∀ t, t ≠ s → y t = x t} = ∑' j, P (update x s j) := by
  rw [PMF.toMeasure_apply _ (MeasurableSet.of_discrete)]
  have hinj : Injective fun j : α => update x s j := fun j k h => by
    simpa using congrFun h s
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun j => ?_
    rw [Set.indicator_of_mem]
    intro t ht
    rw [update_of_ne ht]
  · intro y hy
    have hy' : y ∈ {y | ∀ t, t ≠ s → y t = x t} := by
      by_contra hc; exact hy (Set.indicator_of_notMem hc _)
    refine ⟨y s, funext fun t => ?_⟩
    change update x s (y s) t = y t
    by_cases hts : t = s
    · subst hts; simp
    · rw [update_of_ne hts]; exact (hy' t hts).symm

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α] [Finite V] in
private lemma restEvent_inter_eval (s : V) (x : V → α) (k : α) :
    {y : V → α | ∀ t, t ≠ s → y t = x t} ∩ (fun y => y s) ⁻¹' {k} = {update x s k} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, rfl⟩
    funext t
    by_cases hts : t = s
    · subst hts; simp
    · rw [update_of_ne hts]; exact h t hts
  · rintro rfl
    exact ⟨fun t ht => update_of_ne ht _ _, update_self _ _ _⟩

-- The conditional law of one variable given the others, at a single value.
private theorem cond_map_eval_singleton (P : PMF (V → α)) (s : V) (x : V → α) (k : α) :
    ((P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map fun y => y s) {k} =
      (∑' j, P (update x s j))⁻¹ * P (update x s k) := by
  rw [Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton k),
    cond_apply MeasurableSet.of_discrete, restEvent_inter_eval,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toMeasure_restEvent]

end CondIndep

/-! ### The Poisson Markov network -/

namespace PoissonMarkovNetwork

section Mean

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The node mean `exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`, as a nonnegative real, of Yang et al.'s Eq. (8).
noncomputable def condMean (θ : V → ℝ) (Θ : Matrix V V ℝ) (s : V) (x : V → ℕ) : ℝ≥0 :=
  ⟨Real.exp (θ s + ∑ t ∈ univ.erase s, Θ s t * x t), (Real.exp_pos _).le⟩

theorem coe_condMean (θ : V → ℝ) (Θ : Matrix V V ℝ) (s : V) (x : V → ℕ) :
    (condMean θ Θ s x : ℝ) = Real.exp (θ s + ∑ t ∈ univ.erase s, Θ s t * x t) := rfl

end Mean

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Weight of the Poisson Markov network.** Let `V` be a finite linearly ordered set of nodes,
`θ : V → ℝ` node parameters and `Θ` a real `V × V` matrix of pair parameters. The weight of a
configuration of counts `x : V → ℕ` is

$$w(x) = \exp\Big(\sum_{s} \theta_s x_s + \sum_{s < t} \Theta_{st} x_s x_t
  - \sum_s \log x_s!\Big).$$

Only the entries `Θ s t` with `s < t` enter.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9) with
sufficient statistic `B(X) = X` and base measure `C(X) = -log X!`. -/
noncomputable def weight (θ : V → ℝ) (Θ : Matrix V V ℝ) (x : V → ℕ) : ℝ :=
  Real.exp (∑ s, θ s * x s + ∑ s, ∑ t with s < t, Θ s t * x s * x t - ∑ s, Real.log (x s)!)

-- The exponent of `weight` and the linear predictor of `condMean`.
private noncomputable def energy (θ : V → ℝ) (Θ : Matrix V V ℝ) (x : V → ℕ) : ℝ :=
  ∑ s, θ s * x s + ∑ s, ∑ t with s < t, Θ s t * x s * x t - ∑ s, Real.log (x s)!

private noncomputable def eta (θ : V → ℝ) (Θ : Matrix V V ℝ) (s : V) (x : V → ℕ) : ℝ :=
  θ s + ∑ t ∈ univ.erase s, Θ s t * x t

private lemma weight_eq (θ : V → ℝ) (Θ : Matrix V V ℝ) (x : V → ℕ) :
    weight θ Θ x = Real.exp (energy θ Θ x) := rfl

theorem weight_pos (θ : V → ℝ) (Θ : Matrix V V ℝ) (x : V → ℕ) : 0 < weight θ Θ x :=
  Real.exp_pos _

private lemma sum_update_mul (c : V → ℝ) (x : V → ℕ) (s : V) (k : ℕ) :
    ∑ v, c v * (update x s k v : ℝ) = ∑ v, c v * (update x s 0 v : ℝ) + c s * k := by
  rw [← Finset.add_sum_erase _ _ (mem_univ s), ← Finset.add_sum_erase _ _ (mem_univ s)]
  simp only [update_self, Nat.cast_zero, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [update_of_ne (ne_of_mem_erase hv), update_of_ne (ne_of_mem_erase hv)]

private lemma sum_log_update (x : V → ℕ) (s : V) (k : ℕ) :
    ∑ v, Real.log ((update x s k v)! : ℝ) =
      ∑ v, Real.log ((update x s 0 v)! : ℝ) + Real.log (k ! : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ s), ← Finset.add_sum_erase _ _ (mem_univ s)]
  simp only [update_self, Nat.factorial_zero, Nat.cast_one, Real.log_one, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [update_of_ne (ne_of_mem_erase hv), update_of_ne (ne_of_mem_erase hv)]

private lemma pair_update (Θ : Matrix V V ℝ) (hΘ : Θ.IsSymm) (x : V → ℕ) (s : V) (k : ℕ) :
    ∑ u, ∑ v with u < v, Θ u v * (update x s k u : ℝ) * (update x s k v : ℝ) =
      ∑ u, ∑ v with u < v, Θ u v * (update x s 0 u : ℝ) * (update x s 0 v : ℝ) +
        k * ∑ t ∈ univ.erase s, Θ s t * x t := by
  simp only [Finset.sum_filter]
  have key : ∀ u v, (if u < v then Θ u v * (update x s k u : ℝ) * (update x s k v : ℝ) else 0) =
      (if u < v then Θ u v * (update x s 0 u : ℝ) * (update x s 0 v : ℝ) else 0) +
        k * ((if u = s ∧ s < v then Θ s v * x v else 0) +
          (if v = s ∧ u < s then Θ s u * x u else 0)) := by
    intro u v
    by_cases huv : u < v
    · simp only [huv, ite_true]
      by_cases hu : u = s
      · subst hu
        have hv : v ≠ u := ne_of_gt huv
        simp [huv, hv]
        ring
      · by_cases hv : v = s
        · subst hv
          simp [hu, huv, hΘ.apply u v]
          ring
        · simp [hu, hv]
    · simp only [huv, ite_false, zero_add]
      have h1 : ¬ (u = s ∧ s < v) := fun h => huv (h.1 ▸ h.2)
      have h2 : ¬ (v = s ∧ u < s) := fun h => huv (h.1 ▸ h.2)
      simp [h1, h2]
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  -- collapse the indicator sums
  have e1 : ∑ u, ∑ v, (if u = s ∧ s < v then Θ s v * (x v : ℝ) else 0) =
      ∑ v, if s < v then Θ s v * (x v : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ite_and]
    rw [Finset.sum_ite_eq' univ s]
    simp
  have e2 : ∑ u, ∑ v, (if v = s ∧ u < s then Θ s u * (x u : ℝ) else 0) =
      ∑ u, if u < s then Θ s u * (x u : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [ite_and]
    rw [Finset.sum_ite_eq' univ s]
    simp
  simp only [Finset.sum_add_distrib]
  rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (mem_univ s)]
  simp only [lt_irrefl, ite_false, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  rcases lt_or_gt_of_ne (ne_of_mem_erase ht) with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

private lemma energy_update (θ : V → ℝ) (Θ : Matrix V V ℝ) (hΘ : Θ.IsSymm) (x : V → ℕ) (s : V)
    (k : ℕ) :
    energy θ Θ (update x s k) =
      energy θ Θ (update x s 0) + k * eta θ Θ s x - Real.log (k ! : ℝ) := by
  unfold energy eta
  rw [sum_update_mul θ x s k, pair_update Θ hΘ x s k, sum_log_update x s k]
  ring

-- the symmetric matrix with the same upper triangle
private def upperSymm (Θ : Matrix V V ℝ) : Matrix V V ℝ :=
  fun s t => if s < t then Θ s t else if t < s then Θ t s else 0

omit [Fintype V] in
private lemma upperSymm_isSymm (Θ : Matrix V V ℝ) : (upperSymm Θ).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply, upperSymm]
  rcases lt_trichotomy s t with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

private lemma energy_upperSymm (θ : V → ℝ) (Θ : Matrix V V ℝ) (x : V → ℕ) :
    energy θ (upperSymm Θ) x = energy θ Θ x := by
  unfold energy
  congr 2
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => ?_
  simp only [mem_filter, mem_univ, true_and] at ht
  simp [upperSymm, ht]

private lemma energy_zero (θ : V → ℝ) (Θ : Matrix V V ℝ) : energy θ Θ 0 = 0 := by
  simp [energy]

-- The exponent at the configuration that is `n` at `a`, `m` at `b > a` and `0` elsewhere.
private lemma energy_update_update_zero (θ : V → ℝ) (Θ : Matrix V V ℝ) {a b : V} (hab : a < b)
    (n m : ℕ) :
    energy θ Θ (update (update 0 a n) b m) =
      θ a * n + θ b * m + Θ a b * n * m - Real.log (n ! : ℝ) - Real.log (m ! : ℝ) := by
  have hS := upperSymm_isSymm Θ
  have hba : b ≠ a := ne_of_gt hab
  have hb : update (update (0 : V → ℕ) a n) b 0 = update (0 : V → ℕ) a n := by
    rw [update_eq_self_iff]; simp [update_of_ne hba]
  have ha : update (0 : V → ℕ) a 0 = (0 : V → ℕ) := by rw [update_eq_self_iff]; rfl
  have heta_a : eta θ (upperSymm Θ) a 0 = θ a := by simp [eta]
  have heta_b : eta θ (upperSymm Θ) b (update 0 a n) = θ b + Θ a b * n := by
    unfold eta
    rw [Finset.sum_eq_single a]
    · simp [upperSymm, not_lt_of_gt hab, hab]
    · intro t _ hta
      simp [update_of_ne hta]
    · intro h; exact absurd (mem_erase.2 ⟨ne_of_lt hab, mem_univ a⟩) h
  rw [← energy_upperSymm, energy_update θ _ hS (update 0 a n) b m, hb,
    energy_update θ _ hS (0 : V → ℕ) a n, ha, energy_zero, heta_a, heta_b]
  ring

-- The weight at the configuration that is `n` at `a`, `m` at `b > a` and `0` elsewhere.
theorem weight_update_update_zero (θ : V → ℝ) (Θ : Matrix V V ℝ) {a b : V} (hab : a < b)
    (n m : ℕ) :
    weight θ Θ (update (update 0 a n) b m) =
      Real.exp (θ a * n + θ b * m + Θ a b * n * m) / ((n ! : ℝ) * m !) := by
  rw [weight_eq, energy_update_update_zero θ Θ hab, Real.exp_sub, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (by positivity), div_div]

private lemma summable_weight_of_nonpos (θ : V → ℝ) (Θ : Matrix V V ℝ)
    (h : ∀ s t, s < t → Θ s t ≤ 0) : Summable (weight θ Θ) := by
  have hg : Summable fun x : V → ℕ => ∏ s, Real.exp (θ s) ^ x s / ((x s)! : ℝ) :=
    (MetaMathlibExt.hasSum_prod_pi (f := fun s n => Real.exp (θ s) ^ n / (n ! : ℝ))
      (fun s n => by positivity) (fun s => (Real.summable_pow_div_factorial _).hasSum)).summable
  refine Summable.of_nonneg_of_le (fun x => (weight_pos θ Θ x).le) (fun x => ?_) hg
  have hQ : ∑ s, ∑ t with s < t, Θ s t * (x s : ℝ) * x t ≤ 0 := by
    refine Finset.sum_nonpos fun s _ => Finset.sum_nonpos fun t ht => ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    have := h s t ht
    have hx : (0 : ℝ) ≤ x s * x t := by positivity
    nlinarith
  calc weight θ Θ x ≤ Real.exp (∑ s, θ s * x s - ∑ s, Real.log (x s)!) := by
        unfold weight
        exact Real.exp_le_exp.2 (by linarith)
    _ = ∏ s, Real.exp (θ s) ^ x s / ((x s)! : ℝ) := by
        rw [← Finset.sum_sub_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun s _ => ?_
        rw [Real.exp_sub, Real.exp_log (by positivity), ← Real.exp_nat_mul, mul_comm]

/-- **Divergence of the Poisson Markov network weight along a diagonal.** Let `V` be a finite
linearly ordered set, `θ : V → ℝ`, `Θ` a real `V × V` matrix and `a < b` nodes with
`Θ a b > 0`. For `n : ℕ` let `x⁽ⁿ⁾` be the configuration with `x⁽ⁿ⁾_a = x⁽ⁿ⁾_b = n` and all other
counts `0`, at which the weight of the Poisson Markov network is
`exp((θ_a + θ_b) n + Θ_ab n²) / (n!)²` (`weight_update_update_zero`). Then
`w(x⁽ⁿ⁾) → ∞` as `n → ∞`.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2: the log-partition
function is finite only if `θ_st ≤ 0`. -/
theorem tendsto_weight_update_update (θ : V → ℝ) (Θ : Matrix V V ℝ) {a b : V} (hab : a < b)
    (hpos : 0 < Θ a b) :
    Tendsto (fun n : ℕ => weight θ Θ (update (update 0 a n) b n)) atTop atTop := by
  set c := θ a + θ b
  set q := Θ a b
  -- `2 log n ≤ (q / 2) n` eventually
  have hlog : ∀ᶠ n : ℕ in atTop, 2 * Real.log n ≤ q / 2 * n := by
    have h := (Real.isLittleO_log_id_atTop.bound (c := q / 4) (by positivity))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      eventually_ge_atTop 1] with n hn hn1
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hl : 0 ≤ Real.log n := Real.log_nonneg h1
    rw [Real.norm_of_nonneg hl, id, Real.norm_of_nonneg (by linarith)] at hn
    linarith
  have hr : Tendsto (fun n : ℕ => c + q / 2 * n) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hr)
  filter_upwards [hlog, eventually_ge_atTop 1, hr.eventually (eventually_ge_atTop 0)]
    with n hn hn1 hL
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hfac : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  rw [comp_apply, weight_eq, energy_update_update_zero θ Θ hab]
  refine Real.exp_le_exp.2 ?_
  -- `c + q/2 n ≤ n (c + q n - 2 log n)`, as `c + q n - 2 log n ≥ c + q/2 n` and both are positive
  have hR : 0 ≤ c + q * n - 2 * Real.log n := by linarith
  have := mul_nonneg (sub_nonneg.2 h1) hR
  simp only [c, q] at *
  nlinarith

/-- **Normalizability of the Poisson Markov network.** Let `V` be a finite linearly ordered set,
`θ : V → ℝ` and `Θ` a real `V × V` matrix. The weight
`w(x) = exp(∑_s θ_s x_s + ∑_{s<t} Θ_st x_s x_t − ∑_s log x_s!)` of the Poisson Markov network
is summable over `x : V → ℕ` iff `Θ s t ≤ 0` for all `s < t`.

If all these entries are nonpositive, `w(x)` is at most `∏_s e^{θ_s x_s} / x_s!`, a product of
Poisson series; if `Θ a b > 0` for some `a < b`, `w` tends to infinity along the configurations
that are `n` at `a` and `b` and `0` elsewhere (`tendsto_weight_update_update`).

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, where `A(θ) < ∞`
is shown to imply `θ_st ≤ 0` for the Poisson graphical model. -/
theorem summable_weight_iff (θ : V → ℝ) (Θ : Matrix V V ℝ) :
    Summable (weight θ Θ) ↔ ∀ s t, s < t → Θ s t ≤ 0 := by
  refine ⟨fun h s t hst => ?_, summable_weight_of_nonpos θ Θ⟩
  by_contra hpos
  push Not at hpos
  have hinj : Injective fun n : ℕ => update (update (0 : V → ℕ) s n) t n := fun n m hnm => by
    have := congrFun hnm s
    simpa [update_of_ne (ne_of_lt hst)] using this
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_weight_update_update θ Θ hst hpos) 0
    (h.comp_injective hinj).tendsto_atTop_zero

/-- **Normalizability of the symmetric Poisson Markov network.** Let `V` be a finite linearly
ordered set, `θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix. The weight of the Poisson
Markov network is summable over `x : V → ℕ` iff `Θ s t ≤ 0` for all `s ≠ t`.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, where
`A(θ) < ∞` is shown to imply `θ_st ≤ 0` for the Poisson graphical model. -/
theorem summable_weight_iff_of_isSymm (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) :
    Summable (weight θ Θ) ↔ ∀ s t, s ≠ t → Θ s t ≤ 0 := by
  rw [summable_weight_iff]
  refine ⟨fun h s t hst => ?_, fun h s t hst => h s t (ne_of_lt hst)⟩
  rcases lt_or_gt_of_ne hst with h' | h'
  · exact h s t h'
  · rw [hΘ.apply t s]; exact h t s h'

theorem tsum_ofReal_weight_ne_zero (θ : V → ℝ) (Θ : Matrix V V ℝ) :
    ∑' x, ENNReal.ofReal (weight θ Θ x) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (weight_pos θ Θ 0))
    (le_tsum (fun x => ENNReal.ofReal (weight θ Θ x)) 0))

theorem tsum_ofReal_weight_eq (θ : V → ℝ) (Θ : Matrix V V ℝ) (h : Summable (weight θ Θ)) :
    ∑' x, ENNReal.ofReal (weight θ Θ x) = ENNReal.ofReal (∑' x, weight θ Θ x) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun x => (weight_pos θ Θ x).le) h).symm

/-- **Joint law of the Poisson Markov network.** When the weight `w` of the Poisson Markov
network is summable over `ℕ^V`, the probability mass function `x ↦ w(x) / ∑_y w(y)` on the
configurations `x : V → ℕ` (`PMF.normalize`).

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9). -/
noncomputable def joint (θ : V → ℝ) (Θ : Matrix V V ℝ) (h : Summable (weight θ Θ)) :
    PMF (V → ℕ) :=
  PMF.normalize (fun x => ENNReal.ofReal (weight θ Θ x)) (tsum_ofReal_weight_ne_zero θ Θ)
    (by rw [tsum_ofReal_weight_eq θ Θ h]; exact ENNReal.ofReal_ne_top)

theorem tsum_weight_pos (θ : V → ℝ) (Θ : Matrix V V ℝ) (h : Summable (weight θ Θ)) :
    0 < ∑' x, weight θ Θ x :=
  h.tsum_pos (fun x => (weight_pos θ Θ x).le) 0 (weight_pos θ Θ 0)

theorem joint_apply (θ : V → ℝ) (Θ : Matrix V V ℝ) (h : Summable (weight θ Θ)) (x : V → ℕ) :
    joint θ Θ h x = ENNReal.ofReal (weight θ Θ x / ∑' y, weight θ Θ y) := by
  rw [joint, PMF.normalize_apply, tsum_ofReal_weight_eq θ Θ h,
    ENNReal.ofReal_div_of_pos (tsum_weight_pos θ Θ h), div_eq_mul_inv]

theorem weight_update (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) (x : V → ℕ) (s : V)
    (k : ℕ) :
    weight θ Θ (update x s k) =
      weight θ Θ (update x s 0) * (condMean θ Θ s x : ℝ) ^ k / (k ! : ℝ) := by
  rw [weight_eq, weight_eq, energy_update θ Θ hΘ, Real.exp_sub, Real.exp_add,
    Real.exp_log (by positivity), Real.exp_nat_mul]
  rfl

/-- **Node conditionals of the Poisson Markov network.** Let `V` be a finite linearly ordered
set, `θ : V → ℝ`, `Θ` a symmetric real `V × V` matrix whose weight `w` is summable, and `P` the
joint law `x ↦ w(x) / ∑_y w(y)` (`joint`). For every node `s` and configuration `x : V → ℕ`,
the law of `X_s` under `P` conditioned on `X_t = x_t` for all `t ≠ s` is the Poisson law with mean
`condMean θ Θ s x = exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eqs. (8) and (9)
with `B(X) = X` and `C(X) = -log X!`. -/
theorem cond_map_eval_joint (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm)
    (h : Summable (weight θ Θ)) (s : V) (x : V → ℕ) :
    ((joint θ Θ h).toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
      poissonMeasure (condMean θ Θ s x) := by
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [cond_map_eval_singleton, poissonMeasure_singleton]
  set m : ℝ≥0 := condMean θ Θ s x
  set w0 := weight θ Θ (update x s 0)
  set Z := ∑' y, weight θ Θ y
  have hP : ∀ j, joint θ Θ h (update x s j) = ENNReal.ofReal (w0 * (m : ℝ) ^ j / (j ! : ℝ) / Z) :=
    fun j => by rw [joint_apply, weight_update θ hΘ x s j]
  simp only [hP]
  have hw0 : 0 < w0 := weight_pos θ Θ _
  have hZ : 0 < Z := tsum_weight_pos θ Θ h
  have hsum : HasSum (fun j : ℕ => w0 * (m : ℝ) ^ j / (j ! : ℝ) / Z) (w0 * Real.exp m / Z) := by
    have := (hasSum_one_poissonMeasure m).mul_left (w0 * Real.exp m / Z)
    rw [mul_one] at this
    convert this using 1
    funext j
    rw [Real.exp_neg]
    field_simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable, hsum.tsum_eq,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [Real.exp_neg]
  field_simp

private lemma eta_update_of_ne (θ : V → ℝ) (Θ : Matrix V V ℝ) {s t : V} (hst : s ≠ t)
    (x : V → ℕ) (a : ℕ) :
    eta θ Θ t (update x s a) = eta θ Θ t (update x s 0) + Θ t s * a := by
  have hs : s ∈ univ.erase t := mem_erase.2 ⟨hst, mem_univ s⟩
  unfold eta
  rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hs]
  simp only [update_self, Nat.cast_zero, mul_zero, zero_add]
  have : ∑ u ∈ (univ.erase t).erase s, Θ t u * (update x s a u : ℝ) =
      ∑ u ∈ (univ.erase t).erase s, Θ t u * (update x s 0 u : ℝ) :=
    Finset.sum_congr rfl fun u hu => by
      rw [update_of_ne (ne_of_mem_erase hu), update_of_ne (ne_of_mem_erase hu)]
  rw [this]
  ring

-- The exponent at `x` with `x_s := a` and `x_t := b`, as a function of `a` and `b`.
private lemma energy_update_update (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) {s t : V}
    (hst : s ≠ t) (x : V → ℕ) (a b : ℕ) :
    energy θ Θ (update (update x s a) t b) =
      energy θ Θ (update (update x t 0) s 0) + a * eta θ Θ s (update x t 0) +
        b * eta θ Θ t (update x s 0) + Θ s t * a * b - Real.log (a ! : ℝ) -
          Real.log (b ! : ℝ) := by
  rw [energy_update θ Θ hΘ (update x s a) t b, eta_update_of_ne θ Θ hst x a,
    update_comm hst a 0 x, energy_update θ Θ hΘ (update x t 0) s a, hΘ.apply s t]
  ring

private lemma energy_cross (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) {s t : V}
    (hst : s ≠ t) (x : V → ℕ) (a a' b b' : ℕ) :
    energy θ Θ (update (update x s a) t b) + energy θ Θ (update (update x s a') t b') =
      energy θ Θ (update (update x s a) t b') + energy θ Θ (update (update x s a') t b) +
        Θ s t * ((a : ℝ) - a') * ((b : ℝ) - b') := by
  simp only [energy_update_update θ hΘ hst]
  ring

private lemma joint_mul_joint (θ : V → ℝ) (Θ : Matrix V V ℝ) (h : Summable (weight θ Θ))
    (y z : V → ℕ) :
    joint θ Θ h y * joint θ Θ h z =
      ENNReal.ofReal (Real.exp (energy θ Θ y + energy θ Θ z) / (∑' x, weight θ Θ x) ^ 2) := by
  rw [joint_apply, joint_apply, ← ENNReal.ofReal_mul (div_nonneg (weight_pos θ Θ y).le
    (tsum_weight_pos θ Θ h).le), weight_eq, weight_eq, Real.exp_add]
  congr 1
  ring

/-- **Pairwise conditional independence in the Poisson Markov network.** Let `V` be a finite
linearly ordered set, `θ : V → ℝ`, `Θ` a symmetric real `V × V` matrix whose weight is
summable, and `s ≠ t` two nodes. Under the joint law (`joint`), `X_s` and `X_t` are
conditionally independent given all other variables (`CondIndepGivenRest`) iff `Θ s t = 0`.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9): the
pairwise model factors over the pairs with `θ_st ≠ 0`. -/
theorem condIndepGivenRest_joint_iff (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm)
    (h : Summable (weight θ Θ)) {s t : V} (hst : s ≠ t) :
    CondIndepGivenRest (joint θ Θ h).toMeasure s t ↔ Θ s t = 0 := by
  rw [condIndepGivenRest_toMeasure_iff _ hst]
  have hZ := tsum_weight_pos θ Θ h
  have key : ∀ (x : V → ℕ) (a a' b b' : ℕ),
      joint θ Θ h (update (update x s a) t b) * joint θ Θ h (update (update x s a') t b') =
          joint θ Θ h (update (update x s a) t b') * joint θ Θ h (update (update x s a') t b) ↔
        Θ s t * ((a : ℝ) - a') * ((b : ℝ) - b') = 0 := by
    intro x a a' b b'
    rw [joint_mul_joint, joint_mul_joint, energy_cross θ hΘ hst,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
      div_left_inj₀ (by positivity), Real.exp_eq_exp]
    constructor <;> intro h' <;> linarith
  simp only [key]
  constructor
  · intro h'
    simpa using h' 0 1 0 1 0
  · intro h' x a a' b b'
    simp [h']

/-- **Graph of the nonzero off-diagonal entries of a matrix.** For a real `V × V` matrix `Θ`, the
simple graph on `V` in which distinct nodes `s` and `t` are adjacent when `Θ s t ≠ 0` or
`Θ t s ≠ 0` (`SimpleGraph.fromRel`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.2, Eq. (4). -/
def markovGraph (Θ : Matrix V V ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun s t => Θ s t ≠ 0

omit [Fintype V] [LinearOrder V] in
theorem markovGraph_adj {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) {s t : V} :
    (markovGraph Θ).Adj s t ↔ s ≠ t ∧ Θ s t ≠ 0 := by
  rw [markovGraph, SimpleGraph.fromRel_adj, hΘ.apply t s, or_self]

/-- **Markov graphs of the Poisson Markov network.** Let `V` be a finite linearly ordered set,
`θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix whose weight is summable. The joint law
(`joint`) is pairwise Markov with respect to a simple graph `G` on `V` (`PairwiseMarkovMeasure`)
iff every pair of distinct nodes with `Θ s t ≠ 0` is adjacent in `G` (`markovGraph Θ ≤ G`). So
`markovGraph Θ`, whose edges are the pairs with `Θ s t ≠ 0`, is the least such graph.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eq. (9). -/
theorem pairwiseMarkovMeasure_joint_iff (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm)
    (h : Summable (weight θ Θ)) (G : SimpleGraph V) :
    PairwiseMarkovMeasure G (joint θ Θ h).toMeasure ↔ markovGraph Θ ≤ G := by
  constructor
  · intro hG s t hadj
    rw [markovGraph_adj hΘ] at hadj
    by_contra hn
    exact hadj.2 ((condIndepGivenRest_joint_iff θ hΘ h hadj.1).1 (hG hadj.1 hn))
  · intro hle s t hst hn
    rw [condIndepGivenRest_joint_iff θ hΘ h hst]
    by_contra h0
    exact hn (hle ((markovGraph_adj hΘ).2 ⟨hst, h0⟩))

omit [Fintype V] [LinearOrder V] in
private lemma le_toMeasure_restEvent [Finite V] (P : PMF (V → ℕ)) (s : V) (x : V → ℕ) :
    P x ≤ P.toMeasure {y | ∀ t, t ≠ s → y t = x t} := by
  rw [← PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]
  exact measure_mono fun y hy t _ => by rw [Set.mem_singleton_iff.1 hy]

/-- **Uniqueness of the Poisson Markov network given its node conditionals.** Let `V` be a
finite linearly ordered set, `θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix. Let `P` be a
probability mass function on `ℕ^V` such that, for every node `s` and configuration `x` whose
event `{y | y t = x t for all t ≠ s}` has positive probability, the law of `X_s` under `P`
conditioned on that event is the Poisson law with mean `exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`
(`condMean θ Θ s x`). Then the weight of
the Poisson Markov network is summable and `P` is its joint law (`joint`).

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Proposition 1
(the node conditionals specify a unique joint law). -/
theorem eq_joint_of_cond (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) (P : PMF (V → ℕ))
    (hP : ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        poissonMeasure (condMean θ Θ s x)) :
    ∃ h : Summable (weight θ Θ), P = joint θ Θ h := by
  -- the conditional masses, through the Poisson masses
  have hmass : ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 → ∀ k,
      P (update x s k) = (∑' j, P (update x s j)) *
        ENNReal.ofReal (Real.exp (-(condMean θ Θ s x : ℝ)) * (condMean θ Θ s x : ℝ) ^ k /
          (k ! : ℝ)) := by
    intro s x hx k
    have h1 : ((P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map fun y => y s) {k} =
        poissonMeasure (condMean θ Θ s x) {k} := by rw [hP s x hx]
    rw [cond_map_eval_singleton, poissonMeasure_singleton] at h1
    have hx' : ∑' j, P (update x s j) ≠ 0 := by rwa [← toMeasure_restEvent]
    have hxt : ∑' j, P (update x s j) ≠ ⊤ := by
      rw [← toMeasure_restEvent]; exact measure_ne_top _ _
    rw [← h1, ← mul_assoc, ENNReal.mul_inv_cancel hx' hxt, one_mul]
  -- positivity propagates along each coordinate
  have hprop : ∀ x, P x ≠ 0 → ∀ s k, P (update x s k) ≠ 0 := by
    intro x hx s k
    have hE : P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hx) (le_toMeasure_restEvent P s x))
    have hm : 0 < (condMean θ Θ s x : ℝ) := Real.exp_pos _
    rw [hmass s x hE k]
    refine mul_ne_zero ?_ (ne_of_gt (ENNReal.ofReal_pos.2
      (div_pos (mul_pos (Real.exp_pos _) (pow_pos hm k)) (by positivity))))
    rwa [← toMeasure_restEvent]
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hpos : ∀ y, P y ≠ 0 := by
    have : ∀ S : Finset V, ∀ y, (∀ v ∉ S, y v = x₀ v) → P y ≠ 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro y hy
        rw [show y = x₀ from funext fun v => hy v (Finset.notMem_empty v)]
        exact hx₀
      | insert a S _ ih =>
        intro y hy
        have hy' : ∀ v ∉ S, update y a (x₀ a) v = x₀ v := fun v hv => by
          by_cases hva : v = a
          · subst hva; simp
          · rw [update_of_ne hva]; exact hy v (by simp [hva, hv])
        have := hprop _ (ih _ hy') a (y a)
        rwa [update_idem, update_eq_self] at this
    exact fun y => this univ y fun v hv => absurd (mem_univ v) hv
  -- the ratio `P / weight` is unchanged when one coordinate changes
  have hstep : ∀ x s k, P (update x s k) * ENNReal.ofReal (weight θ Θ (update x s 0)) =
      P (update x s 0) * ENNReal.ofReal (weight θ Θ (update x s k)) := by
    intro x s k
    have hE : P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos x)) (le_toMeasure_restEvent P s x))
    rw [hmass s x hE k, hmass s x hE 0, weight_update θ hΘ x s k]
    set m : ℝ := (condMean θ Θ s x : ℝ)
    set w0 := weight θ Θ (update x s 0)
    have hw0 : 0 ≤ w0 := (weight_pos θ Θ _).le
    rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    simp
    ring
  have hconst : ∀ x, P x * ENNReal.ofReal (weight θ Θ 0) = P 0 * ENNReal.ofReal (weight θ Θ x) := by
    have : ∀ S : Finset V, ∀ x, (∀ v ∉ S, x v = 0) →
        P x * ENNReal.ofReal (weight θ Θ 0) = P 0 * ENNReal.ofReal (weight θ Θ x) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro x hx
        rw [show x = 0 from funext fun v => hx v (Finset.notMem_empty v)]
      | insert a S _ ih =>
        intro x hx
        have hx' : ∀ v ∉ S, update x a 0 v = 0 := fun v hv => by
          by_cases hva : v = a
          · subst hva; simp
          · rw [update_of_ne hva]; exact hx v (by simp [hva, hv])
        have h1 := ih _ hx'
        have h2 := hstep x a (x a)
        rw [update_eq_self] at h2
        have hw : ENNReal.ofReal (weight θ Θ (update x a 0)) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.2 (weight_pos θ Θ _))
        rw [← ENNReal.mul_left_inj hw ENNReal.ofReal_ne_top]
        calc P x * ENNReal.ofReal (weight θ Θ 0) * ENNReal.ofReal (weight θ Θ (update x a 0))
            = (P x * ENNReal.ofReal (weight θ Θ (update x a 0))) *
                ENNReal.ofReal (weight θ Θ 0) := by ring
          _ = (P (update x a 0) * ENNReal.ofReal (weight θ Θ 0)) *
                ENNReal.ofReal (weight θ Θ x) := by rw [h2]; ring
          _ = P 0 * ENNReal.ofReal (weight θ Θ x) * ENNReal.ofReal (weight θ Θ (update x a 0)) := by
                rw [h1]; ring
    exact fun x => this univ x fun v hv => absurd (mem_univ v) hv
  -- sum the identity
  have hc0 : P 0 ≠ 0 := hpos 0
  have hc : P 0 ≠ ⊤ := PMF.apply_ne_top P 0
  have hd0 : ENNReal.ofReal (weight θ Θ 0) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (weight_pos θ Θ 0))
  have htot : ENNReal.ofReal (weight θ Θ 0) =
      P 0 * ∑' x, ENNReal.ofReal (weight θ Θ x) := by
    rw [← ENNReal.tsum_mul_left, ← tsum_congr hconst, ENNReal.tsum_mul_right, P.tsum_coe,
      one_mul]
  have hfin : ∑' x, ENNReal.ofReal (weight θ Θ x) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hc0] at htot
    exact ENNReal.ofReal_ne_top htot
  have hsum : Summable (weight θ Θ) := by
    refine (ENNReal.summable_toReal hfin).congr fun x => ?_
    exact ENNReal.toReal_ofReal (weight_pos θ Θ x).le
  refine ⟨hsum, PMF.ext fun x => ?_⟩
  rw [joint, PMF.normalize_apply]
  have hT0 : ∑' x, ENNReal.ofReal (weight θ Θ x) ≠ 0 := tsum_ofReal_weight_ne_zero θ Θ
  rw [← ENNReal.mul_left_inj hd0 ENNReal.ofReal_ne_top, hconst x, htot]
  rw [mul_comm (P 0) (ENNReal.ofReal (weight θ Θ x)), mul_assoc (ENNReal.ofReal (weight θ Θ x))]
  congr 1
  rw [← mul_assoc, mul_comm ((∑' x, ENNReal.ofReal (weight θ Θ x))⁻¹) (P 0), mul_assoc,
    ENNReal.inv_mul_cancel hT0 hfin, mul_one]

/-- **Existence of a joint law with Poisson node conditionals.** Let `V` be a finite linearly
ordered set, `θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix. Some probability mass function
`P` on `ℕ^V` has, for every node `s` and configuration `x` whose event
`{y | y t = x t for all t ≠ s}` has positive probability, the Poisson law with mean
`exp(θ_s + ∑_{t ≠ s} Θ_st x_t)` (`condMean θ Θ s x`) as the law of `X_s` conditioned on that
event, iff `Θ s t ≤ 0` for all `s ≠ t`.

Source: E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2: the Poisson
graphical model requires `θ_st ≤ 0`. -/
theorem exists_cond_eq_poissonMeasure_iff (θ : V → ℝ) {Θ : Matrix V V ℝ} (hΘ : Θ.IsSymm) :
    (∃ P : PMF (V → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        poissonMeasure (condMean θ Θ s x)) ↔ ∀ s t, s ≠ t → Θ s t ≤ 0 := by
  rw [← summable_weight_iff_of_isSymm θ hΘ]
  constructor
  · rintro ⟨P, hP⟩
    exact (eq_joint_of_cond θ hΘ P hP).1
  · intro h
    exact ⟨joint θ Θ h, fun s x _ => cond_map_eval_joint θ hΘ h s x⟩

end PoissonMarkovNetwork

end Cslib.MachineLearning.GraphicalModels
