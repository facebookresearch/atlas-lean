/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Domains.Biology.Ecology.AlternatingDonationGame
public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import Domains.Biology.Ecology.ZeroDeterminantStrategyEqualizerScore
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
import Domains.Biology.Ecology.MemoryOneQuadraticRatio
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix

/-!
# Introspection dynamics for players with different memory spaces

Two players play the infinitely repeated donation game, with benefit `b` and cost `c`, using
memory-one strategies `p = (p_CC, p_CD, p_DC, p_DD) ∈ [0, 1]⁴`: `p_ij` is the probability of
cooperating after a round in which the player played `i` and the co-player `j` (indices
`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, own move first). Each player is restricted to a memory
space: all memory-one strategies `M = [0, 1]⁴`, the reactive strategies
`R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}`, which condition only on the co-player's last move, or
the unconditional strategies `U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}`, with `U ⊆ R ⊆ M`
(`memorySpace_subset`).

The payoff of player `i` against the co-player's strategy is Press and Dyson's ratio
`π_i = D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` of determinants, with `Π₁ = (b - c, -c, b, 0)` and
`Π₂ = (b - c, b, -c, 0)`. When the outcome chain `M(p₁, p₂)` on `CC, CD, DC, DD` is primitive,
it is `π_i = v · Π_i` for its unique stationary distribution `v`
(`payoff_eq_dotProduct_of_isPrimitive`).

Introspection dynamics (`introspectionDynamics`) is a Markov kernel on pairs of strategies
(`isMarkovKernel_introspectionDynamics`): at each step one of the two players, each with
probability `1/2`, draws a uniformly random strategy from its memory space and switches to it
with probability `1 / (1 + e^{-β (π' - π)})`. The uniform distributions on `R` and `U` are
images of the uniform distributions on `[0, 1]²` and `[0, 1]`, and they are probability
measures carried by their memory spaces (`uniform_memorySpace`). Along a path of states, the
time-averaged payoff after `T` steps is `(1/T) ∑_{t = 1}^{T} π_i(t)`, and a `3 × 3` matrix of
such averages, one for each pair of memory spaces, is the payoff matrix of a replicator
equation on the simplex of memory-space frequencies.

## References

* L. Schmid, C. Hilbe, K. Chatterjee and M. A. Nowak, "Direct reciprocity between individuals
  that use different strategy spaces", PLoS Computational Biology 18 (2022), e1010149:
  Results, Eqs. (1)–(6), and Methods, Eqs. (9)–(24).
* W. H. Press and F. J. Dyson, "Iterated Prisoner's Dilemma contains strategies that dominate
  any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Domains.Biology.Ecology.IntrospectionDynamics

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.AlternatingDonationGame (IsReactive)
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet (dotProduct_eq_div_pdDet)
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
  (markovMatrix_mem_rowStochastic_of_mem_Icc)
open MathlibExt.Probability.FiniteMarkovChainConvergence (stationary_unique)

/-- **Introspection dynamics for players with different memory spaces.** A state is a pair
`(p₁, p₂)` of memory-one strategies `pᵢ : Fin 4 → ℝ` (indices `0 = CC`, `1 = CD`, `2 = DC`,
`3 = DD`, own move first); the players are indexed by `Fin 2` (`0` for player 1) and the
memory spaces by `Fin 3` (`0` for `M`, `1` for `R`, `2` for `U`). For benefit `b`, cost `c`,
selection strength `β` and memory spaces `S 0` and `S 1` of the two players,
`introspectionDynamics b c β S` is the Markov kernel that, from `(p₁, p₂)`, chooses a player
`i` with probability `1/2`, draws `p'` from `uniform (S i)` (`proposal S`), and moves to the
state with `pᵢ` replaced by `p'` (`update`) with probability
`ϱ = 1 / (1 + e^{-β (π'ᵢ - πᵢ)})` (`switchProbability`), where `πᵢ` and `π'ᵢ` are player `i`'s
payoffs `payoff b c i` before and after the replacement, and otherwise stays (`acceptance`).

Its auxiliary definitions are the memory spaces `memorySpace`, their uniform distributions
`uniform`, the payoff `payoff`, the time average `timeAverage` of payoffs along a path of states,
and the fitness `fitness` and replicator dynamics `IsMemoryDynamics` of memory-space
frequencies under a `3 × 3` payoff matrix.

The definition accepts every real `β`, `b` and `c`.

Schmid, Hilbe, Chatterjee and Nowak's version (Results, "Learning among players with fixed
memory capacities", Eqs. (5)–(6), and "Model extensions"): one of the two players "is randomly
picked", experiments with "a randomly chosen new strategy" of its strategy space, each entry of
which "is taken uniformly between [0, 1]", and switches with probability
`ϱ = 1 / (1 + e^{-β (π'ᵢ - πᵢ)})`, `β ≥ 0`.

Source: L. Schmid, C. Hilbe, K. Chatterjee and M. A. Nowak, "Direct reciprocity between
individuals that use different strategy spaces", PLoS Computational Biology 18 (2022),
e1010149, Results, Eqs. (5)–(6), and Methods, Eqs. (9)–(24). -/
noncomputable def introspectionDynamics (b c β : ℝ) (S : Fin 2 → Fin 3) :
    Kernel ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  acceptance b c β ∘ₖ (Kernel.id ×ₖ Kernel.const _ (proposal S))
where
  /-- **Memory spaces.** `memorySpace 0 = M = [0, 1]⁴`, the memory-one strategies;
  `memorySpace 1 = R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}`, the reactive strategies; and
  `memorySpace 2 = U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}`, the unconditional strategies.

  Schmid, Hilbe, Chatterjee and Nowak's version (Results, Eqs. (2)–(4); Methods,
  Eqs. (10)–(12)), with two corrections: their Eqs. (3) and (11) print `R`'s second condition
  as `p_DC = p_DD`, and Eqs. (4) and (12) print `U`'s condition as
  `p_CC = p_DC = p_DC = p_DD`; their text describes `R` as the strategies that "do not
  condition their behavior on their own previous move" and `U` as those that "play the same
  action irrespective of the previous outcome". -/
  memorySpace (k : Fin 3) : Set (Fin 4 → ℝ) :=
    ![{p | IsStrategy p}, {p | IsStrategy p ∧ IsReactive p},
      {p | IsStrategy p ∧ p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3}] k
  /-- **Uniform distributions on the memory spaces.** With `λ` the uniform distribution on
  `[0, 1]` (Lebesgue measure restricted to `[0, 1]`): `uniform 0` is the product `λ⁴` on `M`,
  `uniform 1` is the image of `λ²` under `(x, y) ↦ (x, y, x, y)`, and `uniform 2` is the image
  of `λ` under `x ↦ (x, x, x, x)`. -/
  uniform (k : Fin 3) : Measure (Fin 4 → ℝ) :=
    ![Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc 0 1),
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Icc 0 1)).map
        fun y => ![y 0, y 1, y 0, y 1],
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map fun x => fun _ => x] k
  /-- **Proposals.** The distribution of the pair `(i, p')` of the chosen player and the
  proposed strategy: `∑ᵢ (1/2) δᵢ ⊗ uniform (S i)`. -/
  proposal (S : Fin 2 → Fin 3) : Measure (Fin 2 × (Fin 4 → ℝ)) :=
    ∑ i : Fin 2, (2⁻¹ : ℝ≥0∞) • (Measure.dirac i).prod (uniform (S i))
  /-- **Long-run payoffs.** Player `i`'s payoff in the state `x = (p₁, p₂)` is Press and
  Dyson's ratio `D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` of the determinants `pdDet`, with
  `Π₁ = (b - c, -c, b, 0)` (`payoffX`) for player 1 and `Π₂ = (b - c, b, -c, 0)` (`payoffY`)
  for player 2; it is `0` when `D(p₁, p₂, 1) = 0`.

  Schmid, Hilbe, Chatterjee and Nowak's version (Methods, Eqs. (13)–(16)): for a primitive
  outcome chain `M(p₁, p₂)`, `π_i = v · Π_i` for its unique stationary distribution `v`, or by
  Press and Dyson's formula. -/
  payoff (b c : ℝ) (i : Fin 2) (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
    pdDet x.1 x.2 (![payoffX (b - c) (-c) b 0, payoffY (b - c) (-c) b 0] i) / pdDet x.1 x.2 1
  /-- **Switching probability.** `ϱ = 1 / (1 + e^{-β Δ})` for selection strength `β` and
  payoff gain `Δ = π' - π`. -/
  switchProbability (β Δ : ℝ) : ℝ := Real.sigmoid (β * Δ)
  /-- **Updated state.** For the state `x = (p₁, p₂)` and the proposal `(i, p')`, the state
  with `pᵢ` replaced by `p'`. -/
  update (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (y : Fin 2 × (Fin 4 → ℝ)) :
      (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    if y.1 = 0 then (y.2, x.2) else (x.1, y.2)
  /-- **Acceptance.** From the state `x` and the proposal `y = (i, p')`, the law
  `ϱ δ_{update x y} + (1 - ϱ) δ_x`, with `ϱ` the switching probability for player `i`'s payoff
  gain `payoff b c i (update x y) - payoff b c i x`. -/
  acceptance (b c β : ℝ) :
      Kernel (((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 2 × (Fin 4 → ℝ)))
        ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    Kernel.withDensity (Kernel.deterministic
        (fun a => if a.2.1 = 0 then (a.2.2, a.1.2) else (a.1.1, a.2.2)) (by
        refine Measurable.ite ?_ ?_ ?_
        · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
        · fun_prop
        · fun_prop))
      (fun a _ => ENNReal.ofReal (switchProbability β
        (payoff b c a.2.1 (update a.1 a.2) - payoff b c a.2.1 a.1))) +
    Kernel.withDensity (Kernel.deterministic Prod.fst measurable_fst)
      (fun a _ => ENNReal.ofReal (1 - switchProbability β
        (payoff b c a.2.1 (update a.1 a.2) - payoff b c a.2.1 a.1)))
  /-- **Time-averaged payoff.** Along a path `ω` of states, player `i`'s payoff averaged over
  the first `T` steps, `(1/T) ∑_{t = 1}^{T} π_i(ω t)` (Schmid, Hilbe, Chatterjee and Nowak,
  Eq. (6)). -/
  timeAverage (b c : ℝ) (i : Fin 2) (T : ℕ) (ω : ℕ → (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, payoff b c i (ω t)
  /-- **Fitness of memory spaces.** For a `3 × 3` payoff matrix `A`, with `A k l` the
  time-averaged payoff of memory space `k` against memory space `l`, and frequencies
  `x : Fin 3 → ℝ`, the fitness `f_k = ∑_l A k l x_l`, that is `f = A x` (Schmid, Hilbe,
  Chatterjee and Nowak, Eqs. (21)–(22)). -/
  fitness (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := A *ᵥ x
  /-- **Replicator dynamics of memory spaces.** `x : ℝ → Fin 3 → ℝ` solves the replicator
  equation `x_k' = x_k (f_k - f̄)` for `t ≥ 0` with `f = fitness A`, starting on the simplex
  `x_k ≥ 0`, `∑ x_k = 1` (Schmid, Hilbe, Chatterjee and Nowak, Eqs. (23)–(24)). -/
  IsMemoryDynamics (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
    MathlibExt.Biology.Dynamics.Replicator.IsSolution (fitness A) x ∧
      (∀ k, 0 ≤ x 0 k) ∧ ∑ k, x 0 k = 1

/-! ### Memory spaces and their uniform distributions -/

/-- **Nested memory spaces.** Every unconditional strategy is reactive and every reactive
strategy is memory-one: `U ⊆ R ⊆ M`.

Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, after Eq. (4). -/
theorem memorySpace_subset :
    introspectionDynamics.memorySpace 2 ⊆ introspectionDynamics.memorySpace 1 ∧
      introspectionDynamics.memorySpace 1 ⊆ introspectionDynamics.memorySpace 0 := by
  refine ⟨fun p hp => ?_, fun p hp => hp.1⟩
  obtain ⟨hs, h01, h12, h23⟩ := hp
  exact ⟨hs, h01.trans h12, h12.trans h23⟩

private theorem isProbabilityMeasure_unit :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

attribute [local instance] isProbabilityMeasure_unit

private theorem pi_unit_compl {n : ℕ} :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Icc 0 1))
      (Set.univ.pi fun _ => Set.Icc 0 1)ᶜ = 0 := by
  rw [measure_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (measure_ne_top _ _),
    Measure.pi_pi]
  simp [Measure.restrict_apply measurableSet_Icc, Real.volume_Icc]

private theorem setOf_isStrategy :
    {p : Fin 4 → ℝ | IsStrategy p} = Set.univ.pi fun _ => Set.Icc 0 1 := by
  ext p
  simp only [Set.mem_ofPred_eq, IsStrategy, Set.mem_univ_pi]

private theorem measurableSet_isStrategy : MeasurableSet {p : Fin 4 → ℝ | IsStrategy p} := by
  rw [setOf_isStrategy]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

private theorem measurable_reactiveEmbedding :
    Measurable fun y : Fin 2 → ℝ => (![y 0, y 1, y 0, y 1] : Fin 4 → ℝ) := by
  refine measurable_pi_iff.2 fun j => ?_
  fin_cases j
  exacts [measurable_pi_apply 0, measurable_pi_apply 1, measurable_pi_apply 0,
    measurable_pi_apply 1]

private theorem measurable_diagonal : Measurable fun x : ℝ => (fun _ => x : Fin 4 → ℝ) :=
  measurable_pi_iff.2 fun _ => measurable_id

/-- **Uniform proposals.** For each memory space `k`, `uniform k` is a probability measure,
and it is carried by `memorySpace k`: the complement has measure `0`. -/
theorem uniform_memorySpace (k : Fin 3) :
    IsProbabilityMeasure (introspectionDynamics.uniform k) ∧
      introspectionDynamics.uniform k (introspectionDynamics.memorySpace k)ᶜ = 0 := by
  fin_cases k
  · change IsProbabilityMeasure (Measure.pi fun _ : Fin 4 =>
        (volume : Measure ℝ).restrict (Set.Icc 0 1)) ∧
      (Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc 0 1))
        {p : Fin 4 → ℝ | IsStrategy p}ᶜ = 0
    rw [setOf_isStrategy]
    exact ⟨inferInstance, pi_unit_compl⟩
  · change IsProbabilityMeasure ((Measure.pi fun _ : Fin 2 =>
        (volume : Measure ℝ).restrict (Set.Icc 0 1)).map fun y => ![y 0, y 1, y 0, y 1]) ∧
      ((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Icc 0 1)).map
        fun y => ![y 0, y 1, y 0, y 1]) {p : Fin 4 → ℝ | IsStrategy p ∧ IsReactive p}ᶜ = 0
    have hS : MeasurableSet {p : Fin 4 → ℝ | IsStrategy p ∧ IsReactive p} :=
      measurableSet_isStrategy.inter ((measurableSet_eq_fun (measurable_pi_apply 0)
        (measurable_pi_apply 2)).inter (measurableSet_eq_fun (measurable_pi_apply 1)
        (measurable_pi_apply 3)))
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_apply measurable_reactiveEmbedding hS.compl]
    refine measure_mono_null (fun y hy => ?_) (pi_unit_compl (n := 2))
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hy ⊢
    intro hy'
    refine hy ⟨fun j => ?_, rfl, rfl⟩
    have h := fun i => hy' i (Set.mem_univ i)
    fin_cases j <;> simpa using h _
  · change IsProbabilityMeasure (((volume : Measure ℝ).restrict (Set.Icc 0 1)).map
        fun x => fun _ => x) ∧
      (((volume : Measure ℝ).restrict (Set.Icc 0 1)).map fun x => (fun _ => x : Fin 4 → ℝ))
        {p : Fin 4 → ℝ | IsStrategy p ∧ p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3}ᶜ = 0
    have hS : MeasurableSet {p : Fin 4 → ℝ | IsStrategy p ∧ p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3} :=
      measurableSet_isStrategy.inter ((measurableSet_eq_fun (measurable_pi_apply 0)
        (measurable_pi_apply 1)).inter ((measurableSet_eq_fun (measurable_pi_apply 1)
        (measurable_pi_apply 2)).inter (measurableSet_eq_fun (measurable_pi_apply 2)
        (measurable_pi_apply 3))))
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_apply measurable_diagonal hS.compl]
    have h0 : ((volume : Measure ℝ).restrict (Set.Icc 0 1)) (Set.Icc 0 1)ᶜ = 0 := by
      simp [Measure.restrict_apply measurableSet_Icc.compl]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
    intro hx'
    exact hx ⟨fun _ => hx', by simp, by simp, by simp⟩

/-! ### Payoffs -/

/-- **Long-run payoff from the stationary distribution.** If `p₁, p₂ ∈ [0, 1]⁴` and the outcome
chain `M(p₁, p₂)` (`markovMatrix`) is primitive, then for its stationary distribution `v`
(`IsStationary`: `v M(p₁, p₂) = v`, `v ≥ 0`, `∑ v = 1`), player `i`'s payoff is `π_i = v · Π_i`,
with `Π₁ = (b - c, -c, b, 0)` and `Π₂ = (b - c, b, -c, 0)`.

Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (13)–(16). -/
theorem payoff_eq_dotProduct_of_isPrimitive {b c : ℝ} {p q v : Fin 4 → ℝ} (hp : IsStrategy p)
    (hq : IsStrategy q) (hprim : (markovMatrix p q).IsPrimitive)
    (hv : IsStationary (markovMatrix p q) v) (i : Fin 2) :
    introspectionDynamics.payoff b c i (p, q) =
      v ⬝ᵥ ![payoffX (b - c) (-c) b 0, payoffY (b - c) (-c) b 0] i := by
  have hstoch := markovMatrix_mem_rowStochastic_of_mem_Icc hp hq
  have huniq : ∃! w, IsStationary (markovMatrix p q) w :=
    ⟨v, hv, fun w hw => (stationary_unique hstoch hprim hv.2.1 hv.2.2 hv.1 hw.2.2 hw.1).symm⟩
  have hD : pdDet p q 1 ≠ 0 := by
    rw [MemoryOneQuadraticRatio.pdDet_one]
    exact neg_ne_zero.mpr ((MemoryOneQuadraticRatio.payoffDenominator_ne_zero_iff hp hq).2 huniq)
  rw [dotProduct_eq_div_pdDet hp hq hv hD]
  rfl

/-! ### Introspection dynamics is a Markov kernel -/

private theorem continuous_vec4 {Z : Type*} [TopologicalSpace Z] {f₀ f₁ f₂ f₃ : Z → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun z => (![f₀ z, f₁ z, f₂ z, f₃ z] : Fin 4 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

private theorem continuous_pdDet :
    Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) => pdDet z.1 z.2.1 z.2.2 := by
  have hC := continuous_vec4 (Z := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (f₀ := fun z => -1 + z.1 0 * z.2.1 0) (f₁ := fun z => z.1 1 * z.2.1 2)
    (f₂ := fun z => z.1 2 * z.2.1 1) (f₃ := fun z => z.1 3 * z.2.1 3)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hP := continuous_vec4 (Z := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (f₀ := fun z => -1 + z.1 0) (f₁ := fun z => -1 + z.1 1) (f₂ := fun z => z.1 2)
    (f₃ := fun z => z.1 3) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hQ := continuous_vec4 (Z := (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (f₀ := fun z => -1 + z.2.1 0) (f₁ := fun z => z.2.1 2) (f₂ := fun z => -1 + z.2.1 1)
    (f₃ := fun z => z.2.1 3) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hF : Continuous fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) => z.2.2 :=
    continuous_snd.comp continuous_snd
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h := continuous_vec4 ((continuous_apply i).comp hC) ((continuous_apply i).comp hP)
    ((continuous_apply i).comp hQ) ((continuous_apply i).comp hF)
  exact (continuous_apply j).comp h

private theorem measurable_pdDet {α : Type*} [MeasurableSpace α] {p q f : α → Fin 4 → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hf : Measurable f) :
    Measurable fun a => pdDet (p a) (q a) (f a) := by
  have hg : Measurable fun a => (p a, q a, f a) := hp.prodMk (hq.prodMk hf)
  have h := continuous_pdDet.measurable.comp hg
  exact h

private theorem measurable_payoff (b c : ℝ) {α : Type*} [MeasurableSpace α] {i : α → Fin 2}
    {x : α → (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hi : Measurable i) (hx : Measurable x) :
    Measurable fun a => introspectionDynamics.payoff b c (i a) (x a) := by
  unfold introspectionDynamics.payoff
  have hvec : Measurable fun a =>
      (![payoffX (b - c) (-c) b 0, payoffY (b - c) (-c) b 0] : Fin 2 → Fin 4 → ℝ) (i a) :=
    (measurable_of_countable
      (![payoffX (b - c) (-c) b 0, payoffY (b - c) (-c) b 0] : Fin 2 → Fin 4 → ℝ)).comp hi
  exact (measurable_pdDet hx.fst hx.snd hvec).div (measurable_pdDet hx.fst hx.snd measurable_const)

private theorem measurable_update :
    Measurable fun a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 2 × (Fin 4 → ℝ)) =>
      introspectionDynamics.update a.1 a.2 := by
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  · fun_prop
  · fun_prop

private theorem isMarkovKernel_acceptance (b c β : ℝ) :
    IsMarkovKernel (introspectionDynamics.acceptance b c β) := by
  set ρ : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 2 × (Fin 4 → ℝ)) → ℝ := fun a =>
    introspectionDynamics.switchProbability β
      (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
        introspectionDynamics.payoff b c a.2.1 a.1) with hρ
  have hρm : Measurable ρ := by
    have hΔ := (measurable_payoff b c (measurable_fst.comp measurable_snd) measurable_update).sub
      (measurable_payoff b c (measurable_fst.comp measurable_snd) measurable_fst)
    have hβΔ := (measurable_const (a := β)).mul hΔ
    have h := continuous_sigmoid.measurable.comp hβΔ
    exact h
  have hρ01 : ∀ a, 0 ≤ ρ a ∧ ρ a ≤ 1 := fun a =>
    ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  have hm1 : Measurable (Function.uncurry fun (a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin 2 × (Fin 4 → ℝ))) (_ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) => ENNReal.ofReal (ρ a)) :=
    (ENNReal.measurable_ofReal.comp hρm).comp measurable_fst
  have hm2 : Measurable (Function.uncurry fun (a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin 2 × (Fin 4 → ℝ))) (_ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) => ENNReal.ofReal (1 - ρ a)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub hρm)).comp measurable_fst
  refine ⟨fun a => ⟨?_⟩⟩
  rw [introspectionDynamics.acceptance, add_apply, add_apply,
    Kernel.withDensity_apply _ hm1, Kernel.withDensity_apply _ hm2,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_univ, lintegral_const, lintegral_const,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (hρ01 a).1 (sub_nonneg.2 (hρ01 a).2), add_sub_cancel,
    ENNReal.ofReal_one]

/-- **Introspection dynamics is a Markov kernel.** For every benefit `b`, cost `c`, selection
strength `β` and pair `S` of memory spaces, `introspectionDynamics b c β S` assigns a
probability measure to every state. -/
theorem isMarkovKernel_introspectionDynamics (b c β : ℝ) (S : Fin 2 → Fin 3) :
    IsMarkovKernel (introspectionDynamics b c β S) := by
  have h₀ : IsProbabilityMeasure (introspectionDynamics.uniform (S 0)) :=
    (uniform_memorySpace (S 0)).1
  have h₁ : IsProbabilityMeasure (introspectionDynamics.uniform (S 1)) :=
    (uniform_memorySpace (S 1)).1
  have : IsProbabilityMeasure (introspectionDynamics.proposal S) := by
    constructor
    simp only [introspectionDynamics.proposal, Fin.sum_univ_two, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]
  have := isMarkovKernel_acceptance b c β
  unfold introspectionDynamics
  infer_instance

end Domains.Biology.Ecology.IntrospectionDynamics
