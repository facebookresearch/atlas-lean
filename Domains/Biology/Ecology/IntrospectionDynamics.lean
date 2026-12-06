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

The payoff of player `i` in the state `(p₁, p₂)` is Press and Dyson's ratio
`π_i = D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` of determinants, with `Π₁ = (b - c, -c, b, 0)` and
`Π₂ = (b - c, b, -c, 0)`, read as `0` where `D(p₁, p₂, 1) = 0`. When the outcome chain
`M(p₁, p₂)` on `CC, CD, DC, DD` is primitive, the ratio equals `v · Π_i` for its unique
stationary distribution `v` (`payoff_eq_dotProduct_of_isPrimitive`).

Introspection dynamics (`introspectionDynamics`) is a Markov kernel on pairs `(p₁, p₂)` of
vectors of `ℝ⁴` (`isMarkovKernel_introspectionDynamics`): at each step one of the two players,
each with probability `1/2`, draws a uniformly random strategy from its memory space and
switches to it with probability `1 / (1 + e^{-β (π' - π)})`. The uniform distributions on `R`
and `U` are images of the uniform distributions on `[0, 1]²` and `[0, 1]`, and they are
probability measures carried by their memory spaces (`uniform_memorySpace`), so from a state in
the two memory spaces the step stays in them with probability one
(`introspectionDynamics_memorySpace_compl`). Along a path of states, the time-averaged payoff
after `T` steps is `(1/T) ∑_{t = 1}^{T} π_i(t)`, and a `3 × 3` matrix of such averages, one for
each pair of memory spaces, is the payoff matrix of a replicator equation on the simplex of
memory-space frequencies.

## Implementation notes

* **The step.** Schmid, Hilbe, Chatterjee and Nowak describe it in words (Results, "Learning
  among players with fixed memory capacities", Eqs. (5)–(6)): one of the two players "is
  randomly picked", experiments with "a randomly chosen new strategy" of its strategy space, and
  switches with probability `ϱ = 1 / (1 + e^{-β (π'ᵢ - πᵢ)})`, `β ≥ 0`; each entry of a new
  strategy "is taken uniformly between [0, 1]" ("Model extensions"). `introspectionDynamics`
  reads "randomly picked" as probability `1/2` for each player and the uniform sampling as the
  distributions `uniform`, and it accepts every real `β`, `b` and `c`.
* **The memory spaces.** The source's Eqs. (3) and (11) print the second condition of `R` as
  `p_DC = p_DD`, and its Eqs. (4) and (12) print the condition of `U` as
  `p_CC = p_DC = p_DC = p_DD`. Its text describes `R` as the strategies that "do not condition
  their behavior on their own previous move" and `U` as those that "play the same action
  irrespective of the previous outcome"; `memorySpace` states these sets, which corrects the
  printed equations.
* **The payoff.** The source defines `π_i = v · Π_i` for a primitive outcome chain, with `v` its
  unique stationary distribution (Methods, Eqs. (13)–(14)), and computes payoffs "for any generic
  strategies" by Press and Dyson's formula (Eqs. (15)–(16)). The learning step compares the
  payoffs of every proposal, and its acceptance probability must be measurable for the step to
  be a kernel; `MemoryOneQuadraticRatio.longRunPayoff` picks a stationary distribution with
  `Classical.choose`, which gives no measurability. So `payoff` is the ratio, which is total and
  measurable, and `payoff_eq_dotProduct_of_isPrimitive` shows that it equals `v · Π_i` on
  primitive chains. Its value `0` where `D(p₁, p₂, 1) = 0` is Lean's convention for division by
  zero, not the source's.
* **Eq. (16).** The second row of the source's determinant (16) begins with `p_CC q_DC`; `pdDet`
  has `p_CD q_DC` there, as in Press and Dyson's determinant (their Fig. 2B, `p₂q₃`) and as the
  second row of the source's outcome chain (13) gives, which corrects that misprint.
* **The state space.** The kernel acts on all pairs of vectors of `ℝ⁴`, not only on pairs of
  strategies in the two memory spaces.
* **The time average and the matrix.** `timeAverage` is the average along a given path of states,
  the quantity of the source's Eq. (6), which the source estimates by simulating `T = 10⁹` steps;
  no expectation over paths is defined. The `3 × 3` matrix of `fitness` and `IsMemoryDynamics` is
  any real matrix indexed by the memory spaces.

## References

* L. Schmid, C. Hilbe, K. Chatterjee and M. A. Nowak, "Direct reciprocity between individuals
  that use different strategy spaces", PLoS Computational Biology 18 (2022), e1010149:
  Results, Eqs. (1)–(6), and Methods, Eqs. (9)–(16) and (21)–(24).
* W. H. Press and F. J. Dyson, "Iterated Prisoner's Dilemma contains strategies that dominate
  any evolutionary opponent", Proc. Natl. Acad. Sci. USA 109 (2012), 10409–10413, Fig. 2.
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
`(p₁, p₂)` of real vectors `pᵢ : Fin 4 → ℝ`, indexed as memory-one strategies by the outcome
of the previous round (`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, own move first); the players are
indexed by `Fin 2` (`0` for player 1) and the memory spaces by `Fin 3` (`0` for `M`, `1` for
`R`, `2` for `U`).
Player `i`'s payoff in the state `(p₁, p₂)` is `πᵢ = D(p₁, p₂, Πᵢ) / D(p₁, p₂, 1)`, with Press
and Dyson's determinant `D` (`pdDet`), `Π₁ = (b - c, -c, b, 0)` and `Π₂ = (b - c, b, -c, 0)`,
read as `0` where `D(p₁, p₂, 1) = 0` (`payoff`). For benefit `b`, cost `c`, selection strength
`β` and memory spaces `S 0` and `S 1` of the two players, `introspectionDynamics b c β S` is the
Markov kernel that, from `(p₁, p₂)`, chooses a player `i` with probability `1/2`, draws `p'`
from the uniform distribution `uniform (S i)` on its memory space (`proposal S`), and moves to
the state with `pᵢ` replaced by `p'` (`update`) with probability
`ϱ = 1 / (1 + e^{-β (π'ᵢ - πᵢ)})` (`switchProbability`), where `πᵢ` and `π'ᵢ` are player `i`'s
payoffs before and after the replacement, and otherwise stays (`acceptance`).

The memory spaces (`memorySpace`) are `M = [0, 1]⁴`, `R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}`
and `U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}`; on `M` the uniform distribution is the product
of uniform distributions on `[0, 1]`, on `R` and `U` it is the image of the uniform distribution
on `[0, 1]²` under `(x, y) ↦ (x, y, x, y)` and on `[0, 1]` under `x ↦ (x, x, x, x)`. Along a
path `ω` of states, player `i`'s time-averaged payoff over `T` steps is
`(1/T) ∑_{t = 1}^{T} πᵢ(ω t)` (`timeAverage`). For a `3 × 3` matrix `A` of time-averaged
payoffs of the memory spaces against each other, the fitness of memory-space frequencies `x` is
`f = A x` (`fitness`), and `IsMemoryDynamics A x` says that `x` solves the replicator equation
`x_k' = x_k (f_k - f̄)` for `t ≥ 0` from a point of the simplex.

Source: L. Schmid, C. Hilbe, K. Chatterjee and M. A. Nowak, "Direct reciprocity between
individuals that use different strategy spaces", PLoS Computational Biology 18 (2022),
e1010149, Results, Eqs. (5)–(6), and Methods, Eqs. (9)–(16) and (21)–(24). -/
noncomputable def introspectionDynamics (b c β : ℝ) (S : Fin 2 → Fin 3) :
    Kernel ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  acceptance b c β ∘ₖ (Kernel.id ×ₖ Kernel.const _ (proposal S))
where
  /-- **Memory spaces.** `memorySpace 0 = M = [0, 1]⁴`, the memory-one strategies;
  `memorySpace 1 = R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}`, the reactive strategies; and
  `memorySpace 2 = U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}`, the unconditional strategies.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, Eqs. (2)–(4), and Methods,
  Eqs. (10)–(12), corrected. -/
  memorySpace (k : Fin 3) : Set (Fin 4 → ℝ) :=
    ![{p | IsStrategy p}, {p | IsStrategy p ∧ IsReactive p},
      {p | IsStrategy p ∧ p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3}] k
  /-- **Uniform distributions on the memory spaces.** With `λ` the uniform distribution on
  `[0, 1]` (Lebesgue measure restricted to `[0, 1]`): `uniform 0` is the product `λ⁴` on `M`,
  `uniform 1` is the image of `λ²` under `(x, y) ↦ (x, y, x, y)`, and `uniform 2` is the image
  of `λ` under `x ↦ (x, x, x, x)`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, "Model extensions". -/
  uniform (k : Fin 3) : Measure (Fin 4 → ℝ) :=
    ![Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc 0 1),
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Set.Icc 0 1)).map
        fun y => ![y 0, y 1, y 0, y 1],
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)).map fun x => fun _ => x] k
  /-- **Proposals.** The distribution of the pair `(i, p')` of the chosen player and the
  proposed strategy: `∑ᵢ (1/2) δᵢ ⊗ uniform (S i)`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, Eq. (5). -/
  proposal (S : Fin 2 → Fin 3) : Measure (Fin 2 × (Fin 4 → ℝ)) :=
    ∑ i : Fin 2, (2⁻¹ : ℝ≥0∞) • (Measure.dirac i).prod (uniform (S i))
  /-- **Long-run payoffs.** Player `i`'s payoff in the state `x = (p₁, p₂)` is Press and
  Dyson's ratio `D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` of the determinants `pdDet`, with
  `Π₁ = (b - c, -c, b, 0)` (`payoffX`) for player 1 and `Π₂ = (b - c, b, -c, 0)` (`payoffY`)
  for player 2; it is `0` when `D(p₁, p₂, 1) = 0`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (9) and (15)–(16), with
  Eq. (16) corrected. -/
  payoff (b c : ℝ) (i : Fin 2) (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
    pdDet x.1 x.2 (![payoffX (b - c) (-c) b 0, payoffY (b - c) (-c) b 0] i) / pdDet x.1 x.2 1
  /-- **Switching probability.** `ϱ = 1 / (1 + e^{-β Δ})` for selection strength `β` and
  payoff gain `Δ = π' - π`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, Eq. (5). -/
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
  the first `T` steps, `(1/T) ∑_{t = 1}^{T} π_i(ω t)`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Results, Eq. (6). -/
  timeAverage (b c : ℝ) (i : Fin 2) (T : ℕ) (ω : ℕ → (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, payoff b c i (ω t)
  /-- **Fitness of memory spaces.** For a `3 × 3` payoff matrix `A`, with `A k l` the
  time-averaged payoff of memory space `k` against memory space `l`, and frequencies
  `x : Fin 3 → ℝ`, the fitness `f_k = ∑_l A k l x_l`, that is `f = A x`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (21)–(22). -/
  fitness (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := A *ᵥ x
  /-- **Replicator dynamics of memory spaces.** `x : ℝ → Fin 3 → ℝ` solves the replicator
  equation `x_k' = x_k (f_k - f̄)` for `t ≥ 0` with `f = fitness A`, starting on the simplex
  `x_k ≥ 0`, `∑ x_k = 1`.

  Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (23)–(24). -/
  IsMemoryDynamics (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
    MathlibExt.Biology.Dynamics.Replicator.IsSolution (fitness A) x ∧
      (∀ k, 0 ≤ x 0 k) ∧ ∑ k, x 0 k = 1

/-! ### Memory spaces and their uniform distributions -/

/-- **Nested memory spaces.** Every unconditional strategy is reactive and every reactive
strategy is memory-one: `U ⊆ R ⊆ M`, for the memory spaces `M = [0, 1]⁴`,
`R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}` and `U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}`
(`memorySpace 0`, `memorySpace 1` and `memorySpace 2`).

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
and it is carried by `memorySpace k`: the complement has measure `0`. Here `memorySpace k` is
`M = [0, 1]⁴`, `R = {p ∈ M : p_CC = p_DC, p_CD = p_DD}` or
`U = {p ∈ M : p_CC = p_CD = p_DC = p_DD}` for `k = 0, 1, 2`, and `uniform k` is the product of
uniform distributions on `[0, 1]` for `M`, and the image of the uniform distribution on `[0, 1]²`
under `(x, y) ↦ (x, y, x, y)`, or on `[0, 1]` under `x ↦ (x, x, x, x)`, for `R` and `U`.

Source: derived here. -/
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

/-- **The Press–Dyson payoff on primitive chains.** If `p₁, p₂ ∈ [0, 1]⁴` and the outcome
chain `M(p₁, p₂)` (`markovMatrix`) is primitive, then for its stationary distribution `v`
(`IsStationary`: `v M(p₁, p₂) = v`, `v ≥ 0`, `∑ v = 1`) the ratio
`D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` that is player `i`'s payoff (`payoff`) equals `v · Π_i`, with
`Π₁ = (b - c, -c, b, 0)` and `Π₂ = (b - c, b, -c, 0)`.

Source: Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (13)–(16), with the second
row of the determinant (16) corrected to begin with `p_CD q_DC`. -/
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

private theorem measurable_switch (b c β : ℝ) :
    Measurable fun a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 2 × (Fin 4 → ℝ)) =>
      introspectionDynamics.switchProbability β
        (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
          introspectionDynamics.payoff b c a.2.1 a.1) := by
  have hΔ := (measurable_payoff b c (measurable_fst.comp measurable_snd) measurable_update).sub
    (measurable_payoff b c (measurable_fst.comp measurable_snd) measurable_fst)
  have hβΔ := (measurable_const (a := β)).mul hΔ
  have h := continuous_sigmoid.measurable.comp hβΔ
  exact h

private theorem switchProbability_mem (β Δ : ℝ) :
    0 ≤ introspectionDynamics.switchProbability β Δ ∧
      introspectionDynamics.switchProbability β Δ ≤ 1 :=
  ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

/- The acceptance law at `a = (x, (i, p'))`: `ϱ δ_{update x (i, p')} + (1 - ϱ) δ_x`. -/
private theorem acceptance_apply (b c β : ℝ)
    (a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin 2 × (Fin 4 → ℝ))) :
    introspectionDynamics.acceptance b c β a =
      (Measure.dirac (introspectionDynamics.update a.1 a.2)).withDensity (fun _ =>
          ENNReal.ofReal (introspectionDynamics.switchProbability β
            (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
              introspectionDynamics.payoff b c a.2.1 a.1))) +
        (Measure.dirac a.1).withDensity (fun _ =>
          ENNReal.ofReal (1 - introspectionDynamics.switchProbability β
            (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
              introspectionDynamics.payoff b c a.2.1 a.1))) := by
  have hρm := measurable_switch b c β
  have hm1 : Measurable (Function.uncurry fun (a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin 2 × (Fin 4 → ℝ))) (_ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) =>
      ENNReal.ofReal (introspectionDynamics.switchProbability β
        (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
          introspectionDynamics.payoff b c a.2.1 a.1))) :=
    (ENNReal.measurable_ofReal.comp hρm).comp measurable_fst
  have hm2 : Measurable (Function.uncurry fun (a : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin 2 × (Fin 4 → ℝ))) (_ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) =>
      ENNReal.ofReal (1 - introspectionDynamics.switchProbability β
        (introspectionDynamics.payoff b c a.2.1 (introspectionDynamics.update a.1 a.2) -
          introspectionDynamics.payoff b c a.2.1 a.1))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub hρm)).comp measurable_fst
  rw [introspectionDynamics.acceptance, add_apply, Kernel.withDensity_apply _ hm1,
    Kernel.withDensity_apply _ hm2, Kernel.deterministic_apply, Kernel.deterministic_apply]
  rfl

private theorem isMarkovKernel_acceptance (b c β : ℝ) :
    IsMarkovKernel (introspectionDynamics.acceptance b c β) := by
  refine ⟨fun a => ⟨?_⟩⟩
  rw [acceptance_apply, add_apply, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_univ,
    lintegral_const, lintegral_const, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (switchProbability_mem _ _).1
      (sub_nonneg.2 (switchProbability_mem _ _).2), add_sub_cancel, ENNReal.ofReal_one]

private theorem isProbabilityMeasure_proposal (S : Fin 2 → Fin 3) :
    IsProbabilityMeasure (introspectionDynamics.proposal S) := by
  have h₀ : IsProbabilityMeasure (introspectionDynamics.uniform (S 0)) :=
    (uniform_memorySpace (S 0)).1
  have h₁ : IsProbabilityMeasure (introspectionDynamics.uniform (S 1)) :=
    (uniform_memorySpace (S 1)).1
  constructor
  simp only [introspectionDynamics.proposal, Fin.sum_univ_two, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one,
    ENNReal.inv_two_add_inv_two]

/-- **Introspection dynamics is a Markov kernel.** For every benefit `b`, cost `c`, selection
strength `β` and pair `S` of memory spaces, `introspectionDynamics b c β S` assigns a
probability measure to every state.

Source: derived here. -/
theorem isMarkovKernel_introspectionDynamics (b c β : ℝ) (S : Fin 2 → Fin 3) :
    IsMarkovKernel (introspectionDynamics b c β S) := by
  have := isProbabilityMeasure_proposal S
  have := isMarkovKernel_acceptance b c β
  unfold introspectionDynamics
  infer_instance

private theorem measurableSet_memorySpace (k : Fin 3) :
    MeasurableSet (introspectionDynamics.memorySpace k) := by
  fin_cases k
  · exact measurableSet_isStrategy
  · exact measurableSet_isStrategy.inter ((measurableSet_eq_fun (measurable_pi_apply 0)
      (measurable_pi_apply 2)).inter (measurableSet_eq_fun (measurable_pi_apply 1)
      (measurable_pi_apply 3)))
  · exact measurableSet_isStrategy.inter ((measurableSet_eq_fun (measurable_pi_apply 0)
      (measurable_pi_apply 1)).inter ((measurableSet_eq_fun (measurable_pi_apply 1)
      (measurable_pi_apply 2)).inter (measurableSet_eq_fun (measurable_pi_apply 2)
      (measurable_pi_apply 3))))

/- Proposals outside the proposing player's memory space have probability zero. -/
private theorem proposal_bad (S : Fin 2 → Fin 3) :
    introspectionDynamics.proposal S
      {y | y.2 ∉ introspectionDynamics.memorySpace (S y.1)} = 0 := by
  have hset : {y : Fin 2 × (Fin 4 → ℝ) | y.2 ∉ introspectionDynamics.memorySpace (S y.1)} =
      Prod.fst ⁻¹' {0} ∩ Prod.snd ⁻¹' (introspectionDynamics.memorySpace (S 0))ᶜ ∪
        Prod.fst ⁻¹' {1} ∩ Prod.snd ⁻¹' (introspectionDynamics.memorySpace (S 1))ᶜ := by
    ext ⟨i, q⟩
    fin_cases i <;> simp
  have hB : MeasurableSet
      {y : Fin 2 × (Fin 4 → ℝ) | y.2 ∉ introspectionDynamics.memorySpace (S y.1)} := by
    rw [hset]
    exact ((measurable_fst (measurableSet_singleton 0)).inter
      (measurable_snd (measurableSet_memorySpace (S 0)).compl)).union
      ((measurable_fst (measurableSet_singleton 1)).inter
      (measurable_snd (measurableSet_memorySpace (S 1)).compl))
  have hi : ∀ i : Fin 2, ((Measure.dirac i).prod (introspectionDynamics.uniform (S i)))
      {y : Fin 2 × (Fin 4 → ℝ) | y.2 ∉ introspectionDynamics.memorySpace (S y.1)} = 0 := by
    intro i
    have := (uniform_memorySpace (S i)).1
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB]
    exact (uniform_memorySpace (S i)).2
  simp only [introspectionDynamics.proposal, Fin.sum_univ_two, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hi, smul_zero, add_zero]

/- **The step stays in the memory spaces.** From a state `(p₁, p₂)` with `p₁` in the memory
space `S 0` and `p₂` in `S 1`, the step moves to a state outside `S 0 × S 1` with probability
zero. -/
theorem introspectionDynamics_memorySpace_compl (b c β : ℝ) (S : Fin 2 → Fin 3)
    {x : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hx₁ : x.1 ∈ introspectionDynamics.memorySpace (S 0))
    (hx₂ : x.2 ∈ introspectionDynamics.memorySpace (S 1)) :
    introspectionDynamics b c β S x
      (introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1))ᶜ =
        0 := by
  have hA : MeasurableSet
      (introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1))ᶜ :=
    ((measurableSet_memorySpace (S 0)).prod (measurableSet_memorySpace (S 1))).compl
  have := isProbabilityMeasure_proposal S
  have hgood : ∀ y : Fin 2 × (Fin 4 → ℝ),
      y ∉ {y : Fin 2 × (Fin 4 → ℝ) | y.2 ∉ introspectionDynamics.memorySpace (S y.1)} →
      introspectionDynamics.acceptance b c β (x, y)
        (introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1))ᶜ =
          0 := by
    rintro ⟨i, q⟩ hy
    simp only [Set.mem_ofPred_eq, not_not] at hy
    have hupd : introspectionDynamics.update x (i, q) ∈
        introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1) := by
      fin_cases i
      · exact ⟨hy, hx₂⟩
      · exact ⟨hx₁, hy⟩
    rw [acceptance_apply, add_apply]
    have h1 : (Measure.dirac (introspectionDynamics.update x (i, q)))
        (introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1))ᶜ =
          0 := by
      rw [Measure.dirac_apply' _ hA]
      exact Set.indicator_of_notMem (by simpa using hupd) _
    have h2 : (Measure.dirac x)
        (introspectionDynamics.memorySpace (S 0) ×ˢ introspectionDynamics.memorySpace (S 1))ᶜ =
          0 := by
      rw [Measure.dirac_apply' _ hA]
      exact Set.indicator_of_notMem (by simpa using And.intro hx₁ hx₂) _
    rw [withDensity_absolutelyContinuous _ _ h1, withDensity_absolutelyContinuous _ _ h2,
      add_zero]
  rw [introspectionDynamics, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    lintegral_map (Kernel.measurable_coe _ hA) measurable_prodMk_left]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  exact (measure_eq_zero_iff_ae_notMem.1 (proposal_bad S)).mono fun y hy => hgood y hy

end Domains.Biology.Ecology.IntrospectionDynamics
