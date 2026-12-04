/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Evolutionary fitness as a ranking order of strategies

Strategies range over a space `V` with a σ-algebra, and the presence of a set `A` of strategies at
time `t` is `μ t A`, for a family `μ : ι → Measure V` indexed by a preordered time type `ι` (such
as `ℝ`); limits are taken as `t → ∞`, along `atTop`. Following Kuzenkov and Morozov, a set `A` is
*selected* when the presence of its complement tends to `0` while its own does not; `A` is
*better* than `B` when `μ t B / μ t A → 0`; `A` is *strongly better* than `B` when `A` and every
measurable subset of `A` with nonzero presence at some time are better than `B`; for a topology
on `V`, a strategy `v` is better than `w` when some measurable neighbourhood of `v` is strongly
better than some measurable neighbourhood of `w`; and `J : V → ℝ` is an evolutionary fitness when
`J w < J v` implies that `v` is better than `w`.

## Main definitions

* `IsSelected`, `Better`, `StronglyBetter`: selection and the two ranking orders of sets.
* `StrategyBetter`: the ranking order of strategies.
* `IsEvolutionaryFitness`: an evolutionary fitness.

## Main results

* `Better.trans`, `StronglyBetter.trans`: both ranking orders of sets are transitive.
* `isStrictOrder_better`, `isStrictOrder_stronglyBetter`: for finite presence measures, both are
  strict partial orders on the sets whose presence is not eventually zero.
* `StrategyBetter.exists_nhds_tendsto_zero`: if the total presence is bounded by a constant and
  `v` is better than `w`, the presence of some measurable neighbourhood of `w` tends to `0`.
* `IsEvolutionaryFitness.exists_nhds_tendsto_zero`: if the total presence is bounded by a
  constant, every strategy that is not a global maximiser of an evolutionary fitness has a
  measurable neighbourhood whose presence tends to `0`.
* `IsEvolutionaryFitness.tendsto_measure_zero`: if moreover `V` is compact, the presence of every
  set whose closure contains no global maximiser of the fitness tends to `0`.
* `strategyBetter_of_density_ratio`: on a space whose open sets are measurable, for presences
  `μ t = μstar.withDensity (η t)`, if the ratio `η t w' / η t v'` tends to `0` uniformly for `v'`
  in a measurable neighbourhood `Ov` of `v` with `μstar Ov ≠ 0` and `w'` in a neighbourhood of
  `w`, and `μstar` is finite on some neighbourhood of `w`, then `v` is better than `w`.

## Implementation notes

Presences are Mathlib measures, valued in `ℝ≥0∞`, and quotients are taken in `ℝ≥0∞`: `a / 0 = ∞`
for `a ≠ 0`, `0 / 0 = 0` and `a / ∞ = 0`. With these conventions `A` is better than `B` exactly
when, for every `ε > 0`, eventually `μ t B ≤ ε * μ t A` (`better_iff_eventually_le`). With the
real-valued convention `x / 0 = 0` instead, the empty set would be better than every set, and
transitivity would fail through the empty set whenever the total presence is not eventually zero.

The source's Definition 3 asks that `A` itself be better than `B`, as `StronglyBetter` does.
Without that clause the empty set, whose subsets all have zero presence, would be strongly better
than every set, and the relation would not be transitive. A set whose presence is eventually zero
is better than itself, so the strict orders live on the sets whose presence is not eventually zero
(`better_and_better_iff`).

The source's Definition 4 assumes that every neighbourhood of the two strategies compared has
nonzero presence. Here such assumptions are hypotheses of the results that need them:
`StrategyBetter.trans` asks it of the middle strategy, and `StrategyBetter.asymm` asks in addition
that the presence of no measurable neighbourhood of one of the two strategies be eventually zero.
The density criterion needs `μstar Ov ≠ 0`: the densities are tested pointwise, and on a
`μstar`-null neighbourhood they say nothing about the presence. It also needs `μstar` finite on
some neighbourhood of `w`: the source's proof bounds the quotient of presences by `ε α / γ` with
`α = μstar (O(w))`, which tends to `0` with `ε` only for finite `α`. `isSelected_compl` records the
selection that the variational principle gives when the total presence does not tend to `0`.

The other public lemmas, `Better.mono`, `better_of_eventually_eq_zero`, `StronglyBetter.better`,
`StronglyBetter.mono_right`, `stronglyBetter_and_stronglyBetter_iff` and `Better.tendsto_zero`,
support these proofs.

## References

* O. Kuzenkov and A. Morozov, "Towards the construction of a mathematically rigorous framework
  for the modelling of evolutionary fitness", Bulletin of Mathematical Biology 81 (2019),
  4675–4700, Sect. 2.1–2.2 and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Ecology.EvolutionaryFitnessRanking

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {V ι : Type*} [MeasurableSpace V] [Preorder ι]

/-! ### Selection and the ranking orders of sets -/

/-- **Selection of a set of strategies.** For a family `μ : ι → Measure V` of presence measures
indexed by time, the set `A` is selected when the presence `μ t Aᶜ` of its complement tends to
`0` as `t → ∞`, along `atTop`, while the presence `μ t A` does not tend to `0`. Presences are
`ℝ≥0∞`-valued and both limits are taken in `ℝ≥0∞`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Definition 1, whose
condition `lim μ(t)(A) ≠ 0` is read as `μ t A` not tending to `0`. -/
def IsSelected (μ : ι → Measure V) (A : Set V) : Prop :=
  Tendsto (fun t ↦ μ t Aᶜ) atTop (𝓝 0) ∧ ¬Tendsto (fun t ↦ μ t A) atTop (𝓝 0)

/-- **Ranking order of sets of strategies.** For a family `μ : ι → Measure V` of presence measures
indexed by time, the set `A` is better than the set `B` when `μ t B / μ t A → 0` as `t → ∞`,
along `atTop`. Presences are `ℝ≥0∞`-valued, and the quotient and the limit are taken in `ℝ≥0∞`,
where `a / 0 = ∞` for `a ≠ 0`, `0 / 0 = 0` and `a / ∞ = 0`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Definition 2, whose
limit of a real quotient presupposes `μ t A ≠ 0` for large `t`; the values at a zero denominator
are a convention of this formalization. -/
def Better (μ : ι → Measure V) (A B : Set V) : Prop :=
  Tendsto (fun t ↦ μ t B / μ t A) atTop (𝓝 0)

/-- **Strong ranking order of sets of strategies.** For a family `μ : ι → Measure V` of presence
measures, the set `A` is strongly better than the set `B` when `A` is better than `B` and so is
every measurable subset `A'` of `A` whose presence `μ t A'` is nonzero at some time `t`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Definition 3, whose
`μ`-nonzero subsets are read as measurable subsets with nonzero presence at some time. -/
def StronglyBetter (μ : ι → Measure V) (A B : Set V) : Prop :=
  Better μ A B ∧ ∀ A' ⊆ A, MeasurableSet A' → (∃ t, μ t A' ≠ 0) → Better μ A' B

variable {μ : ι → Measure V}

-- Being better is eventual domination: for every `ε > 0`, eventually `μ t B ≤ ε * μ t A`.
theorem better_iff_eventually_le {A B : Set V} :
    Better μ A B ↔ ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in atTop, μ t B ≤ ε * μ t A := by
  rw [Better, ENNReal.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h ε (by exact_mod_cast hε)] with t ht
    exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top)
      (Or.inr (by exact_mod_cast hε.ne'))).1 ht
  · rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact Eventually.of_forall fun _ ↦ le_top
    · lift ε to ℝ≥0 using hεtop
      filter_upwards [h ε (by exact_mod_cast hε)] with t ht
      exact ENNReal.div_le_of_le_mul ht

/-- **Transitivity of the ranking order of sets.** For a family `μ : ι → Measure V` of presence
measures, if `A` is better than `B` and `B` is better than `D`, then `A` is better than `D`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
paragraph after Definition 2. -/
theorem Better.trans {A B D : Set V} (hAB : Better μ A B) (hBD : Better μ B D) :
    Better μ A D := by
  rw [better_iff_eventually_le] at *
  intro ε hε
  filter_upwards [hAB 1 one_pos, hBD ε hε] with t h₁ h₂
  rw [ENNReal.coe_one, one_mul] at h₁
  exact h₂.trans (mul_le_mul_right h₁ _)

-- Being better is monotone: a larger first set and a smaller second set keep it.
theorem Better.mono {A A' B B' : Set V} (h : Better μ A B) (hA : A ⊆ A') (hB : B' ⊆ B) :
    Better μ A' B' := by
  rw [better_iff_eventually_le] at *
  intro ε hε
  filter_upwards [h ε hε] with t ht
  exact (measure_mono hB).trans (ht.trans (mul_le_mul_right (measure_mono hA) _))

-- Every set is better than a set whose presence is eventually zero.
theorem better_of_eventually_eq_zero {A B : Set V} (h : ∀ᶠ t in atTop, μ t B = 0) :
    Better μ A B :=
  better_iff_eventually_le.2 fun _ _ ↦ by
    filter_upwards [h] with t ht
    simp [ht]

-- `x ≤ c * x` with `c < 1` and `x ≠ ∞` forces `x = 0`.
private lemma eq_zero_of_le_mul_self {x : ℝ≥0∞} {c : ℝ≥0} (hx : x ≠ ∞) (hc : c < 1)
    (h : x ≤ c * x) : x = 0 := by
  lift x to ℝ≥0 using hx
  norm_cast at h ⊢
  by_contra h0
  exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hc).not_ge h

-- For finite presence measures, `A` and `B` are each better than the other exactly when both
-- presences are eventually zero.
theorem better_and_better_iff [∀ t, IsFiniteMeasure (μ t)] {A B : Set V} :
    Better μ A B ∧ Better μ B A ↔ ∀ᶠ t in atTop, μ t A = 0 ∧ μ t B = 0 := by
  refine ⟨fun ⟨hAB, hBA⟩ ↦ ?_, fun h ↦
    ⟨better_of_eventually_eq_zero (h.mono fun _ ht ↦ ht.2),
      better_of_eventually_eq_zero (h.mono fun _ ht ↦ ht.1)⟩⟩
  rw [better_iff_eventually_le] at hAB hBA
  filter_upwards [hAB 2⁻¹ (by positivity), hBA 2⁻¹ (by positivity)] with t h₁ h₂
  have hA : μ t A = 0 := by
    refine eq_zero_of_le_mul_self (measure_ne_top _ _) (c := 2⁻¹ * 2⁻¹) (by norm_num) ?_
    calc μ t A ≤ (2⁻¹ : ℝ≥0) * μ t B := h₂
      _ ≤ (2⁻¹ : ℝ≥0) * ((2⁻¹ : ℝ≥0) * μ t A) := mul_le_mul_right h₁ _
      _ = ((2⁻¹ * 2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ t A := by rw [← mul_assoc, ENNReal.coe_mul]
  refine ⟨hA, ?_⟩
  simpa [hA] using h₁

/-- **The ranking order of sets is a strict partial order.** For a family `μ : ι → Measure V` of
finite presence measures, being better is irreflexive and transitive on the sets `A` whose
presence is not eventually zero, that is, with `μ t A ≠ 0` frequently along `atTop`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
paragraph after Definition 2, which states that `A ≻ B` and `B ≻ A` cannot both hold; the
restriction to sets whose presence is not eventually zero is derived here, as the empty set is
better than itself. -/
theorem isStrictOrder_better [∀ t, IsFiniteMeasure (μ t)] :
    IsStrictOrder {A : Set V // ∃ᶠ t in atTop, μ t A ≠ 0} fun A B ↦ Better μ A B where
  irrefl A h := by
    obtain ⟨t, ht, ht'⟩ := (A.2.and_eventually (better_and_better_iff.1 ⟨h, h⟩)).exists
    exact ht ht'.1
  trans _ _ _ := Better.trans

-- A set strongly better than another is better than it.
theorem StronglyBetter.better {A B : Set V} (h : StronglyBetter μ A B) : Better μ A B := h.1

/-- **Transitivity of the strong ranking order of sets.** For a family `μ : ι → Measure V` of
presence measures, if `A` is strongly better than `B` and `B` is strongly better than `D`, then
`A` is strongly better than `D`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
paragraph after Definition 3, which states it. -/
theorem StronglyBetter.trans {A B D : Set V} (hAB : StronglyBetter μ A B)
    (hBD : StronglyBetter μ B D) : StronglyBetter μ A D :=
  ⟨hAB.1.trans hBD.1, fun A' hA' hm hpos ↦ (hAB.2 A' hA' hm hpos).trans hBD.1⟩

-- Being strongly better is kept when the second set shrinks.
theorem StronglyBetter.mono_right {A B B' : Set V} (h : StronglyBetter μ A B) (hB : B' ⊆ B) :
    StronglyBetter μ A B' :=
  ⟨h.1.mono subset_rfl hB, fun A' hA' hm hpos ↦ (h.2 A' hA' hm hpos).mono subset_rfl hB⟩

-- For finite presence measures, `A` and `B` are each strongly better than the other exactly
-- when both presences are eventually zero.
theorem stronglyBetter_and_stronglyBetter_iff [∀ t, IsFiniteMeasure (μ t)] {A B : Set V} :
    StronglyBetter μ A B ∧ StronglyBetter μ B A ↔ ∀ᶠ t in atTop, μ t A = 0 ∧ μ t B = 0 := by
  refine ⟨fun h ↦ better_and_better_iff.1 ⟨h.1.better, h.2.better⟩, fun h ↦ ?_⟩
  have hA : ∀ᶠ t in atTop, μ t A = 0 := h.mono fun _ ht ↦ ht.1
  have hB : ∀ᶠ t in atTop, μ t B = 0 := h.mono fun _ ht ↦ ht.2
  exact ⟨⟨better_of_eventually_eq_zero hB, fun _ _ _ _ ↦ better_of_eventually_eq_zero hB⟩,
    ⟨better_of_eventually_eq_zero hA, fun _ _ _ _ ↦ better_of_eventually_eq_zero hA⟩⟩

/-- **The strong ranking order of sets is a strict partial order.** For a family
`μ : ι → Measure V` of finite presence measures, being strongly better is irreflexive and
transitive on the sets `A` whose presence is not eventually zero, that is, with `μ t A ≠ 0`
frequently along `atTop`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
paragraph after Definition 3, which states transitivity and antisymmetry; the restriction to sets
whose presence is not eventually zero is derived here, as the empty set is strongly better than
itself. -/
theorem isStrictOrder_stronglyBetter [∀ t, IsFiniteMeasure (μ t)] :
    IsStrictOrder {A : Set V // ∃ᶠ t in atTop, μ t A ≠ 0} fun A B ↦ StronglyBetter μ A B where
  irrefl A h := by
    obtain ⟨t, ht, ht'⟩ :=
      (A.2.and_eventually (stronglyBetter_and_stronglyBetter_iff.1 ⟨h, h⟩)).exists
    exact ht ht'.1
  trans _ _ _ := StronglyBetter.trans

-- If `f t ≤ ε * C` eventually for every `ε > 0`, with `C ≠ ∞`, then `f t → 0`.
private lemma tendsto_zero_of_eventually_le_mul {f : ι → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in atTop, f t ≤ ε * C) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨ε, hε, hεC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hδ.ne'
  filter_upwards [h ε hε] with t ht
  exact ht.trans hεC.le

-- If `A` is better than `B` and the presence of `A` is bounded by a constant, the presence of
-- `B` tends to `0`.
theorem Better.tendsto_zero {A B : Set V} {c : ℝ≥0} (hA : ∀ t, μ t A ≤ c) (h : Better μ A B) :
    Tendsto (fun t ↦ μ t B) atTop (𝓝 0) :=
  tendsto_zero_of_eventually_le_mul ENNReal.coe_ne_top fun ε hε ↦ by
    filter_upwards [better_iff_eventually_le.1 h ε hε] with t ht
    exact ht.trans (mul_le_mul_right (hA t) _)

-- If the presence of `A` tends to `0` and the total presence does not, the complement of `A` is
-- selected.
theorem isSelected_compl {A : Set V} (hA : Tendsto (fun t ↦ μ t A) atTop (𝓝 0))
    (hV : ¬Tendsto (fun t ↦ μ t univ) atTop (𝓝 0)) : IsSelected μ Aᶜ := by
  refine ⟨by simpa using hA, fun hAc ↦ hV ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hA.add hAc) (fun _ ↦ zero_le) fun t ↦ ?_
  calc μ t univ = μ t (A ∪ Aᶜ) := by rw [union_compl_self]
    _ ≤ μ t A + μ t Aᶜ := measure_union_le _ _

/-! ### The ranking order of strategies and evolutionary fitness -/

variable [TopologicalSpace V]

/-- **Ranking order of strategies.** For a family `μ : ι → Measure V` of presence measures on a
topological space `V` of strategies, the strategy `v` is better than the strategy `w` when some
measurable neighbourhood `Ov` of `v` is strongly better than some measurable neighbourhood `Ow`
of `w`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Definition 4, whose
standing assumption that every neighbourhood of `v` and of `w` is `μ`-nonzero is not part of
this definition. -/
def StrategyBetter (μ : ι → Measure V) (v w : V) : Prop :=
  ∃ Ov ∈ 𝓝 v, ∃ Ow ∈ 𝓝 w, MeasurableSet Ov ∧ MeasurableSet Ow ∧ StronglyBetter μ Ov Ow

/-- **Evolutionary fitness.** For a family `μ : ι → Measure V` of presence measures on a
topological space `V` of strategies, a function `J : V → ℝ` is an evolutionary fitness when, for
all strategies `v` and `w`, `J w < J v` implies that `v` is better than `w`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Definition 5. -/
def IsEvolutionaryFitness (μ : ι → Measure V) (J : V → ℝ) : Prop :=
  ∀ v w, J w < J v → StrategyBetter μ v w

-- The ranking order of strategies is transitive through a strategy `w` every measurable
-- neighbourhood of which has nonzero presence at some time.
theorem StrategyBetter.trans {v w u : V} (hw : ∀ O ∈ 𝓝 w, MeasurableSet O → ∃ t, μ t O ≠ 0)
    (hvw : StrategyBetter μ v w) (hwu : StrategyBetter μ w u) : StrategyBetter μ v u := by
  obtain ⟨Ov, hOv, W₁, hW₁, hOvm, hW₁m, h₁⟩ := hvw
  obtain ⟨W₂, hW₂, Ou, hOu, hW₂m, hOum, h₂⟩ := hwu
  have hWm : MeasurableSet (W₁ ∩ W₂) := hW₁m.inter hW₂m
  have hW : StronglyBetter μ (W₁ ∩ W₂) Ou :=
    ⟨h₂.2 _ inter_subset_right hWm (hw _ (inter_mem hW₁ hW₂) hWm),
      fun A' hA' hm hpos ↦ h₂.2 A' (hA'.trans inter_subset_right) hm hpos⟩
  exact ⟨Ov, hOv, Ou, hOu, hOvm, hOum, (h₁.mono_right inter_subset_left).trans hW⟩

-- For finite presence measures, the ranking order of strategies is asymmetric at strategies `v`
-- and `w` such that every measurable neighbourhood of `v` has presence not eventually zero and
-- every measurable neighbourhood of `w` has nonzero presence at some time.
theorem StrategyBetter.asymm [∀ t, IsFiniteMeasure (μ t)] {v w : V}
    (hv : ∀ O ∈ 𝓝 v, MeasurableSet O → ∃ᶠ t in atTop, μ t O ≠ 0)
    (hw : ∀ O ∈ 𝓝 w, MeasurableSet O → ∃ t, μ t O ≠ 0) (hvw : StrategyBetter μ v w) :
    ¬StrategyBetter μ w v := by
  rintro ⟨W₂, hW₂, O₂, hO₂, hW₂m, hO₂m, h₂⟩
  obtain ⟨O₁, hO₁, W₁, hW₁, hO₁m, hW₁m, h₁⟩ := hvw
  have hA : O₁ ∩ O₂ ∈ 𝓝 v := inter_mem hO₁ hO₂
  have hAm : MeasurableSet (O₁ ∩ O₂) := hO₁m.inter hO₂m
  have hBm : MeasurableSet (W₁ ∩ W₂) := hW₁m.inter hW₂m
  have hAB : Better μ (O₁ ∩ O₂) (W₁ ∩ W₂) :=
    (h₁.2 _ inter_subset_left hAm (hv _ hA hAm).exists).mono subset_rfl inter_subset_left
  have hBA : Better μ (W₁ ∩ W₂) (O₁ ∩ O₂) :=
    (h₂.2 _ inter_subset_right hBm (hw _ (inter_mem hW₁ hW₂) hBm)).mono subset_rfl
      inter_subset_right
  obtain ⟨t, ht, ht'⟩ :=
    ((hv _ hA hAm).and_eventually (better_and_better_iff.1 ⟨hAB, hBA⟩)).exists
  exact ht ht'.1

/-- **A worse strategy loses a neighbourhood.** Let `μ : ι → Measure V` be a family of presence
measures with `μ t univ ≤ c` for every time `t` and a constant `c : ℝ≥0`. If the strategy `v` is
better than `w`, then some measurable neighbourhood `O` of `w` has presence `μ t O → 0` as
`t → ∞`, along `atTop`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
paragraph after Definition 4, with the bound of the paragraph after Definition 2. -/
theorem StrategyBetter.exists_nhds_tendsto_zero {v w : V} {c : ℝ≥0} (hμc : ∀ t, μ t univ ≤ c)
    (h : StrategyBetter μ v w) :
    ∃ O ∈ 𝓝 w, MeasurableSet O ∧ Tendsto (fun t ↦ μ t O) atTop (𝓝 0) := by
  obtain ⟨Ov, -, Ow, hOw, -, hOwm, hSB⟩ := h
  exact ⟨Ow, hOw, hOwm,
    hSB.better.tendsto_zero fun t ↦ (measure_mono (subset_univ _)).trans (hμc t)⟩

/-- **Only global maximisers of an evolutionary fitness survive.** Let `J : V → ℝ` be an
evolutionary fitness for a family `μ : ι → Measure V` of presence measures with `μ t univ ≤ c` for
every time `t` and a constant `c : ℝ≥0`. Every strategy `w` that is not a global maximiser of `J`
has a measurable neighbourhood `O` whose presence `μ t O` tends to `0` as `t → ∞`, along `atTop`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
remarks after Definition 5; the form for neighbourhoods is derived here from the paragraph after
Definition 4. -/
theorem IsEvolutionaryFitness.exists_nhds_tendsto_zero {J : V → ℝ} {c : ℝ≥0}
    (hJ : IsEvolutionaryFitness μ J) (hμc : ∀ t, μ t univ ≤ c) {w : V}
    (hw : ¬IsMaxOn J univ w) :
    ∃ O ∈ 𝓝 w, MeasurableSet O ∧ Tendsto (fun t ↦ μ t O) atTop (𝓝 0) := by
  rw [isMaxOn_univ_iff] at hw
  simp only [not_forall, not_le] at hw
  obtain ⟨v, hv⟩ := hw
  exact (hJ v w hv).exists_nhds_tendsto_zero hμc

/-- **Variational principle of selection.** Let `V` be compact and `J : V → ℝ` an evolutionary
fitness for a family `μ : ι → Measure V` of presence measures with `μ t univ ≤ c` for every time
`t` and a constant `c : ℝ≥0`. If the closure of a set `A` contains no global maximiser of `J`, then
`μ t A → 0` as `t → ∞`, along `atTop`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Sect. 2.1, the
second remark after Definition 5. -/
theorem IsEvolutionaryFitness.tendsto_measure_zero [CompactSpace V] {J : V → ℝ} {c : ℝ≥0}
    (hJ : IsEvolutionaryFitness μ J) (hμc : ∀ t, μ t univ ≤ c) {A : Set V}
    (hA : ∀ x ∈ closure A, ¬IsMaxOn J univ x) : Tendsto (fun t ↦ μ t A) atTop (𝓝 0) := by
  choose! O hO _hOm hOt using fun x (hx : x ∈ closure A) ↦ hJ.exists_nhds_tendsto_zero hμc (hA x hx)
  obtain ⟨s, hs, hcover⟩ := isClosed_closure.isCompact.elim_nhds_subcover O hO
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s fun x hx ↦ hOt x (hs x hx)) (fun _ ↦ zero_le)
    fun t ↦ ?_
  calc μ t A ≤ μ t (⋃ x ∈ s, O x) := measure_mono (subset_closure.trans hcover)
    _ ≤ ∑ x ∈ s, μ t (O x) := measure_biUnion_finset_le s O

/-! ### The density criterion -/

variable [OpensMeasurableSpace V]

/-- **Density-ratio criterion for the ranking of strategies.** Let `μ t = μstar.withDensity (η t)`
for a fixed measure `μstar` on a topological space `V` of strategies whose open sets are
measurable, and densities `η t : V → ℝ≥0∞`. Let `Ov` be a measurable neighbourhood of `v` with
`μstar Ov ≠ 0` and `Ow` a neighbourhood of `w`, and let `μstar` be finite on some neighbourhood of
`w`. If `η t w' / η t v'` tends to `0` as `t → ∞` uniformly in `v' ∈ Ov` and `w' ∈ Ow` (for every
`ε > 0`, eventually along `atTop` `η t w' / η t v' < ε` for all such `v'` and `w'`, the quotient
taken in `ℝ≥0∞`, where `a / 0 = ∞` for `a ≠ 0`, `0 / 0 = 0` and `a / ∞ = 0`), then the strategy
`v` is better than `w`.

Source: O. Kuzenkov and A. Morozov, Bull. Math. Biol. 81 (2019), 4675–4700, Theorem 1 and its
proof in Appendix A, which gets `μstar Ov ≠ 0` from the standing assumption of Definition 4 and
treats `μstar (O(w))` as a finite positive number. -/
theorem strategyBetter_of_density_ratio {μstar : Measure V} {η : ι → V → ℝ≥0∞}
    (hμ : ∀ t, μ t = μstar.withDensity (η t)) {v w : V} {Ov Ow : Set V} (hOv : Ov ∈ 𝓝 v)
    (hOvm : MeasurableSet Ov) (hOw : Ow ∈ 𝓝 w) (hv : μstar Ov ≠ 0)
    (hw : μstar.FiniteAtFilter (𝓝 w))
    (hη : ∀ ε > 0, ∀ᶠ t in atTop, ∀ v' ∈ Ov, ∀ w' ∈ Ow, η t w' / η t v' < ε) :
    StrategyBetter μ v w := by
  obtain ⟨s, hs, hsfin⟩ := hw
  set W := interior (Ow ∩ s)
  have hWn : W ∈ 𝓝 w := interior_mem_nhds.2 (inter_mem hOw hs)
  have hWm : MeasurableSet W := isOpen_interior.measurableSet
  have hWOw : W ⊆ Ow := interior_subset.trans inter_subset_left
  have hWfin : μstar W ≠ ∞ :=
    ((measure_mono (interior_subset.trans inter_subset_right)).trans_lt hsfin).ne
  -- every measurable `A ⊆ Ov` with `μstar A ≠ 0` is better than `W`
  have key : ∀ A ⊆ Ov, MeasurableSet A → μstar A ≠ 0 → Better μ A W := by
    intro A hAOv hAm hA0
    refine tendsto_zero_of_eventually_le_mul (C := μstar W / μstar A)
      (ENNReal.div_ne_top hWfin hA0) fun ε hε ↦ ?_
    filter_upwards [hη ε (by exact_mod_cast hε)] with t ht
    have hεα : (ε : ℝ≥0∞) * μstar W ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWfin
    -- the presence of `W` is at most `ε * μstar W * η t v'` for every `v' ∈ Ov`
    have hpt : ∀ v' ∈ Ov, μ t W ≤ ε * μstar W * η t v' := by
      intro v' hv'
      calc μ t W = ∫⁻ w' in W, η t w' ∂μstar := by rw [hμ t, withDensity_apply _ hWm]
        _ ≤ ∫⁻ _ in W, ε * η t v' ∂μstar := setLIntegral_mono' hWm fun w' hw' ↦
          (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top)
            (Or.inr (by exact_mod_cast hε.ne'))).1 (ht v' hv' w' (hWOw hw')).le
        _ = ε * μstar W * η t v' := by rw [setLIntegral_const]; ring
    -- integrating over `A` gives `μ t W * μstar A ≤ ε * μstar W * μ t A`
    have hint : μ t W * μstar A ≤ ε * μstar W * μ t A := by
      calc μ t W * μstar A = ∫⁻ _ in A, μ t W ∂μstar := by rw [setLIntegral_const]
        _ ≤ ∫⁻ v' in A, ε * μstar W * η t v' ∂μstar :=
          setLIntegral_mono' hAm fun v' hv' ↦ hpt v' (hAOv hv')
        _ = ε * μstar W * μ t A := by
          rw [lintegral_const_mul' _ _ hεα, hμ t, withDensity_apply _ hAm]
    rcases eq_or_ne (μ t A) ∞ with hAtop | hAtop
    · simp [hAtop]
    have hle : μ t W ≤ ε * μstar W * μ t A / μstar A :=
      (ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inr (ENNReal.mul_ne_top hεα hAtop))).2 hint
    rw [ENNReal.mul_div_right_comm] at hle
    calc μ t W / μ t A ≤ ε * μstar W / μstar A := ENNReal.div_le_of_le_mul hle
      _ = ε * (μstar W / μstar A) := mul_div_assoc _ _ _
  refine ⟨Ov, hOv, W, hWn, hOvm, hWm, key Ov subset_rfl hOvm hv,
    fun A' hA' hm ⟨t, ht⟩ ↦ key A' hA' hm fun h0 ↦ ht ?_⟩
  rw [hμ t, withDensity_apply _ hm, setLIntegral_measure_zero _ _ h0]

end Domains.Biology.Ecology.EvolutionaryFitnessRanking
