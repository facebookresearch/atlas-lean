/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Global stability and list replicability of learning rules

For a class `H` of binary hypotheses on `X`, a distribution `D` on `X × Bool` is realizable when
the optimal error `inf_{h ∈ H} error D h` is `0`. A learning rule on samples of size `n` is
`η`-globally stable when, under every realizable distribution, some hypothesis is its output with
probability at least `η`; the global stability parameter `ρ(H)` is the supremum of the `η` for
which, for every `ε > 0`, such a rule exists whose frequent hypothesis has error at most `ε`. A
learning rule is `(ε, L)`-list replicable when for every `δ > 0` there is a sample size `n` such
that, under every realizable distribution, its output on `n` examples lies with probability at
least `1 - δ` in a list of `L` hypotheses of error at most `ε`; the list replicability number
`LR(H)` is the least `L` for which such a rule exists for every `ε > 0`, and `∞` if there is
none. The agnostic variants replace the error by the excess error over `inf_{h ∈ H} error D h`
and ask the same under every distribution. On a countable `X` with measurable singletons, every
finite class has `ρ(H) ≥ 1 / |H|` and `LR(H) ≤ |H|`.

## Main definitions

* `IsGloballyStable H η A`: the learning rule `A` is `η`-globally stable for `H`.
* `globalStabilityParameter H`: the global stability parameter `ρ(H)`.
* `IsListReplicable H ε L A`: the learning rule `A` is `(ε, L)`-list replicable for `H`.
* `listReplicabilityNumber H`: the list replicability number `LR(H)`.
* `agnosticGlobalStabilityParameter H`, `IsAgnosticListReplicable H ε L A`,
  `agnosticListReplicabilityNumber H`: the agnostic variants `ρ_agn(H)` and `LR_agn(H)`.

## Main results

* `inv_card_le_globalStabilityParameter`: **a finite class has `ρ(H) ≥ 1 / |H|`**.
* `listReplicabilityNumber_le_card`: **a finite class has `LR(H) ≤ |H|`**.

## Implementation notes

The definitions are stated in CSLib's PAC API (`Cslib.MachineLearning.PACLearning`): the 0-1
`error` and the `optimalError` of a class, with values in `ℝ≥0∞`, labelled samples, and
deterministic learning rules `Learner X Bool n`, so the two runs that global stability and list
replicability compare share no internal randomness. A list replicable rule acts on samples of
every size. Hypotheses take values in `Bool` for `{0, 1}`. The definitions take any measurable
space `X`; the results take `X` countable with measurable singletons, so that every set of
samples is measurable.

The parameters `η`, `ε` and `δ` range over `ℝ≥0∞`. Under a probability measure no `η > 1` is
attained, so `ρ(H) ≤ 1` as soon as some realizable probability distribution exists; when there is
none, as for the empty class, every `η` qualifies and `ρ(H) = ⊤`, while `LR(H) = 0`. With these
values `ρ(H) ≥ 1 / |H|` and `LR(H) ≤ |H|` also hold for the empty class.

The results use the consistent learner `consistentLearner`: by the Occam bound
(`pi_consistent_learner_error_gt_le_of_log_div_le`) its output has error at most `ε` with
probability at least `1 - δ` for large enough samples. Its outputs lie in `H`, so those of error
at most `ε` form a list of at most `|H|` hypotheses; for `ρ(H)`, an averaging argument over that
list, with `δ = 1 / |H|`, gives one hypothesis that is the output with probability at least
`1 / |H|`.

Chase, Moran and Yehudayoff take hypotheses with values in `{±1}` on a countable `X`, call a
rule `ρ`-globally stable when the condition holds under every distribution, ask for error below
`ε` in the definition of `ρ(H)`, and take the supremum over `ρ ∈ [0, 1]`. As `ε > 0` is
arbitrary, asking for error at most `ε` gives the same `ρ(H)`, and the supremum over `[0, 1]` is
the same as soon as some realizable probability distribution exists. Bun, Livni and Moran define
global stability with respect to one distribution, and Dixon, Pavan, Vander Woude and
Vinodchandran list replicability with lists of size at most `k`, a target `f ∈ H` and inputs
`ε` and `δ`. None of the three defines agnostic variants.

## References

* Z. Chase, S. Moran and A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th
  Annual Symposium on Foundations of Computer Science (FOCS) (2023), pp. 2430–2439,
  doi 10.1109/focs57990.2023.00148; numbering of arXiv:2304.03757v2 (the version read):
  Section 2, Definitions 1, 2, 4 and 5, and the remarks after Definitions 2 and 5.
* M. Bun, R. Livni and S. Moran, "An Equivalence Between Private Classification and Online
  Prediction", 2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS) (2020),
  pp. 389–402, doi 10.1109/focs46700.2020.00044; numbering of arXiv:2003.00563v3 (the version
  read): Section 1.1.1, Definition 4 and the remark after it.
* P. Dixon, A. Pavan, J. Vander Woude and N. V. Vinodchandran, "List and Certificate Complexities
  in Replicable Learning", Advances in Neural Information Processing Systems 36 (2023),
  pp. 30784–30806, doi 10.52202/075280-1342; numbering of arXiv:2304.02240v1 (the version read):
  Section 5.1, Definition 5.4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **Globally stable learning rule.** For a class `H` of hypotheses `X → Bool`, `η ∈ ℝ≥0∞` and
a learning rule `A` on samples of size `n`, `A` is `η`-globally stable for `H` when for every
probability distribution `D` on `X × Bool` with `optimalError D H = 0` there is a hypothesis
`h_D` with

`η ≤ D^n {S | A S = h_D}`.

Source: introduced here, for the `ρ`-globally stable learning rules of Z. Chase, S. Moran and
A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on
Foundations of Computer Science (FOCS) (2023), pp. 2430–2439, doi 10.1109/focs57990.2023.00148;
numbering of arXiv:2304.03757v2 (the version read): Section 2.1, Definition 1, which is stated
there for every distribution on a countable `X` and hypotheses with values in `{±1}`.

Source: M. Bun, R. Livni and S. Moran, "An Equivalence Between Private Classification and Online
Prediction", 2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS) (2020),
pp. 389–402, doi 10.1109/focs46700.2020.00044; numbering of arXiv:2003.00563v3 (the version
read): Section 1.1.1, Definition 4, which states the condition for one distribution `D`. -/
def IsGloballyStable (H : ConceptClass X Bool) (η : ℝ≥0∞) {n : ℕ} (A : Learner X Bool n) :
    Prop :=
  ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D], optimalError D H = 0 →
    ∃ h : X → Bool, η ≤ Measure.pi (fun _ : Fin n => D) {S | A S = h}

/-- **Global stability parameter.** For a class `H` of hypotheses `X → Bool`, `ρ(H)` is the
supremum of the `η ∈ ℝ≥0∞` such that for every `ε > 0` there are a sample size `n` and a learning
rule `A` on samples of size `n` with the following property: for every probability distribution
`D` on `X × Bool` with `optimalError D H = 0` there is a hypothesis `h_D` with
`error D h_D ≤ ε` and

`η ≤ D^n {S | A S = h_D}`.

Source: introduced here, for the global stability parameter of Z. Chase, S. Moran and
A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on
Foundations of Computer Science (FOCS) (2023), pp. 2430–2439, doi 10.1109/focs57990.2023.00148;
numbering of arXiv:2304.03757v2 (the version read): Section 2.1, the paragraph before
Definition 2, and Definition 2, which is stated there for a countable `X`, hypotheses with values
in `{±1}`, `error D h_D < ε` and the supremum over `ρ ∈ [0, 1]`. -/
noncomputable def globalStabilityParameter (H : ConceptClass X Bool) : ℝ≥0∞ :=
  sSup {η : ℝ≥0∞ | ∀ ε : ℝ≥0∞, 0 < ε → ∃ (n : ℕ) (A : Learner X Bool n),
    ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D], optimalError D H = 0 →
      ∃ h : X → Bool, error D h ≤ ε ∧ η ≤ Measure.pi (fun _ : Fin n => D) {S | A S = h}}

/-- **List replicable learning rule.** For a class `H` of hypotheses `X → Bool`, `ε ∈ ℝ≥0∞`,
`L ∈ ℕ` and a learning rule `A` acting on samples of every size, `A` is `(ε, L)`-list replicable
for `H` when for every `δ > 0` there is a sample size `n` such that for every probability
distribution `D` on `X × Bool` with `optimalError D H = 0` there are hypotheses `h_1, …, h_L`,
each with `error D h_l ≤ ε`, and

`1 - δ ≤ D^n {S | A S ∈ {h_1, …, h_L}}`.

Source: introduced here, for the `(ε, L)`-list replicable learners of Z. Chase, S. Moran and
A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on
Foundations of Computer Science (FOCS) (2023), pp. 2430–2439, doi 10.1109/focs57990.2023.00148;
numbering of arXiv:2304.03757v2 (the version read): Section 2.3, Definition 4, which is stated
there for a countable `X` and hypotheses with values in `{±1}`.

Source: P. Dixon, A. Pavan, J. Vander Woude and N. V. Vinodchandran, "List and Certificate
Complexities in Replicable Learning", Advances in Neural Information Processing Systems 36
(2023), pp. 30784–30806, doi 10.52202/075280-1342; numbering of arXiv:2304.02240v1 (the version
read): Section 5.1, Definition 5.4, which states `k`-list replicable learnability with lists of
size at most `k` of `ε`-approximate hypotheses, for a target `f ∈ H` and inputs `ε` and `δ`. -/
def IsListReplicable (H : ConceptClass X Bool) (ε : ℝ≥0∞) (L : ℕ)
    (A : (n : ℕ) → Learner X Bool n) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ n : ℕ, ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
    optimalError D H = 0 → ∃ hs : Fin L → X → Bool, (∀ l, error D (hs l) ≤ ε) ∧
      1 - δ ≤ Measure.pi (fun _ : Fin n => D) {S | A n S ∈ range hs}

/-- **List replicability number.** For a class `H` of hypotheses `X → Bool`, `LR(H) ∈ ℕ∞` is the
least `L ∈ ℕ` such that for every `ε > 0` some learning rule is `(ε, L)`-list replicable for `H`
(`IsListReplicable`), and `⊤` if there is no such `L`.

Source: introduced here, for the list replicability number of Z. Chase, S. Moran and
A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on
Foundations of Computer Science (FOCS) (2023), pp. 2430–2439, doi 10.1109/focs57990.2023.00148;
numbering of arXiv:2304.03757v2 (the version read): Section 2.3, the paragraph before
Definition 5, and Definition 5, which is stated there for a countable `X` and hypotheses with
values in `{±1}`. -/
noncomputable def listReplicabilityNumber (H : ConceptClass X Bool) : ℕ∞ :=
  ⨅ (L : ℕ) (_ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A, IsListReplicable H ε L A), (L : ℕ∞)

/-- **Agnostic global stability parameter.** For a class `H` of hypotheses `X → Bool`,
`ρ_agn(H)` is the supremum of the `η ∈ ℝ≥0∞` such that for every `ε > 0` there are a sample size
`n` and a learning rule `A` on samples of size `n` with the following property: for every
probability distribution `D` on `X × Bool` there is a hypothesis `h_D` with
`error D h_D ≤ optimalError D H + ε` and

`η ≤ D^n {S | A S = h_D}`.

Source: introduced here, as `globalStabilityParameter` with the excess error over
`optimalError D H` in place of the error, under every distribution, for the realizable notion of
Z. Chase, S. Moran and A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th
Annual Symposium on Foundations of Computer Science (FOCS) (2023), pp. 2430–2439,
doi 10.1109/focs57990.2023.00148; numbering of arXiv:2304.03757v2 (the version read): Section 2,
which defines the realizable notion only. -/
noncomputable def agnosticGlobalStabilityParameter (H : ConceptClass X Bool) : ℝ≥0∞ :=
  sSup {η : ℝ≥0∞ | ∀ ε : ℝ≥0∞, 0 < ε → ∃ (n : ℕ) (A : Learner X Bool n),
    ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
      ∃ h : X → Bool, error D h ≤ optimalError D H + ε ∧
        η ≤ Measure.pi (fun _ : Fin n => D) {S | A S = h}}

/-- **Agnostic list replicable learning rule.** For a class `H` of hypotheses `X → Bool`,
`ε ∈ ℝ≥0∞`, `L ∈ ℕ` and a learning rule `A` acting on samples of every size, `A` is agnostically
`(ε, L)`-list replicable for `H` when for every `δ > 0` there is a sample size `n` such that for
every probability distribution `D` on `X × Bool` there are hypotheses `h_1, …, h_L`, each with
`error D h_l ≤ optimalError D H + ε`, and

`1 - δ ≤ D^n {S | A S ∈ {h_1, …, h_L}}`.

Source: introduced here, as `IsListReplicable` with the excess error over `optimalError D H` in
place of the error, under every distribution, for the realizable notion of Z. Chase, S. Moran and
A. Yehudayoff, "Stability and Replicability in Learning", 2023 IEEE 64th Annual Symposium on
Foundations of Computer Science (FOCS) (2023), pp. 2430–2439, doi 10.1109/focs57990.2023.00148;
numbering of arXiv:2304.03757v2 (the version read): Section 2.3, which defines the realizable
notion only. -/
def IsAgnosticListReplicable (H : ConceptClass X Bool) (ε : ℝ≥0∞) (L : ℕ)
    (A : (n : ℕ) → Learner X Bool n) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ n : ℕ, ∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
    ∃ hs : Fin L → X → Bool, (∀ l, error D (hs l) ≤ optimalError D H + ε) ∧
      1 - δ ≤ Measure.pi (fun _ : Fin n => D) {S | A n S ∈ range hs}

/-- **Agnostic list replicability number.** For a class `H` of hypotheses `X → Bool`,
`LR_agn(H) ∈ ℕ∞` is the least `L ∈ ℕ` such that for every `ε > 0` some learning rule is
agnostically `(ε, L)`-list replicable for `H` (`IsAgnosticListReplicable`), and `⊤` if there is
no such `L`.

Source: introduced here, as `listReplicabilityNumber` with agnostic list replicability, for the
realizable notion of Z. Chase, S. Moran and A. Yehudayoff, "Stability and Replicability in
Learning", 2023 IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS) (2023),
pp. 2430–2439, doi 10.1109/focs57990.2023.00148; numbering of arXiv:2304.03757v2 (the version
read): Section 2.3, which defines the realizable notion only. -/
noncomputable def agnosticListReplicabilityNumber (H : ConceptClass X Bool) : ℕ∞ :=
  ⨅ (L : ℕ) (_ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A, IsAgnosticListReplicable H ε L A), (L : ℕ∞)

/-! ### Finite classes -/

omit [MeasurableSpace X] in
-- The consistent learner of a nonempty finite class outputs a hypothesis of the class.
private theorem consistentLearner_mem {Y : Type*} (H : Finset (X → Y)) (hH : H.Nonempty)
    {m : ℕ} (S : LabeledSample X Y m) : consistentLearner H hH m S ∈ H := by
  unfold consistentLearner
  split_ifs with hS
  · exact hS.choose_spec.1
  · exact hH.choose_spec

-- Under a distribution of optimal error `0`, a finite class has a hypothesis of error `0`.
private theorem exists_mem_error_eq_zero {Y : Type*} [MeasurableSpace Y]
    {D : Measure (X × Y)} (H : Finset (X → Y)) (h0 : optimalError D (H : ConceptClass X Y) = 0) :
    ∃ h ∈ H, error D h = 0 := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp [optimalError] at h0
  · obtain ⟨h, hh, he⟩ := Finset.exists_mem_eq_inf H hH (error D)
    refine ⟨h, hh, ?_⟩
    rw [← he, Finset.inf_eq_iInf, ← h0, optimalError]
    simp

-- On a countable space with measurable singletons, every set of samples is measurable.
private theorem measurableSet_of_countable [Countable X] [MeasurableSingletonClass X] {n : ℕ}
    (s : Set (LabeledSample X Bool n)) : MeasurableSet s :=
  s.to_countable.measurableSet

-- The good outputs of the consistent learner: with probability at least `1 - δ`, its output is
-- a hypothesis of `H` of error at most `ε`, for samples of size `n ≥ log (|H| / δ) / ε'`, where
-- `ε' = min ε 1`.
private theorem one_sub_le_pi_good [Countable X] [MeasurableSingletonClass X]
    (H : Finset (X → Bool)) (hH : H.Nonempty) (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h0 : optimalError D (H : ConceptClass X Bool) = 0) {ε : ℝ≥0∞} (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) {n : ℕ} (hn : Real.log (H.card / δ) / (min ε 1).toReal ≤ n) :
    1 - ENNReal.ofReal δ ≤ Measure.pi (fun _ : Fin n => D)
      {S | consistentLearner H hH n S ∈ H.filter fun h => error D h ≤ ε} := by
  classical
  set A := consistentLearner H hH n
  have hε' : 0 < (min ε 1).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_min hε one_pos)) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (min_le_right _ _))
  have hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2} :=
    fun h _ => {p : X × Bool | h p.1 ≠ p.2}.to_countable.measurableSet
  have hbad := pi_consistent_learner_error_gt_le_of_log_div_le D H hmeas
    (exists_mem_error_eq_zero H h0) A (isConsistent_consistentLearner H hH n) hε' hδ hn
  have hle : ENNReal.ofReal (min ε 1).toReal ≤ ε := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  have hsub : {S : LabeledSample X Bool n | A S ∈ H.filter fun h => error D h ≤ ε}ᶜ ⊆
      {S | ENNReal.ofReal (min ε 1).toReal < error D (A S)} := by
    intro S hS
    simp only [mem_compl_iff, mem_ofPred_eq, Finset.mem_filter, not_and, not_le] at hS ⊢
    exact lt_of_le_of_lt hle (hS (consistentLearner_mem H hH S))
  have hcompl := (measure_mono hsub).trans hbad
  rw [prob_compl_eq_one_sub (measurableSet_of_countable _)] at hcompl
  calc 1 - ENNReal.ofReal δ
      ≤ 1 - (1 - Measure.pi (fun _ : Fin n => D)
          {S | A S ∈ H.filter fun h => error D h ≤ ε}) := tsub_le_tsub_left hcompl 1
    _ ≤ _ := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

-- The probability that a learning rule's output lies in a finite set of hypotheses is the sum of
-- the probabilities of its outputs in that set.
private theorem pi_mem_eq_sum [Countable X] [MeasurableSingletonClass X] {n : ℕ}
    (μ : Measure (LabeledSample X Bool n)) (A : Learner X Bool n) (G : Finset (X → Bool)) :
    μ {S | A S ∈ G} = ∑ h ∈ G, μ {S | A S = h} := by
  classical
  have hU : {S | A S ∈ G} = ⋃ h ∈ G, {S : LabeledSample X Bool n | A S = h} := by
    ext S
    simp
  rw [hU, measure_biUnion_finset]
  · intro h₁ _ h₂ _ hne
    exact Set.disjoint_left.2 fun S h₁S h₂S => hne (h₁S.symm.trans h₂S)
  · exact fun h _ => measurableSet_of_countable _

omit [MeasurableSpace X] in
-- A nonempty finite set of at most `L` elements is the range of a list of length `L` with entries
-- in the set.
private theorem exists_list_of_card_le {α : Type*} (G : Finset α) {a : α} (ha : a ∈ G) {L : ℕ}
    (hL : G.card ≤ L) : ∃ hs : Fin L → α, (∀ l, hs l ∈ G) ∧ (G : Set α) ⊆ range hs := by
  classical
  refine ⟨fun l => if h : l.val < G.card then (G.equivFin.symm ⟨l.val, h⟩ : α) else a, ?_, ?_⟩
  · intro l
    dsimp only
    split_ifs with h
    · exact (G.equivFin.symm ⟨l.val, h⟩).2
    · exact ha
  · intro g hg
    refine ⟨⟨(G.equivFin ⟨g, hg⟩).val, lt_of_lt_of_le (G.equivFin ⟨g, hg⟩).isLt hL⟩, ?_⟩
    change (if h : (G.equivFin ⟨g, hg⟩).val < G.card then
      (G.equivFin.symm ⟨(G.equivFin ⟨g, hg⟩).val, h⟩ : α) else a) = g
    simp only [(G.equivFin ⟨g, hg⟩).isLt, ↓reduceDIte]
    simp

/-- **A finite class has `ρ(H) ≥ 1 / |H|`.** For a countable `X` with measurable singletons and
a finite class `H` of hypotheses `X → Bool`, `(|H| : ℝ≥0∞)⁻¹ ≤ globalStabilityParameter H`; for the
empty class both sides are `⊤`.

Source: Z. Chase, S. Moran and A. Yehudayoff, "Stability and Replicability in Learning", 2023
IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS) (2023), pp. 2430–2439,
doi 10.1109/focs57990.2023.00148; numbering of arXiv:2304.03757v2 (the version read):
Section 2.1, the remark after Definition 2 (every finite class `H` has `ρ(H) ≥ 1 / |H|`), stated
there without proof.

Source: M. Bun, R. Livni and S. Moran, "An Equivalence Between Private Classification and Online
Prediction", 2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS) (2020),
pp. 389–402, doi 10.1109/focs46700.2020.00044; numbering of arXiv:2003.00563v3 (the version
read): Section 1.1.1, after Definition 4 (a learner with outputs in a finite class `H` is
`(n, 1 / |H|)`-globally stable, by an averaging argument); derived here: by the Occam bound with
`δ = 1 / |H|`, the consistent learner outputs a hypothesis of error at most `ε` with probability
at least `1 - 1 / |H|`, and averaging over the at most `|H|` such hypotheses gives one that is
the output with probability at least `1 / |H|`. -/
theorem inv_card_le_globalStabilityParameter [Countable X] [MeasurableSingletonClass X]
    (H : Finset (X → Bool)) :
    (H.card : ℝ≥0∞)⁻¹ ≤ globalStabilityParameter (H : ConceptClass X Bool) := by
  classical
  refine le_sSup fun ε hε => ?_
  rcases H.eq_empty_or_nonempty with rfl | hH
  · refine ⟨0, fun _ _ => false, fun D _ h0 => ?_⟩
    simp [optimalError] at h0
  set N := H.card with hN
  have hN0 : 0 < N := Finset.card_pos.2 hH
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set n := ⌈Real.log (N / (N : ℝ)⁻¹) / (min ε 1).toReal⌉₊
  refine ⟨n, consistentLearner H hH n, fun D _ h0 => ?_⟩
  set A := consistentLearner H hH n
  set μ := Measure.pi (fun _ : Fin n => D)
  set G := H.filter fun h => error D h ≤ ε
  have hgood := one_sub_le_pi_good H hH D h0 hε (inv_pos.2 hNr) (n := n) (Nat.le_ceil _)
  have hN0' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN0.ne'
  -- the good set carries probability at least `|G| / |H|`
  have hG : (G.card : ℝ≥0∞) / N ≤ μ {S | A S ∈ G} := by
    rcases (Finset.card_le_card (Finset.filter_subset (fun h => error D h ≤ ε) H)).eq_or_lt with
      hcard | hcard
    · have hGH : G = H :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ H) hcard.ge
      have huniv : {S : LabeledSample X Bool n | A S ∈ G} = univ := by
        ext S
        simp only [mem_ofPred_eq, mem_univ, iff_true, hGH]
        exact consistentLearner_mem H hH S
      rw [huniv, measure_univ, hcard, ENNReal.div_self hN0' (ENNReal.natCast_ne_top _)]
    · refine le_trans ?_ hgood
      rw [ENNReal.ofReal_inv_of_pos hNr, ENNReal.ofReal_natCast]
      refine ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.2 hN0') ?_
      rw [← one_div, ENNReal.div_add_div_same]
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]
      exact_mod_cast hcard
  obtain ⟨h₀, hh₀, he₀⟩ := exists_mem_error_eq_zero H h0
  have hGne : G.Nonempty := ⟨h₀, Finset.mem_filter.2 ⟨hh₀, by rw [he₀]; exact zero_le⟩⟩
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hlt : ∑ h ∈ G, μ {S | A S = h} < ∑ _h ∈ G, (N : ℝ≥0∞)⁻¹ :=
    ENNReal.sum_lt_sum_of_nonempty hGne fun h hh => hcon h (Finset.mem_filter.1 hh).2
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, ← pi_mem_eq_sum μ A G] at hlt
  exact absurd (lt_of_lt_of_le hlt hG) (lt_irrefl _)

/-- **A finite class has `LR(H) ≤ |H|`.** For a countable `X` with measurable singletons and a
finite class `H` of hypotheses `X → Bool`, `listReplicabilityNumber H ≤ |H|`; for the empty class
it is `0`.

Source: Z. Chase, S. Moran and A. Yehudayoff, "Stability and Replicability in Learning", 2023
IEEE 64th Annual Symposium on Foundations of Computer Science (FOCS) (2023), pp. 2430–2439,
doi 10.1109/focs57990.2023.00148; numbering of arXiv:2304.03757v2 (the version read):
Section 2.3, the remark after Definition 5 (every finite class `H` has `LR(H) ≤ |H|`), stated
there without proof; derived here: by the Occam bound, the consistent
learner outputs, with probability at least `1 - δ` for large enough samples, a hypothesis of `H`
of error at most `ε`, and those hypotheses fill a list of length `|H|`. -/
theorem listReplicabilityNumber_le_card [Countable X] [MeasurableSingletonClass X]
    (H : Finset (X → Bool)) :
    listReplicabilityNumber (H : ConceptClass X Bool) ≤ H.card := by
  classical
  refine iInf₂_le H.card fun ε hε => ?_
  rcases H.eq_empty_or_nonempty with rfl | hH
  · refine ⟨fun _ _ _ => false, fun δ _ => ⟨0, fun D _ h0 => ?_⟩⟩
    simp [optimalError] at h0
  refine ⟨fun n => consistentLearner H hH n, fun δ hδ => ?_⟩
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' (ne_top_of_lt hδ1)
    refine ⟨⌈Real.log (H.card / δ.toReal) / (min ε 1).toReal⌉₊, fun D _ h0 => ?_⟩
    obtain ⟨h₀, hh₀, he₀⟩ := exists_mem_error_eq_zero H h0
    set G := H.filter fun h => error D h ≤ ε
    have hh₀G : h₀ ∈ G := Finset.mem_filter.2 ⟨hh₀, by rw [he₀]; exact zero_le⟩
    obtain ⟨hs, hsG, hGs⟩ := exists_list_of_card_le G hh₀G (Finset.card_filter_le _ _)
    refine ⟨hs, fun l => (Finset.mem_filter.1 (hsG l)).2, ?_⟩
    have hgood := one_sub_le_pi_good H hH D h0 hε hδr (Nat.le_ceil _)
    rw [ENNReal.ofReal_toReal (ne_top_of_lt hδ1)] at hgood
    exact hgood.trans (measure_mono fun S hS => hGs hS)
  · refine ⟨0, fun D _ h0 => ?_⟩
    obtain ⟨h₀, -, he₀⟩ := exists_mem_error_eq_zero H h0
    refine ⟨fun _ => h₀, fun _ => by rw [he₀]; exact zero_le, ?_⟩
    rw [tsub_eq_zero_of_le hδ1]
    exact zero_le

end Cslib.MachineLearning.PACLearning
