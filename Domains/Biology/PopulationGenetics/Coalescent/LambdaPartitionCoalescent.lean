/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import Domains.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
public import MathlibExt.Combinatorics.Finpartition.MultiMerge
public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The partition-valued Λ-coalescent, its branch lengths and its mutations

For a finite measure `Λ` on `[0, 1]`, the **Λ-coalescent** of a sample of `n` genes (Pitman
1999; Sagitov 1999) is the continuous-time Markov chain on the set partitions of the sample
`{0, …, n - 1}` (`PartitionCoalescent.SamplePartition n`) in which, while there are `b` blocks,
each particular set of `k ≥ 2` of them merges into one block at rate `λ_{b,k}`
(`LambdaCoalescent.mergerRate`), and no two mergers happen at once. We encode "`π'` arises from
`π` by merging one set of blocks" as `IsMultiMerge π π'`: `π` refines `π'` and exactly one block
of `π'` is not a block of `π`. As consequences, not part of the definition
(`Finpartition.eq_mergeParts`, `Finpartition.card_mergeParts`), that block is the union of the
`k = #π.parts + 1 - #π'.parts ≥ 2` merged blocks of `π`, and the other blocks are unchanged.
`rateMatrix Λ n` is the rate matrix of the chain, and the chain started from the partition
into singletons is the path process of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`, driven by i.i.d. steps `ω` of
law `inputMeasure Λ n`. Its transition function is `ctmcTransition (rateMatrix Λ n) t`
`= exp (t • rateMatrix Λ n)`, and `lambdaFDD Λ n t x` is its finite-dimensional distribution
from singletons at the times `0 ≤ t 0 ≤ ⋯ ≤ t k`: the probability, under `inputMeasure Λ n`,
that the path is at `x i` at time `t i` for every `i` (`lambdaFDD_eq_inputMeasure_real`).

While at least two blocks remain, each block of the current partition is a branch of the
genealogical tree of the sample; the tree ends at its root, when one block remains. The block
`{i}` is the external branch of gene `i`, which ends at the first merger involving `i`, and a
block of at least two genes is an internal branch. With `Y k` the `k`-th state of the jump chain
and `S k` its holding time, the total, external and internal branch lengths are

* `L = ∑_k #(Y k).parts * S k` (`totalLength`),
* `E = ∑_k #{singleton blocks of Y k} * S k` (`externalLength`),
* `I = ∑_k #{blocks of Y k with at least two genes} * S k` (`internalLength`),

the sums running over the `k` with at least two blocks, so that `L = I + E`
(`internalLength_add_externalLength`). The sums are defined for every sequence of steps `ω`. They
are the branch lengths of a genealogy when the jump chain moves by mergers and stays at its root
once one block remains, which holds for almost every `ω` under `inputMeasure Λ n`, since the
jump matrix gives every other move probability zero. For other `ω` the sums still count every
state with at least two blocks, for instance the states after a path leaves its root again.

Given `ω`, `mutationKernel Λ n μ` draws independent Poisson counts with means
`μ * (I ω).toNNReal` and `μ * (E ω).toNNReal`, where `ENNReal.toNNReal` sends `∞` to `0`. When
the lengths are finite, these are the numbers of mutations on the internal and on the external
branches if mutations fall on the tree as a Poisson process of rate `μ` per unit branch length;
so `mutationMeasure Λ n μ` is the joint law of the genealogy and its mutation counts when the
lengths are finite almost surely under `inputMeasure Λ n`. An infinite length, as for `Λ = 0`
and `n ≥ 2`, receives no mutation, unlike under a Poisson process of positive rate.

## Main definitions

* `IsMultiMerge π π'`: `π'` arises from `π` by merging one set of blocks.
* `rateMatrix Λ n`: the rate matrix of the Λ-coalescent on the partitions of the sample.
* `inputMeasure Λ n`: the law of the steps driving the chain.
* `totalLength`, `externalLength`, `internalLength`: the branch lengths of the genealogy.
* `mutationKernel Λ n μ`, `mutationMeasure Λ n μ`: the genealogy together with the numbers of
  internal and external mutations.
* `lambdaFDD Λ n t x`: the finite-dimensional distribution of the Λ-coalescent from singletons.

## Main results

* `isRateMatrix_rateMatrix`: `rateMatrix Λ n` is a rate matrix.
* `isMultiMerge_mergeParts`: merging a set of at least two blocks of a partition
  (`Finpartition.mergeParts`) is a merger; by `Finpartition.eq_mergeParts` every merger is of
  this form.
* `sum_isMultiMerge_eq_sum_mergeParts`: a sum over the mergers of a partition is a sum over the
  sets of at least two of its blocks.
* `rateMatrix_self`: the chain leaves a partition with `b` blocks at the total merger rate
  `λ_b = ∑_{k=2}^b (b.choose k) λ_{b,k}`, since the mergers of `k` blocks of a partition
  correspond to its `b.choose k` sets of `k` blocks.
* `internalLength_add_externalLength`: `I + E = L`.
* `measurable_totalLength`, `measurable_externalLength`, `measurable_internalLength`: the
  branch lengths are random variables.
* `fst_mutationMeasure`: adding the mutations leaves the law of the genealogy unchanged.
* `lambdaFDD_eq_inputMeasure_real`: `lambdaFDD` is the finite-dimensional distribution of the
  path process driven by `inputMeasure Λ n`.
* `lambdaFDD_nonneg`: the finite-dimensional distributions are nonnegative at ordered times.

## References

* J. Pitman, *Coalescents with multiple collisions*, Ann. Probab. 27 (1999), 1870–1902.
* S. Sagitov, *The general coalescent with asynchronous mergers of ancestral lines*,
  J. Appl. Probab. 36 (1999), 1116–1125.
* G. Kersting, J. C. Pardo and A. Siri-Jégousse, *Total internal and external lengths of the
  Bolthausen-Sznitman coalescent*, J. Appl. Probab. 51A (2014), 73–86, Sections 1 and 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped ENNReal NNReal

noncomputable section

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent

open LambdaCoalescent PartitionCoalescent
open Finpartition (mergeParts le_mergeParts mergeParts_sdiff card_mergeParts subset_sup_iff_mem
  eq_mergeParts)

-- The steps that drive the path process of
-- `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`.
local notation "Steps" n => ℕ → (SamplePartition n → SamplePartition n) × ℝ

variable {n : ℕ}

/-- `π'` arises from `π` by merging one set of blocks into one block: `π` refines `π'` and
exactly one block of `π'` is not a block of `π`. As consequences, not part of the definition
(`Finpartition.eq_mergeParts`, `Finpartition.card_mergeParts`), that block is the union of the
`#π.parts + 1 - #π'.parts ≥ 2` blocks of `π` it contains, and the other blocks of `π'` are blocks
of `π`. A partition is never a merger of itself. -/
def IsMultiMerge (π π' : SamplePartition n) : Prop :=
  π ≤ π' ∧ #(π'.parts \ π.parts) = 1

variable (Λ : Measure I) [IsFiniteMeasure Λ]

open scoped Classical in
/-- The **rate matrix of the Λ-coalescent** on the partitions of a sample of `n` genes: from a
partition `π` with `b` blocks, the rate of moving to a partition `π'` obtained by merging one set
of `k ≥ 2` blocks (`IsMultiMerge π π'`, with `k = b + 1 - #π'.parts`) is Pitman's merger rate
`λ_{b,k}` (`LambdaCoalescent.mergerRate Λ b k`); every other off-diagonal entry is `0`, and the
diagonal entry is minus the sum of the off-diagonal entries of its row. That this diagonal entry
is `-λ_b` is a consequence, `rateMatrix_self`. -/
def rateMatrix (n : ℕ) : Matrix (SamplePartition n) (SamplePartition n) ℝ :=
  Matrix.of fun π π' =>
    if π = π' then
      -∑ ρ ∈ univ.erase π,
        if IsMultiMerge π ρ then mergerRate Λ #π.parts (#π.parts + 1 - #ρ.parts) else 0
    else if IsMultiMerge π π' then mergerRate Λ #π.parts (#π.parts + 1 - #π'.parts) else 0

/-- `rateMatrix Λ n` is a rate matrix. -/
theorem isRateMatrix_rateMatrix (n : ℕ) : IsRateMatrix (rateMatrix Λ n) := by
  classical
  refine ⟨fun π π' h => ?_, fun π => ?_⟩
  · simp only [rateMatrix, Matrix.of_apply, h, ite_false]
    split_ifs
    exacts [mergerRate_nonneg Λ _ _, le_rfl]
  · rw [← add_sum_erase _ _ (mem_univ π)]
    simp only [rateMatrix, Matrix.of_apply, ite_true]
    rw [neg_add_eq_zero]
    refine sum_congr rfl fun ρ hρ => ?_
    simp only [(ne_of_mem_erase hρ).symm, ↓reduceIte]

/-! ### The exit rate: mergers of sets of blocks -/

/-- Merging a set of at least two blocks of `π` is a merger of `π`: `π` refines the result, and
the union of the merged blocks is its only block that is not a block of `π`. -/
theorem isMultiMerge_mergeParts (π : SamplePartition n) {K : Finset (Finset (Fin n))}
    (hK : K ⊆ π.parts) (hne : K.Nonempty) (h2 : 2 ≤ #K) :
    IsMultiMerge π (mergeParts π K hK hne) :=
  ⟨le_mergeParts hK hne, by rw [mergeParts_sdiff hK hne h2, card_singleton]⟩

/-- The blocks of `π` that a merger `ρ` of `π` merges: those inside its new block. -/
private lemma filter_mem_of_isMultiMerge {π ρ : SamplePartition n} (h : IsMultiMerge π ρ) :
    π.parts.filter (· ⊆ (ρ.parts \ π.parts).sup id) ∈ π.parts.powerset.filter (2 ≤ #·) := by
  obtain ⟨C, hC⟩ := card_eq_one.1 h.2
  obtain ⟨-, -, h2, -, -⟩ := eq_mergeParts h.1 hC
  rw [hC, sup_singleton, id]
  exact mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), h2⟩

open scoped Classical in
/-- **Reindexing over mergers.** A sum over the mergers `ρ` of a partition `π` is a sum over the
sets `K` of at least two blocks of `π`, each giving the merger `mergeParts π K` that merges
them. -/
theorem sum_isMultiMerge_eq_sum_mergeParts {M : Type*} [AddCommMonoid M] (π : SamplePartition n)
    (f : SamplePartition n → M) :
    ∑ ρ ∈ univ.filter (IsMultiMerge π), f ρ =
      ∑ K ∈ (π.parts.powerset.filter (2 ≤ #·)).attach,
        f (mergeParts π K.1 (mem_powerset.1 (mem_filter.1 K.2).1)
          (card_pos.1 (zero_lt_two.trans_le (mem_filter.1 K.2).2))) := by
  symm
  refine sum_bij' (fun K _ => mergeParts π K.1 _ _)
    (fun ρ hρ => ⟨_, filter_mem_of_isMultiMerge (mem_filter.1 hρ).2⟩)
    (fun K _ => mem_filter.2 ⟨mem_univ _, isMultiMerge_mergeParts π _ _ (mem_filter.1 K.2).2⟩)
    (fun _ _ => mem_attach _ _) ?_ ?_ fun _ _ => rfl
  · intro K _
    obtain ⟨hKp, h2⟩ := mem_filter.1 K.2
    refine Subtype.ext ?_
    change π.parts.filter (· ⊆ ((mergeParts π K.1 _ _).parts \ π.parts).sup id) = K.1
    rw [mergeParts_sdiff _ _ h2, sup_singleton, id]
    ext A
    rw [mem_filter]
    exact ⟨fun ⟨hA, hAs⟩ => (subset_sup_iff_mem (mem_powerset.1 hKp) hA).1 hAs,
      fun hA => ⟨mem_powerset.1 hKp hA, (subset_sup_iff_mem (mem_powerset.1 hKp)
        (mem_powerset.1 hKp hA)).2 hA⟩⟩
  · intro ρ hρ
    obtain ⟨hle, hcard⟩ := (mem_filter.1 hρ).2
    obtain ⟨C, hC⟩ := card_eq_one.1 hcard
    obtain ⟨hK, hne, -, -, hQ⟩ := eq_mergeParts hle hC
    simp only [hC, sup_singleton, id]
    exact hQ.symm

open scoped Classical in
/-- **Exit rate.** The Λ-coalescent leaves a partition with `b` blocks at the total merger rate
`λ_b = ∑_{k=2}^b (b.choose k) λ_{b,k}` (`LambdaCoalescent.totalMergerRate`): the mergers of
`π` that merge `k` blocks correspond to the `b.choose k` sets of `k` blocks of `π`. -/
theorem rateMatrix_self (π : SamplePartition n) :
    rateMatrix Λ n π π = -totalMergerRate Λ #π.parts := by
  set b := #π.parts with hb
  have hself : ¬ IsMultiMerge π π := fun h => by simp [IsMultiMerge] at h
  simp only [rateMatrix, Matrix.of_apply, ite_true, neg_inj]
  rw [sum_erase _ (by simp [hself]), ← sum_filter]
  -- the mergers of `π` correspond to the sets of at least two blocks
  have hbij : ∑ ρ ∈ univ.filter (IsMultiMerge π), mergerRate Λ b (b + 1 - #ρ.parts) =
      ∑ K ∈ π.parts.powerset.filter (2 ≤ #·), mergerRate Λ b #K := by
    rw [sum_isMultiMerge_eq_sum_mergeParts, ← sum_attach (π.parts.powerset.filter (2 ≤ #·))]
    refine sum_congr rfl fun K _ => ?_
    obtain ⟨hKp, h2⟩ := mem_filter.1 K.2
    have hc := card_mergeParts (mem_powerset.1 hKp) (card_pos.1 (zero_lt_two.trans_le h2)) h2
    congr 1
    omega
  rw [hbij, sum_filter]
  -- sets of fewer than two blocks have merger rate `0`
  have hlt : ∀ K ∈ π.parts.powerset, (if 2 ≤ #K then mergerRate Λ b #K else 0) =
      mergerRate Λ b #K := fun K _ => by
    split_ifs with h
    · rfl
    · rw [mergerRate, ite_eq_right (by omega)]
  rw [sum_congr rfl hlt, sum_powerset_apply_card (fun k => mergerRate Λ b k), ← hb,
    totalMergerRate]
  symm
  refine sum_subset (fun k hk => mem_range.2 (by have := mem_Icc.1 hk; omega)) (fun k hk hk' =>
    ?_) |>.trans (sum_congr rfl fun k _ => by rw [nsmul_eq_mul])
  have : ¬ (2 ≤ k ∧ k ≤ b) := fun h => hk' (mem_Icc.2 h)
  rw [mergerRate, ite_eq_right this, mul_zero]

/-- The law of the steps that drive the Λ-coalescent of a sample of `n` genes: the steps are
i.i.d., each a random map drawing the next partition from the jump matrix of
`rateMatrix Λ n` and an independent exponential clock of rate `1`
(`ProbabilityTheory.ctmcInputMeasure`). -/
def inputMeasure (n : ℕ) : Measure (Steps n) :=
  open scoped Classical in ctmcInputMeasure (isRateMatrix_rateMatrix Λ n)

instance (n : ℕ) : IsProbabilityMeasure (inputMeasure Λ n) := by
  unfold inputMeasure
  infer_instance

/-- The **total branch length** `L` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`. The chain starts from the partition into singletons `⊥`;
while it sits at its `k`-th state `Y k` (`ProbabilityTheory.ctmcJumpChain`), for the holding time
`S k` (`ProbabilityTheory.ctmcHoldingTime`), each of the `#(Y k).parts` blocks is a branch of the
tree. The tree ends at its root, when one block remains, so `L = ∑_k #(Y k).parts * S k`, the sum
over the `k` for which `Y k` has at least two blocks. The value is in `ℝ≥0∞`; a holding time is
`∞` at a state the chain never leaves, such as every state with at least two blocks when
`Λ = 0`. The sum is defined for every `ω`. It is the total branch length of a genealogy for almost
every `ω` under `inputMeasure Λ n`, for which the jump chain moves by mergers and stays at its
root once one block remains; for other `ω` it counts every state with at least two blocks, also
after the path leaves its root again. -/
def totalLength (n : ℕ) (ω : Steps n) : ℝ≥0∞ :=
  ∑' k, if 2 ≤ #(ctmcJumpChain ⊥ ω k).parts then
    (#(ctmcJumpChain ⊥ ω k).parts : ℝ≥0∞) * ctmcHoldingTime (rateMatrix Λ n) ⊥ ω k else 0

/-- The **total external branch length** `E` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`. The external branch of gene `i` runs from the leaf `i` to
the first merger involving `i`; while it lasts, `{i}` is a block of the partition. So, with `Y k`
and `S k` as in `totalLength`, `E = ∑_k #{B ∈ (Y k).parts | #B = 1} * S k`, the sum over the `k`
for which `Y k` has at least two blocks. As for `totalLength`, the sum is defined for every `ω`
and is a branch length of a genealogy for almost every `ω` under `inputMeasure Λ n`. -/
def externalLength (n : ℕ) (ω : Steps n) : ℝ≥0∞ :=
  ∑' k, if 2 ≤ #(ctmcJumpChain ⊥ ω k).parts then
    (#{B ∈ (ctmcJumpChain ⊥ ω k).parts | #B = 1} : ℝ≥0∞) *
      ctmcHoldingTime (rateMatrix Λ n) ⊥ ω k else 0

/-- The **total internal branch length** `I` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`: the total length of the branches that subtend at least two
genes, the blocks that have already taken part in a merger. With `Y k` and `S k` as in
`totalLength`, `I = ∑_k #{B ∈ (Y k).parts | 2 ≤ #B} * S k`, the sum over the `k` for which `Y k`
has at least two blocks. As for `totalLength`, the sum is defined for every `ω` and is a branch
length of a genealogy for almost every `ω` under `inputMeasure Λ n`. The identity `I + E = L` is
`internalLength_add_externalLength`. -/
def internalLength (n : ℕ) (ω : Steps n) : ℝ≥0∞ :=
  ∑' k, if 2 ≤ #(ctmcJumpChain ⊥ ω k).parts then
    (#{B ∈ (ctmcJumpChain ⊥ ω k).parts | 2 ≤ #B} : ℝ≥0∞) *
      ctmcHoldingTime (rateMatrix Λ n) ⊥ ω k else 0

/-- A block of a partition has one gene or at least two. -/
private lemma card_filter_two_le_add_card_filter_one (π : SamplePartition n) :
    #{B ∈ π.parts | 2 ≤ #B} + #{B ∈ π.parts | #B = 1} = #π.parts := by
  rw [← card_union_of_disjoint (disjoint_filter.2 fun B _ h h' => by omega), ← filter_or]
  congr 1
  refine filter_true_of_mem fun B hB => ?_
  have := card_pos.2 (π.nonempty_of_mem_parts hB)
  omega

/-- The internal and external branch lengths add up to the total branch length: `I + E = L`. -/
theorem internalLength_add_externalLength (n : ℕ) (ω : Steps n) :
    internalLength Λ n ω + externalLength Λ n ω = totalLength Λ n ω := by
  rw [internalLength, externalLength, totalLength, ← tsum_add]
  refine tsum_congr fun k => ?_
  split_ifs
  · rw [← add_mul, ← Nat.cast_add, card_filter_two_le_add_card_filter_one]
  · rw [add_zero]

/-- A branch length of the form `∑_k [Y k has at least two blocks] f(Y k) S k` is a measurable
function of the steps. -/
private lemma measurable_tsum_ite (f : SamplePartition n → ℕ) :
    Measurable fun ω : Steps n => ∑' k, if 2 ≤ #(ctmcJumpChain ⊥ ω k).parts then
      (f (ctmcJumpChain ⊥ ω k) : ℝ≥0∞) * ctmcHoldingTime (rateMatrix Λ n) ⊥ ω k else 0 := by
  refine Measurable.tsum fun k => ?_
  have hY := measurable_ctmcJumpChain (ι := SamplePartition n) ⊥ k
  refine Measurable.ite ?_ ?_ measurable_const
  · exact hY (DiscreteMeasurableSpace.forall_measurableSet {π : SamplePartition n | 2 ≤ #π.parts})
  · exact ((Measurable.of_discrete (f := fun π : SamplePartition n => (f π : ℝ≥0∞))).comp
      hY).mul (measurable_ctmcHoldingTime ⊥ k)

/-- The total branch length is a measurable function of the steps. -/
theorem measurable_totalLength (n : ℕ) : Measurable (totalLength Λ n) :=
  measurable_tsum_ite Λ fun π => #π.parts

/-- The external branch length is a measurable function of the steps. -/
theorem measurable_externalLength (n : ℕ) : Measurable (externalLength Λ n) :=
  measurable_tsum_ite Λ fun π => #{B ∈ π.parts | #B = 1}

/-- The internal branch length is a measurable function of the steps. -/
theorem measurable_internalLength (n : ℕ) : Measurable (internalLength Λ n) :=
  measurable_tsum_ite Λ fun π => #{B ∈ π.parts | 2 ≤ #B}

/-- **Poisson counts on the genealogy.** Given the steps `ω`, independent Poisson counts with means
`μ * (internalLength Λ n ω).toNNReal` and `μ * (externalLength Λ n ω).toNNReal`, where
`ENNReal.toNNReal` sends an infinite length to `0`. Where both lengths are finite, these are the
laws of the numbers of mutations on the internal and on the external branches when mutations fall
on the tree as a Poisson process of rate `μ` per unit branch length. An infinite length, as for
`Λ = 0` and `n ≥ 2`, gets mean `0` and so no mutation, whereas a Poisson process of positive rate
would put infinitely many mutations on it. -/
def mutationKernel (n : ℕ) (μ : ℝ≥0) : Kernel (Steps n) (ℕ × ℕ) :=
  poissonMeasureKernel.comap (fun ω => μ * (internalLength Λ n ω).toNNReal)
      (measurable_const.mul (measurable_internalLength Λ n).ennreal_toNNReal) ×ₖ
    poissonMeasureKernel.comap (fun ω => μ * (externalLength Λ n ω).toNNReal)
      (measurable_const.mul (measurable_externalLength Λ n).ennreal_toNNReal)

instance (n : ℕ) (μ : ℝ≥0) : IsMarkovKernel (mutationKernel Λ n μ) := by
  unfold mutationKernel
  infer_instance

/-- The steps `ω` driving the Λ-coalescent of a sample of `n` genes (`inputMeasure Λ n`) together
with, given them, the pair of Poisson counts of `mutationKernel Λ n μ`; a point is
`(ω, (M_I, M_E))`. When the internal and external lengths are finite almost surely under
`inputMeasure Λ n`, it is the joint law of the genealogy and of the numbers `M_I` and `M_E` of
mutations on its internal and on its external branches, under Poisson mutation of rate `μ` per
unit branch length. -/
def mutationMeasure (n : ℕ) (μ : ℝ≥0) : Measure ((Steps n) × (ℕ × ℕ)) :=
  inputMeasure Λ n ⊗ₘ mutationKernel Λ n μ

instance (n : ℕ) (μ : ℝ≥0) : IsProbabilityMeasure (mutationMeasure Λ n μ) := by
  unfold mutationMeasure
  infer_instance

/-- Adding the mutations leaves the law of the genealogy unchanged: the first marginal of
`mutationMeasure Λ n μ` is `inputMeasure Λ n`. -/
theorem fst_mutationMeasure (n : ℕ) (μ : ℝ≥0) :
    (mutationMeasure Λ n μ).fst = inputMeasure Λ n :=
  Measure.fst_compProd _ _

/-! ### Finite-dimensional distributions -/

/-- **The finite-dimensional distribution of the Λ-coalescent** of a sample of `n` genes, started
from the partition into singletons `⊥` at time `0` and observed at the times
`t 0 ≤ t 1 ≤ ⋯ ≤ t k`: the probability of being at `x i` at time `t i` for every `i`. With
`P t = ctmcTransition (rateMatrix Λ n) t = exp (t • rateMatrix Λ n)` the transition function of
the chain, it is, by the Markov property, the time-`t 0` probability `P (t 0) ⊥ (x 0)` times the
transition probabilities `P (t (i + 1) - t i) (x i) (x (i + 1))` between consecutive
observations, as `CanningsKingman.kingmanFDD` is for Kingman's coalescent. At such times it is the
probability, under `inputMeasure Λ n`, that the path process started from `⊥` is at `x i` at
time `t i` for every `i` (`lambdaFDD_eq_inputMeasure_real`). The formula is defined for all real
times `t i`; this reading needs `0 ≤ t 0 ≤ ⋯ ≤ t k`. -/
def lambdaFDD (n : ℕ) {k : ℕ} (t : Fin (k + 1) → ℝ) (x : Fin (k + 1) → SamplePartition n) : ℝ :=
  ctmcTransition (rateMatrix Λ n) (t 0) ⊥ (x 0) *
    ∏ i : Fin k, ctmcTransition (rateMatrix Λ n) (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ)

/-- **The finite-dimensional distributions of the path process.** At times
`0 ≤ t 0 ≤ t 1 ≤ ⋯ ≤ t k`, `lambdaFDD Λ n t x` is the probability, under `inputMeasure Λ n`, that
the Λ-coalescent of a sample of `n` genes started from the partition into singletons, the path
process `ProbabilityTheory.ctmcPath (rateMatrix Λ n) ⊥` of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`, is at `x i` at time `t i` for
every `i` (`ProbabilityTheory.IsRateMatrix.ctmcInputMeasure_real_ctmcPath_fdd`, with the time
increments `t 0`, `t 1 - t 0`, …). -/
theorem lambdaFDD_eq_inputMeasure_real (n : ℕ) {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : 0 ≤ t 0)
    (ht : Monotone t) (x : Fin (k + 1) → SamplePartition n) :
    lambdaFDD Λ n t x =
      (inputMeasure Λ n).real {ω | ∀ i, ctmcPath (rateMatrix Λ n) ⊥ ω (t i).toNNReal = x i} := by
  have hnn : ∀ i, 0 ≤ t i := fun i => ht0.trans (ht (Fin.zero_le i))
  have hinc : ∀ l : Fin k, 0 ≤ t l.succ - t l.castSucc := fun l =>
    sub_nonneg.2 (ht (Fin.castSucc_le_succ l))
  -- The time increments `t 0, t 1 - t 0, …`, whose partial sums are the times.
  let s : Fin (k + 1) → ℝ≥0 :=
    Fin.cons (t 0).toNNReal fun l : Fin k => (t l.succ - t l.castSucc).toNNReal
  have hs0 : s 0 = (t 0).toNNReal := Fin.cons_zero _ _
  have hss : ∀ l : Fin k, s l.succ = (t l.succ - t l.castSucc).toNNReal :=
    fun l => Fin.cons_succ _ _ _
  have hsum : ∀ i : Fin (k + 1), ∑ l ∈ Finset.Iic i, s l = (t i).toNNReal := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have hIic : Finset.Iic (0 : Fin (k + 1)) = {0} := by
        ext j
        simp
      rw [hIic, Finset.sum_singleton, hs0]
    | succ i ih =>
      have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_castSucc_iff]
        exact le_iff_eq_or_lt
      rw [hIic, Finset.sum_insert (by simp), ih, hss,
        ← Real.toNNReal_add (hinc i) (hnn _), sub_add_cancel]
  have hset : {ω | ∀ i, ctmcPath (rateMatrix Λ n) ⊥ ω (t i).toNNReal = x i} =
      {ω | ∀ i, ctmcPath (rateMatrix Λ n) ⊥ ω (∑ l ∈ Finset.Iic i, s l) = x i} := by
    simp only [hsum]
  rw [hset, inputMeasure, (isRateMatrix_rateMatrix Λ n).ctmcInputMeasure_real_ctmcPath_fdd,
    Fin.prod_univ_succ, lambdaFDD, hs0, Real.coe_toNNReal _ ht0, Fin.castSucc_zero, Fin.cons_zero]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [hss, Real.coe_toNNReal _ (hinc l), ← Fin.succ_castSucc, Fin.cons_succ]

/-- At ordered times `0 ≤ t 0 ≤ ⋯ ≤ t k`, the finite-dimensional distributions of the
Λ-coalescent are nonnegative, as every factor is an entry of the transition function of a rate
matrix at a nonnegative time. -/
theorem lambdaFDD_nonneg (n : ℕ) {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) : 0 ≤ lambdaFDD Λ n t x := by
  refine mul_nonneg ((isRateMatrix_rateMatrix Λ n).ctmcTransition_nonneg ht0 _ _)
    (Finset.prod_nonneg fun i _ => (isRateMatrix_rateMatrix Λ n).ctmcTransition_nonneg
      (sub_nonneg.2 (ht (Fin.castSucc_le_succ i))) _ _)

end MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
