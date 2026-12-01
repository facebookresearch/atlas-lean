/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
public import Domains.Biology.PopulationGenetics.Coalescent.Mutation

/-!
# The site frequency spectrum of the partition-valued Λ-coalescent

For a finite measure `Λ` on `[0, 1]`, the Λ-coalescent of a sample of `n` genes is the chain on
the partitions of the sample of
`Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent`, started from the
partition into singletons and driven by i.i.d. steps `ω` of law `inputMeasure Λ n`. While at least
two blocks remain, each block of the current partition is a branch of the genealogical tree, and
a block of `b` genes is a branch that subtends exactly `b` of the `n` sampled genes. With `Y k`
the `k`-th state of the jump chain and `S k` its holding time, the total length of the branches
that subtend exactly `b` genes is

`ℓ_{n,b} = ∑_k #{blocks of Y k with b genes} * S k` (`familyLength`),

the sum running over the `k` with at least two blocks. As for the other branch lengths of
`LambdaPartitionCoalescent`, this is a branch length of the genealogy when the jump chain moves by
mergers and stays at its root once one block remains, which holds for almost every `ω` under
`inputMeasure Λ n`: then `ℓ_{n,b} = ∫₀^τ C_{n,b}(t) dt`, where `C_{n,b}(t)` is the number of blocks
of size `b` at time `t` and `τ` the time at which one block remains, which for `b < n` is the
source's `∫₀^∞ C_{n,b}(t) dt`. This identification is the reading of the model and is not proved
here. In particular `ℓ_{n,1}` is the external length
(`familyLength_one`), the `ℓ_{n,b}` add up to the total length (`sum_familyLength`), and
`ℓ_{n,b} = 0` for `b = 0` and for `b ≥ n` (`familyLength_zero`, `familyLength_eq_zero_of_le`).

Under the infinite-sites model, mutations fall on the tree as a Poisson process of rate `μ` per
unit branch length and each one is carried by the genes that its branch subtends, so the
number `SFS_{n,b}` of mutations carried by exactly `b` genes is the number of mutations on the
branches that subtend `b` genes. Given the genealogy these numbers, for the family sizes
`b < n`, are independent Poisson counts with means `μ ℓ_{n,b}`, since the branches of different
sizes are disjoint parts of the tree (the restriction property of Poisson processes, not proved
here): this is `branchMutationKernel` with the branches of each size taken together, each family
size `b` as one branch class of length `ℓ_{n,b}`.
`familySFSKernel Λ n μ` records the counts as a sequence `ℕ → ℕ`, with `0` at the sizes `b ≥ n`
(where `ℓ_{n,b} = 0`), and `sfsMeasure Λ n μ` is the joint law of the genealogy and of its site
frequency spectrum: a point is `(ω, N)`, with `N b = SFS_{n,b}`. As for
`LambdaPartitionCoalescent.mutationKernel`, an infinite length is read as `0`
(`ENNReal.toNNReal`); the lengths are finite almost surely when the holding times are, for instance
whenever `Λ ≠ 0` (not proved here).

The rate `μ` is the mutation rate per lineage per unit time, that is per unit branch length, as for
`branchMutationKernel` and `LambdaPartitionCoalescent.mutationKernel`. It is `θ / 2` in the
convention `θ = 4Nu` of `Domains/Biology/README.md`, which `LambdaSFS.expectedSFS Λ θ n i`
follows (a rate `μ` here is `θ = 2 μ` there), and it is the `θ` of Kersting, Siri-Jégousse and
Wences.

## Main definitions

* `familyLength Λ n b`: the total length `ℓ_{n,b}` of the branches that subtend exactly `b` of the
  `n` sampled genes.
* `familySFSKernel Λ n μ`: given the genealogy, the site frequency spectrum under infinite-sites
  mutation at rate `μ`.
* `sfsMeasure Λ n μ`: the joint law of the genealogy and of its site frequency spectrum.

## Main results

* `familyLength_one`: `ℓ_{n,1}` is the external length `LambdaPartitionCoalescent.externalLength`.
* `sum_familyLength`: `∑_{b ≤ n} ℓ_{n,b}` is the total length.
* `measurable_familyLength`: `ℓ_{n,b}` is a random variable.
* `map_familySFSKernel_apply`: given the genealogy `ω`, `SFS_{n,b}` is Poisson with mean
  `μ ℓ_{n,b}(ω)`, for every `b`.
* `fst_sfsMeasure`: adding the mutations leaves the law of the genealogy unchanged.

## References

* G. Kersting, A. Siri-Jégousse and A. H. Wences, *Site frequency spectrum of the
  Bolthausen-Sznitman coalescent*, ALEA Lat. Am. J. Probab. Math. Stat. 18 (2021), 1483–1505,
  doi:10.30757/alea.v18-53, Section 3, (3.1) (the definition of `ℓ_{n,b}`); arXiv:1910.01732v1,
  Section 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset unitInterval
open scoped ENNReal NNReal

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent

-- The steps that drive the path process of
-- `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`.
local notation "Steps" n => ℕ → (SamplePartition n → SamplePartition n) × ℝ

variable (Λ : Measure I) [IsFiniteMeasure Λ] {n : ℕ}

/-! ### The family lengths -/

/-- The **total length `ℓ_{n,b}` of the branches that subtend exactly `b` of the `n` sampled
genes**, for the Λ-coalescent driven by the steps `ω`. While the jump chain sits at its `k`-th
state `Y k` (`ProbabilityTheory.ctmcJumpChain`), for the holding time `S k`
(`ProbabilityTheory.ctmcHoldingTime`), each block of `Y k` with `b` genes is a branch subtending
those `b` genes, so `ℓ_{n,b} = ∑_k #{B ∈ (Y k).parts | #B = b} * S k`, the sum over the `k` for
which `Y k` has at least two blocks (the tree ends at its root). The value is in `ℝ≥0∞`; a
holding time is `∞` at a state the chain never leaves. The sum is defined for every `ω`; as for
`LambdaPartitionCoalescent.totalLength`, it is a branch length of the genealogy for almost every
`ω` under `inputMeasure Λ n`, and then, for `b < n`, `ℓ_{n,b} = ∫₀^∞ C_{n,b}(t) dt` with
`C_{n,b}(t)` the number of blocks of size `b` at time `t` (the reading of the model, not proved
here). For `b = 1` it is the external length (`familyLength_one`), and for `b ≥ n` it is `0`
(`familyLength_eq_zero_of_le`). -/
def familyLength (n b : ℕ) (ω : Steps n) : ℝ≥0∞ :=
  ∑' k, if 2 ≤ #(ctmcJumpChain ⊥ ω k).parts then
    (#{B ∈ (ctmcJumpChain ⊥ ω k).parts | #B = b} : ℝ≥0∞) *
      ctmcHoldingTime (rateMatrix Λ n) ⊥ ω k else 0

/-- The branches that subtend exactly one gene are the external branches: `ℓ_{n,1}` is the
external length. -/
theorem familyLength_one (n : ℕ) : familyLength Λ n 1 = externalLength Λ n :=
  rfl

/-- No branch subtends no gene: `ℓ_{n,0} = 0`. -/
theorem familyLength_zero (n : ℕ) (ω : Steps n) : familyLength Λ n 0 ω = 0 := by
  refine tsum_eq_zero_iff.2 fun k => ?_
  split_ifs
  · suffices h : #{B ∈ (ctmcJumpChain ⊥ ω k).parts | #B = 0} = 0 by
      rw [h, Nat.cast_zero, zero_mul]
    exact card_eq_zero.2 (filter_eq_empty_iff.2 fun B hB hB0 =>
      ((ctmcJumpChain ⊥ ω k).nonempty_of_mem_parts hB).ne_empty (card_eq_zero.1 hB0))
  · rfl

/-- While at least two blocks remain, no block holds all the `n` genes: no branch below the root
subtends `b ≥ n` genes, so `ℓ_{n,b} = 0`. -/
theorem familyLength_eq_zero_of_le {b : ℕ} (hb : n ≤ b) (ω : Steps n) :
    familyLength Λ n b ω = 0 := by
  refine tsum_eq_zero_iff.2 fun k => ?_
  split_ifs with h
  · set π := ctmcJumpChain ⊥ ω k
    suffices hB : #{B ∈ π.parts | #B = b} = 0 by rw [hB, Nat.cast_zero, zero_mul]
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun B hB hBb => ?_)
    obtain ⟨B', hB', hne⟩ := exists_mem_ne (by omega : 1 < #π.parts) B
    have h1 := card_pos.2 (π.nonempty_of_mem_parts hB')
    have hsum := π.sum_card_parts
    rw [card_univ, Fintype.card_fin] at hsum
    have hle : #B + #B' ≤ ∑ i ∈ π.parts, #i := by
      rw [← sum_pair hne.symm]
      exact sum_le_sum_of_subset (insert_subset hB (singleton_subset_iff.2 hB'))
    omega
  · rfl

/-- The family lengths add up to the total length: every block of a partition of the `n` genes
has between `1` and `n` genes, so `∑_{b ≤ n} ℓ_{n,b} = L`. -/
theorem sum_familyLength (n : ℕ) (ω : Steps n) :
    ∑ b ∈ range (n + 1), familyLength Λ n b ω = totalLength Λ n ω := by
  simp only [familyLength, totalLength]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun k => ?_
  split_ifs with h
  · rw [← sum_mul]
    congr 1
    set π := ctmcJumpChain ⊥ ω k
    have hmaps : (π.parts : Set (Finset (Fin n))).MapsTo (fun B => #B) (range (n + 1)) := by
      intro B _
      have := card_le_univ B
      rw [Fintype.card_fin] at this
      simpa [Nat.lt_succ_iff] using this
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  · rw [sum_const_zero]

/-- The family length `ℓ_{n,b}` is a measurable function of the steps. -/
theorem measurable_familyLength (n b : ℕ) : Measurable (familyLength Λ n b) := by
  refine Measurable.tsum fun k => ?_
  have hY := measurable_ctmcJumpChain (ι := SamplePartition n) ⊥ k
  refine Measurable.ite ?_ ?_ measurable_const
  · exact hY (DiscreteMeasurableSpace.forall_measurableSet {π : SamplePartition n | 2 ≤ #π.parts})
  · exact ((Measurable.of_discrete (f := fun π : SamplePartition n =>
      (#{B ∈ π.parts | #B = b} : ℝ≥0∞))).comp hY).mul (measurable_ctmcHoldingTime ⊥ k)

/-! ### The site frequency spectrum -/

/-- A vector of counts indexed by the family sizes `b < n`, extended by `0` to all `b`. -/
def extendCounts (n : ℕ) (N : Fin n → ℕ) (b : ℕ) : ℕ :=
  if h : b < n then N ⟨b, h⟩ else 0

/-- `extendCounts n` is measurable: each coordinate of its value is a coordinate of the vector, or
the constant `0`. -/
theorem measurable_extendCounts (n : ℕ) : Measurable (extendCounts n) := by
  refine measurable_pi_iff.2 fun b => ?_
  by_cases h : b < n
  · simpa [extendCounts, h] using measurable_pi_apply (⟨b, h⟩ : Fin n)
  · simp [extendCounts, h]

/-- The family lengths `ℓ_{n,b}` for the sizes `b < n`, read in `ℝ≥0` (an infinite length is read
as `0`, `ENNReal.toNNReal`), depend measurably on the steps. -/
theorem measurable_familyLength_toNNReal (n : ℕ) :
    Measurable fun (ω : Steps n) (b : Fin n) => (familyLength Λ n b ω).toNNReal :=
  measurable_pi_iff.2 fun b => (measurable_familyLength Λ n b).ennreal_toNNReal

/-- The **site frequency spectrum under infinite-sites mutation at rate `μ`**, given the steps
`ω` driving the Λ-coalescent of `n` genes: independent Poisson counts `SFS_{n,b}` with means
`μ * (familyLength Λ n b ω).toNNReal` for the family sizes `b < n` (`branchMutationKernel`, with
the branches that subtend `b` genes as one branch class of length `ℓ_{n,b}`), recorded as a
sequence `N : ℕ → ℕ` with `N b = SFS_{n,b}`, and `N b = 0` for `b ≥ n`. When mutations fall on the
tree as a Poisson process of rate `μ` per unit branch length and each is carried by the genes its
branch subtends, `N b` is the number of mutations carried by exactly `b` genes: the branches of
different sizes are disjoint parts of the tree, so these numbers are independent Poisson counts
with means `μ ℓ_{n,b}` given the tree (the reading of the model, not proved here). An infinite
length (`ENNReal.toNNReal` reads it as `0`) receives no mutation; the lengths are finite almost
surely when the holding times are. -/
def familySFSKernel (n : ℕ) (μ : ℝ≥0) : Kernel (Steps n) (ℕ → ℕ) :=
  (branchMutationKernel μ (fun ω (b : Fin n) => (familyLength Λ n b ω).toNNReal)
    (measurable_familyLength_toNNReal Λ n)).map (extendCounts n)

instance (n : ℕ) (μ : ℝ≥0) : IsMarkovKernel (familySFSKernel Λ n μ) := by
  unfold familySFSKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_extendCounts n)

/-- **The site frequency spectrum given the genealogy.** Given the steps `ω`, the number
`SFS_{n,b}` of mutations carried by exactly `b` genes is Poisson with mean `μ ℓ_{n,b}(ω)` (an
infinite length read as `0`), for every `b`; for `b ≥ n` this is the law `Po(0) = δ₀`, since
then `ℓ_{n,b} = 0`. -/
theorem map_familySFSKernel_apply (n : ℕ) (μ : ℝ≥0) (ω : Steps n) (b : ℕ) :
    (familySFSKernel Λ n μ ω).map (fun N => N b) =
      poissonMeasure (μ * (familyLength Λ n b ω).toNNReal) := by
  rw [familySFSKernel, Kernel.map_apply _ (measurable_extendCounts n),
    Measure.map_map (measurable_pi_apply b) (measurable_extendCounts n), branchMutationKernel,
    Kernel.comap_apply, piPoissonKernel_apply]
  by_cases h : b < n
  · have hf : (fun N => N b) ∘ extendCounts n = fun N : Fin n → ℕ => N ⟨b, h⟩ := by
      funext N
      simp [extendCounts, h]
    rw [hf, (measurePreserving_eval (fun i : Fin n =>
      poissonMeasure (μ * (familyLength Λ n i ω).toNNReal)) ⟨b, h⟩).map_eq]
  · have hf : (fun N => N b) ∘ extendCounts n = fun _ : Fin n → ℕ => (0 : ℕ) := by
      funext N
      simp [extendCounts, h]
    rw [hf, Measure.map_const, measure_univ, one_smul,
      familyLength_eq_zero_of_le Λ (not_lt.1 h), ENNReal.toNNReal_zero, mul_zero,
      poissonMeasure_zero]

/-- The steps `ω` driving the Λ-coalescent of `n` genes (`inputMeasure Λ n`) together with, given
them, the site frequency spectrum of `familySFSKernel Λ n μ`; a point is `(ω, N)`, with `N b` the
number `SFS_{n,b}` of mutations carried by exactly `b` genes. When the family lengths are finite
almost surely under `inputMeasure Λ n`, it is the joint law of the genealogy and of its site
frequency spectrum under infinite-sites mutation at rate `μ` per unit branch length (the reading
of `familySFSKernel`, not proved here). -/
def sfsMeasure (n : ℕ) (μ : ℝ≥0) : Measure ((Steps n) × (ℕ → ℕ)) :=
  inputMeasure Λ n ⊗ₘ familySFSKernel Λ n μ

instance (n : ℕ) (μ : ℝ≥0) : IsProbabilityMeasure (sfsMeasure Λ n μ) := by
  unfold sfsMeasure
  infer_instance

/-- Adding the mutations leaves the law of the genealogy unchanged: the first marginal of
`sfsMeasure Λ n μ` is `inputMeasure Λ n`. -/
theorem fst_sfsMeasure (n : ℕ) (μ : ℝ≥0) : (sfsMeasure Λ n μ).fst = inputMeasure Λ n :=
  Measure.fst_compProd _ _

end Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionSFS
