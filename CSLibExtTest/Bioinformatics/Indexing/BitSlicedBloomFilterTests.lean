/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.BitSlicedBloomFilter

/-!
# Tests for the bit-sliced Bloom filter index

A two-dataset index whose single hash function sends every `1`-mer to bit `0` exhibits a false
positive, a true negative, and the absence of false negatives for exact and approximate search.
A one-dataset index on a Dirac probability space satisfies every hypothesis of
`falseDiscoveries_bound`, with a false positive that occurs surely, so the hypotheses are not
contradictory. The final commands audit the axioms of the public theorems.
-/

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.BitSlicedBloomFilterTests

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter MeasureTheory
  ProbabilityTheory

private def kTrue : Fin 1 → Bool := fun _ => true
private def kFalse : Fin 1 → Bool := fun _ => false

-- Two datasets, `{kTrue}` and `∅`; the only hash function sends every `1`-mer to bit `0`.
private def idx : Index Bool 1 2 1 2 where
  hash := fun _ _ => 0
  kmers := ![{kTrue}, ∅]

-- No false negative: the `k`-mer of dataset `0` is reported there.
example : idx.reportsKmer kTrue 0 := idx.reportsKmer_of_mem (by simp [idx])

-- False positive: `kFalse` is absent from dataset `0` but collides with `kTrue`.
example : kFalse ∉ idx.kmers 0 := by simp [idx]; decide

example : idx.reportsKmer kFalse 0 := by
  rw [Index.reportsKmer_iff_mayContain, Index.filter, BloomFilter.mayContain_insertAll_empty_iff]
  simp [idx]

-- True negative: dataset `1` is empty, so no `k`-mer is reported there.
example (x : Fin 1 → Bool) : ¬ idx.reportsKmer x 1 := by
  rw [Index.reportsKmer_iff_mayContain, Index.filter, BloomFilter.mayContain_insertAll_empty_iff]
  simp [idx]

-- Entry `(0, 0)` of the bit matrix is set.
example : idx.matrix 0 0 = true := by
  have := (idx.reportsKmer_of_mem (x := kTrue) (j := 0) (by simp [idx])) 0
  simpa [idx] using this

-- Exact and approximate search report a query contained in a dataset.
example : idx.reportsQuery {kTrue} 0 := idx.reportsQuery_of_subset (by simp [idx])

example : idx.reportsQueryApprox (1 / 2) {kTrue} 0 :=
  idx.reportsQueryApprox_of_subset (by simp [idx]) (by norm_num)

-- Any family of events indexed by a subsingleton is mutually independent.
private theorem iIndepSet_of_subsingleton {ι Ω : Type} [Subsingleton ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : ι → Set Ω) (hf : ∀ i, MeasurableSet (f i)) :
    iIndepSet f μ := by
  rw [iIndepSet_iff_meas_biInter hf]
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · obtain rfl : s = {i} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => Subsingleton.elim j i⟩
    simp

-- One dataset `{kTrue}`, on which the query `{kFalse}` is a false positive.
private def idx1 : Index Bool 1 2 1 1 where
  hash := fun _ _ => 0
  kmers := ![{kTrue}]

private instance : Subsingleton
    ({j : Fin 1 // Disjoint (idx1.kmers j) {kFalse}} × ({kFalse} : Finset (Fin 1 → Bool))) :=
  ⟨fun a b => Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext ((Finset.mem_singleton.1 a.2.2).trans (Finset.mem_singleton.1 b.2.2).symm))⟩

-- The hypotheses of `falseDiscoveries_bound` hold on the Dirac measure at the one outcome,
-- with `p = 1`, and its bound `E[V] ≤ N p ^ |Q|` follows.
example : ∫ ω, ((Index.mk ((fun _ : Unit => idx1.hash) ω) idx1.kmers).falseDiscoveries
      {kFalse} : ℝ) ∂(Measure.dirac ()) ≤
      ((1 : ℕ) : ℝ) * (1 : ℝ) ^ Finset.card ({kFalse} : Finset (Fin 1 → Bool)) :=
  (falseDiscoveries_bound (Measure.dirac ()) (fun _ : Unit => idx1.hash) idx1.kmers {kFalse}
    zero_le_one le_rfl (fun _ _ _ _ => MeasurableSet.of_discrete)
    (fun _ _ _ _ => measureReal_le_one)
    (iIndepSet_of_subsingleton _ fun _ => MeasurableSet.of_discrete)).2.2.1

end Cslib.Bioinformatics.Indexing.BitSlicedBloomFilterTests

#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.falseDiscoveries_bound
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsKmer_iff_mayContain
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsKmer_of_mem
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsQuery_of_subset
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsQueryApprox_of_subset
