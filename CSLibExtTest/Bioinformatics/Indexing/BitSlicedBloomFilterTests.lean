/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.BitSlicedBloomFilter
import Mathlib.Probability.UniformOn

/-!
# Tests for the bit-sliced Bloom filter index

A two-dataset index whose single hash function sends every `1`-mer to bit `0` exhibits a false
positive, a true negative, the absence of false negatives for exact and approximate search, and
the values `V = 0` and `V = 1` of the number of false discoveries for two queries. Two
probability spaces satisfy every hypothesis of `falseDiscoveries_bound`: a Dirac measure with a
sure false positive (`p = 1`), and four fair coins driving the hashes of two query `k`-mers
against two datasets, where the four false-positive events are independent with probability
`p = 1 / 2` each. The final commands audit the axioms of the public theorems.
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

private theorem reports_kFalse_zero : idx.reportsKmer kFalse 0 := by
  rw [Index.reportsKmer_iff_mayContain, Index.filter, BloomFilter.mayContain_insertAll_empty_iff]
  simp [idx]

-- True negative: dataset `1` is empty, so no `k`-mer is reported there.
private theorem not_reports_one (x : Fin 1 → Bool) : ¬ idx.reportsKmer x 1 := by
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

-- The number of false discoveries: the query `{kTrue, kFalse}` shares `kTrue` with dataset `0`
-- and is not reported in dataset `1`, so `V = 0`; the query `{kFalse}` is a false positive in
-- dataset `0` only, so `V = 1`.
example : idx.falseDiscoveries {kTrue, kFalse} = 0 := by
  rw [Index.falseDiscoveries, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  fin_cases j
  · simp [idx] at hj
  · exact not_reports_one kTrue (hj.2 kTrue (by simp))

example : idx.falseDiscoveries {kFalse} = 1 := by
  rw [Index.falseDiscoveries, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases j
  · refine iff_of_true ⟨?_, fun x hx => ?_⟩ (by decide)
    · exact Finset.disjoint_singleton_right.2 (show kFalse ∉ ({kTrue} : Finset _) by decide)
    · rw [Finset.mem_singleton.1 hx]
      exact reports_kFalse_zero
  · exact iff_of_false (fun h => not_reports_one kFalse (h.2 kFalse (by simp))) (by decide)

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
    iIndep.of_subsingleton).2.2.1

-- Six distinct `1`-mers over the alphabet `Fin 6`.
private def km (c : Fin 6) : Fin 1 → Fin 6 := fun _ => c

private theorem km_inj {a b : Fin 6} : km a = km b ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

-- The value `2 b₀ + b₁` of two bits.
private def bitsVal (b₀ b₁ : Bool) : Fin 4 :=
  if b₀ then (if b₁ then 3 else 2) else (if b₁ then 1 else 0)

-- One hash function, driven by four coins `ω`: the `1`-mers `km 0, …, km 3` of the datasets hash
-- to bits `0, 1, 0, 2`, and the query `1`-mers `km 4` and `km 5` to `bitsVal (ω 0) (ω 1)` and
-- `bitsVal (ω 2) (ω 3)`.
private def coinHash (ω : Fin 4 → Bool) (_ : Fin 1) (z : Fin 1 → Fin 6) : Fin 4 :=
  ![0, 1, 0, 2, bitsVal (ω 0) (ω 1), bitsVal (ω 2) (ω 3)] (z 0)

-- Datasets `{km 0, km 1}` and `{km 2, km 3}` set bits `{0, 1}` and `{0, 2}`.
private def coinSets : Fin 2 → Finset (Fin 1 → Fin 6) := ![{km 0, km 1}, {km 2, km 3}]

private def coinQ : Finset (Fin 1 → Fin 6) := {km 4, km 5}

-- Four independent fair coins.
private noncomputable def coinμ : Measure (Fin 4 → Bool) :=
  Measure.pi fun _ => uniformOn Set.univ

private instance : IsProbabilityMeasure coinμ := by
  unfold coinμ
  infer_instance

-- The coin that decides whether query `1`-mer `x` is reported present in dataset `j`.
private def coinIdx (j : Fin 2) (x : Fin 1 → Fin 6) : Fin 4 :=
  if x = km 4 then ⟨j, by omega⟩ else ⟨2 + j, by omega⟩

private theorem coin_event (j : Fin 2) {x : Fin 1 → Fin 6} (hx : x ∈ coinQ) :
    {ω | (Index.mk (coinHash ω) coinSets).reportsKmer x j} = {ω | ω (coinIdx j x) = false} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Index.reportsKmer_iff_mayContain, Index.filter,
    BloomFilter.mayContain_insertAll_empty_iff]
  simp only [coinQ, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> fin_cases j <;>
    simp [coinSets, coinHash, coinIdx, km, km_inj, List.ofFn_succ] <;>
    generalize ω _ = b₀ <;> generalize ω _ = b₁ <;> revert b₀ b₁ <;> decide

private theorem coin_prob (i : Fin 4) : coinμ.real {ω | ω i = false} = 1 / 2 := by
  have h : (Measure.pi fun _ : Fin 4 => uniformOn (Set.univ : Set Bool))
      ((fun ω : Fin 4 → Bool => ω i) ⁻¹' {false}) = uniformOn (Set.univ : Set Bool) {false} :=
    (measurePreserving_eval _ i).measure_preimage (measurableSet_singleton _).nullMeasurableSet
  rw [measureReal_def]
  show ENNReal.toReal ((Measure.pi fun _ : Fin 4 => uniformOn (Set.univ : Set Bool))
    ((fun ω : Fin 4 → Bool => ω i) ⁻¹' {false})) = 1 / 2
  rw [h, uniformOn_univ]
  simp

private theorem coin_indep :
    iIndepSet (fun i : Fin 4 => {ω : Fin 4 → Bool | ω i = false}) coinμ := by
  have hfun := iIndepFun_pi (μ := fun _ : Fin 4 => uniformOn (Set.univ : Set Bool))
    (X := fun _ (b : Bool) => b) fun _ => measurable_id.aemeasurable
  rw [iIndepFun_iff_iIndep] at hfun
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le hfun fun i => MeasurableSpace.generateFrom_le fun t ht => ?_
  rw [Set.mem_singleton_iff.1 ht]
  exact ⟨{false}, measurableSet_singleton _, rfl⟩

-- Every hypothesis of `falseDiscoveries_bound` holds with `p = 1 / 2`: each false-positive event
-- is one coin showing `false`, and the four coins are independent. The bound reads
-- `E[V] ≤ 2 (1 / 2) ^ 2`.
example : ∫ ω, ((Index.mk (coinHash ω) coinSets).falseDiscoveries coinQ : ℝ) ∂coinμ ≤
    ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ Finset.card coinQ := by
  have hinj : Function.Injective fun jx : {j // Disjoint (coinSets j) coinQ} × coinQ =>
      coinIdx jx.1.1 jx.2.1 := by
    rintro ⟨⟨j, hj⟩, ⟨x, hx⟩⟩ ⟨⟨j', hj'⟩, ⟨x', hx'⟩⟩ h
    simp only [coinQ, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> fin_cases j <;> fin_cases j' <;>
      simp_all [coinIdx, km_inj, Fin.ext_iff]
  have hfam : (fun jx : {j // Disjoint (coinSets j) coinQ} × coinQ =>
      {ω | (Index.mk (coinHash ω) coinSets).reportsKmer jx.2.1 jx.1.1}) =
      (fun i : Fin 4 => {ω : Fin 4 → Bool | ω i = false}) ∘
        fun jx : {j // Disjoint (coinSets j) coinQ} × coinQ => coinIdx jx.1.1 jx.2.1 :=
    funext fun jx => coin_event jx.1.1 jx.2.2
  refine (falseDiscoveries_bound coinμ coinHash coinSets coinQ (by norm_num) (by norm_num)
    (fun _ _ _ _ => (Set.toFinite _).measurableSet) (fun j _ x hx => ?_) ?_).2.2.1
  · rw [coin_event j hx, coin_prob]
  · rw [hfam]
    exact coin_indep.precomp hinj

end Cslib.Bioinformatics.Indexing.BitSlicedBloomFilterTests

#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.falseDiscoveries_bound
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsKmer_iff_mayContain
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsKmer_of_mem
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsQuery_of_subset
#print axioms Cslib.Bioinformatics.Indexing.BitSlicedBloomFilter.Index.reportsQueryApprox_of_subset
