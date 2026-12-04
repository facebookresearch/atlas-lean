/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BloomFilterFalsePositive
public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cascading Bloom filters for de Bruijn graph nodes

K. Salikhov, G. Sacomoto and G. Kucherov store the nodes of a de Bruijn graph, a finite set `T₀`
of `k`-mers, in a cascade of Bloom filters. The filter `B₁` stores `T₀`; the critical false
positives `T₁` are the potential neighbours of nodes (the words obtained by deleting the first or
the last letter of a node and adding a letter at the other end) that `B₁` accepts but that are no
nodes; for `i ≥ 2` the filter `Bᵢ` stores `Tᵢ₋₁`, and `Tᵢ` is the set of elements of `Tᵢ₋₂` that
`Bᵢ` accepts. A query for a node or a potential neighbour `u` asks `B₁, B₂, …` in turn: if `Bᵢ₊₁`
is the first filter that rejects `u`, then `u` is a node exactly when `i` is odd (Lemma 1). A
cascade truncated after `t` filters stores `Tₜ` explicitly and answers a query that passes all
`t` filters by a lookup in `Tₜ`.

The filters are Bloom filters of `CSLibExt` (`Cslib.Algorithms.Lean.BloomFilter`): a filter
storing a finite set is the empty filter into which every element of the set has been inserted
once, in any order (`storeSet`, `storeSet_eq_insertAll`). The filter `Bᵢ₊₁` has its own number of
bits and its own list of hash functions (`CascadeHashes`). The de Bruijn graph of `T₀` is the
node-centric graph `deBruijnAdj T₀` of `CSLibExt`: `u → v` when the length-`(k - 1)` suffix of
`u` is the length-`(k - 1)` prefix of `v`.

## Indexing

Lists start at `0`: `cascadeSet H T₀ nbhd i` is the set `Tᵢ` and `cascadeFilter H T₀ nbhd i` is
the filter `Bᵢ₊₁`, which stores `Tᵢ`. The cascade is defined for any finite set `T₀` with
decidable equality and any neighbourhood map `nbhd`; the de Bruijn graph instance takes words
over a finite alphabet and `nbhd = potentialNeighbors`.

## Main definitions

* `storeSet`: the Bloom filter with given hash functions that stores a finite set.
* `CascadeHashes`, `criticalFalsePositives`, `cascadeSet` and `cascadeFilter`: the sets `Tᵢ`
  and the filters `Bᵢ₊₁` of the cascade.
* `queryFrom` and `query`: the query procedure of Lemma 1, truncated after `t` filters.
* `rightExtensions`, `leftExtensions` and `potentialNeighbors`: the potential neighbours of a
  word.
* `fpBase`: the base `c = (1 / 2) ^ log 2 ≈ 0.6185` of the false-positive rate `c ^ r` of a Bloom
  filter with `r` bits per stored element and the optimal number of hash functions.
* `estimatedSize` and `filterBits`: the source's estimates of `|Tᵢ| / |T₀|` and of the bits of
  `Bᵢ₊₁` per node.

## Main results

* `mayContain_storeSet_of_mem`: a Bloom filter accepts every element it stores.
* `disjoint_cascadeSet_zero_one`, `cascadeSet_add_two_subset`, `cascadeSet_two_mul_subset` and
  `cascadeSet_two_mul_add_one_subset`: `T₀ ∩ T₁ = ∅`, `T₀ ⊇ T₂ ⊇ T₄ ⊇ ⋯` and
  `T₁ ⊇ T₃ ⊇ T₅ ⊇ ⋯`.
* `mem_cascadeSet_or_mem_cascadeSet`: a node or a potential neighbour of a node that passes
  `B₁, …, Bᵢ₊₁` lies in `Tᵢ ∪ Tᵢ₊₁`.
* `mem_iff_odd_of_first_reject` (Lemma 1): if `Bᵢ₊₁` is the first filter that rejects a node or a
  potential neighbour `u` of a node, then `u ∈ T₀` if and only if `i` is odd.
* `query_eq_decide`: the cascade truncated after `t` filters, with `Tₜ` stored explicitly, answers
  every query for a node or a potential neighbour of a node correctly.
* `card_potentialNeighbors_le`: a word has at most `2 |Σ|` potential neighbours, eight for DNA.
* `deBruijnAdj_iff_query_right` and `deBruijnAdj_iff_query_left`: for a set `T₀` of `k`-mers with
  `k ≥ 1`, the truncated cascade gives the out- and in-neighbours of every node in the de Bruijn
  graph of `T₀`, so it represents the graph for traversal.
* `expApprox_at_optimum_eq_fpBase_rpow` and `fpBase_mem_Ioo`: at the optimal number of hash
  functions, the exponential approximation of the false-positive rate of a Bloom filter with
  `r = m / n` bits per element is `c ^ r`, and `0.6185 < c < 0.6186`.
* `hasSum_filterBits_const` and `hasSum_filterBits_two` (Eqs. (3) and (4)): under the source's
  size estimates, an infinite cascade with `e` non-node extensions per node uses
  `(1 + e c ^ r) r / (1 - c ^ r)` bits per node when every filter has `r` bits per stored element,
  and `r₁ + r (e c ^ r₁ + c ^ r) / (1 - c ^ r)` when `B₁` has `r₁` and every later filter `r`.

## Not formalized

The memory results restate the source's estimates: `|T₁| = e c ^ r₁ |T₀|` and
`|Tᵢ| = c ^ rᵢ |Tᵢ₋₂|` for `i ≥ 2` are assumptions, not consequences of a probability model of
the hash functions. The numerical optima (about `8.45` bits per node at `r ≈ 5.464`, and about
`7.93` bits with `r₁ ≈ 4.41` and `rᵢ ≈ 1.44` for `i > 1`), the memory of truncated cascades
(Tables 1 and 2), the distribution of queries among the filters (Tables 3 and 4) and the
construction algorithm are not formalized.

## References

* K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the memory
  usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections
  "Preliminaries", "Cascading Bloom filter" (Lemma 1), "Memory and time usage" (Eq. (3)) and
  "Using different values of r for different filters" (Eq. (4)).
  https://doi.org/10.1186/1748-7188-9-2
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.CascadingBloomFilter

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Assembly.DeBruijn (kmerEdge)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (deBruijnAdj)

section Store

variable {α : Type*} {m : ℕ}

-- Insertion keeps the hash functions.
private theorem hashes_insert (F : BloomFilter α m) (x : α) : (F.insert x).hashes = F.hashes :=
  rfl

-- Two Bloom filters with the same hash functions and the same bits are equal.
private theorem bloomFilter_ext {F G : BloomFilter α m} (hh : F.hashes = G.hashes)
    (hb : F.bits = G.bits) : F = G := by
  cases F
  cases G
  cases hh
  cases hb
  rfl

/-- **Bloom filter insertions commute.** For a Bloom filter `F` and elements `x` and `y`,
inserting `x` and then `y` gives the same filter as inserting `y` and then `x`. -/
theorem insert_insert_comm (F : BloomFilter α m) (x y : α) :
    (F.insert x).insert y = (F.insert y).insert x := by
  refine bloomFilter_ext rfl (Vector.ext fun i hi => Bool.eq_iff_iff.mpr ?_)
  have h1 := BloomFilter.bit_insert_iff (F.insert x) y ⟨i, hi⟩
  have h2 := BloomFilter.bit_insert_iff (F.insert y) x ⟨i, hi⟩
  have h3 := BloomFilter.bit_insert_iff F x ⟨i, hi⟩
  have h4 := BloomFilter.bit_insert_iff F y ⟨i, hi⟩
  simp only [Fin.getElem_fin, hashes_insert] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact or_right_comm

instance : RightCommutative (BloomFilter.insert (α := α) (m := m)) := ⟨insert_insert_comm⟩

/-- **Bloom filter storing a finite set.** For a list `hashes` of hash functions
`α → {0, …, m - 1}` and a finite set `S ⊆ α`, `storeSet hashes S` is the Bloom filter with these
hash functions obtained from the empty filter by inserting every element of `S`. Insertions
commute (`insert_insert_comm`), so the order of the insertions does not matter.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
def storeSet (hashes : List (α → Fin m)) (S : Finset α) : BloomFilter α m :=
  S.val.foldl BloomFilter.insert (BloomFilter.empty hashes)

/-- **A stored set is inserted element by element.** For every list `l` that lists each element of
a finite set `S` exactly once, in any order, the Bloom filter that stores `S` is the empty filter
after inserting the elements of `l` one after another. -/
theorem storeSet_eq_insertAll (hashes : List (α → Fin m)) {S : Finset α} {l : List α}
    (hl : (l : Multiset α) = S.val) :
    storeSet hashes S = (BloomFilter.empty hashes).insertAll l := by
  rw [storeSet, ← hl, Multiset.coe_foldl]
  rfl

/-- **Membership query of a stored set.** The Bloom filter with hash functions `hashes` that
stores `S` accepts `y` if and only if, for every hash function `h`, some element `x ∈ S` and some
hash function `h'` satisfy `h' x = h y`. -/
theorem mayContain_storeSet_iff (hashes : List (α → Fin m)) (S : Finset α) (y : α) :
    (storeSet hashes S).mayContain y = true ↔ ∀ h ∈ hashes, ∃ x ∈ S, ∃ h' ∈ hashes, h' x = h y := by
  rw [storeSet_eq_insertAll hashes (Finset.coe_toList S),
    BloomFilter.mayContain_insertAll_empty_iff]
  simp only [Finset.mem_toList]

/-- **A Bloom filter has no false negatives.** The Bloom filter that stores a finite set `S`
accepts every element of `S`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem mayContain_storeSet_of_mem (hashes : List (α → Fin m)) {S : Finset α} {x : α}
    (hx : x ∈ S) : (storeSet hashes S).mayContain x = true :=
  (mayContain_storeSet_iff hashes S x).2 fun h hh => ⟨x, hx, h, hh, rfl⟩

end Store

/-- **Hash functions of a cascade of Bloom filters.** For every `i : ℕ`, the filter `Bᵢ₊₁` of a
cascade has `bits i` bits and the list `hashes i` of hash functions `α → {0, …, bits i - 1}`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
structure CascadeHashes (α : Type*) where
  /-- The number of bits of the filter `Bᵢ₊₁`. -/
  bits : ℕ → ℕ
  /-- The hash functions of the filter `Bᵢ₊₁`. -/
  hashes : (i : ℕ) → List (α → Fin (bits i))

section Cascade

variable {α : Type*} [DecidableEq α] (H : CascadeHashes α) (T₀ : Finset α)
  (nbhd : α → Finset α)

/-- **Critical false positives.** For a finite set `T₀` of nodes and a map `nbhd` that sends a
node to its potential neighbours, the critical false positives are the potential neighbours of
nodes that the filter `B₁`, which stores `T₀`, accepts but that do not belong to `T₀`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
def criticalFalsePositives : Finset α :=
  (T₀.biUnion nbhd).filter fun v => (storeSet (H.hashes 0) T₀).mayContain v = true ∧ v ∉ T₀

/-- **Sets of a cascading Bloom filter.** `cascadeSet H T₀ nbhd i` is the set `Tᵢ`: `T₀` is the
set of nodes, `T₁` is the set of critical false positives, and for `i ≥ 0` the set `Tᵢ₊₂` consists
of the elements of `Tᵢ` that the filter `Bᵢ₊₂`, which stores `Tᵢ₊₁`, accepts.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
def cascadeSet : ℕ → Finset α
  | 0 => T₀
  | 1 => criticalFalsePositives H T₀ nbhd
  | i + 2 => (cascadeSet i).filter fun v =>
      (storeSet (H.hashes (i + 1)) (cascadeSet (i + 1))).mayContain v = true

/-- **Filters of a cascading Bloom filter.** `cascadeFilter H T₀ nbhd i` is the filter `Bᵢ₊₁`:
the Bloom filter with `H.bits i` bits and the hash functions `H.hashes i` that stores `Tᵢ`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
def cascadeFilter (i : ℕ) : BloomFilter α (H.bits i) :=
  storeSet (H.hashes i) (cascadeSet H T₀ nbhd i)

/-- **Querying a truncated cascade from a given filter.** `queryFrom H T₀ nbhd u i n` asks the
filters `Bᵢ₊₁, …, Bᵢ₊ₙ` in turn whether they accept `u`. If `Bⱼ₊₁` is the first of them that
rejects `u`, the answer is whether `j` is odd; if all of them accept `u`, the answer is whether
`u ∈ Tᵢ₊ₙ` holds exactly when `i + n` is even.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", Lemma 1 and the paragraphs after it.
https://doi.org/10.1186/1748-7188-9-2 -/
def queryFrom (u : α) : ℕ → ℕ → Bool
  | i, 0 => decide (u ∈ cascadeSet H T₀ nbhd i ↔ Even i)
  | i, n + 1 =>
      if (cascadeFilter H T₀ nbhd i).mayContain u then queryFrom u (i + 1) n else decide (Odd i)

/-- **Querying a cascade truncated after `t` filters.** `query H T₀ nbhd t u` asks `B₁, …, Bₜ`
in turn whether they accept `u`. If `Bᵢ₊₁` is the first filter that rejects `u`, the answer is
whether `i` is odd; if all `t` filters accept `u`, the answer is read from the explicitly stored
set `Tₜ`: whether `u ∈ Tₜ` holds exactly when `t` is even.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", Lemma 1 and the paragraphs after it.
https://doi.org/10.1186/1748-7188-9-2 -/
def query (t : ℕ) (u : α) : Bool :=
  queryFrom H T₀ nbhd u 0 t

theorem cascadeSet_zero : cascadeSet H T₀ nbhd 0 = T₀ := rfl

theorem cascadeSet_one : cascadeSet H T₀ nbhd 1 = criticalFalsePositives H T₀ nbhd := rfl

theorem cascadeSet_add_two (i : ℕ) :
    cascadeSet H T₀ nbhd (i + 2) =
      (cascadeSet H T₀ nbhd i).filter fun v => (cascadeFilter H T₀ nbhd (i + 1)).mayContain v :=
  rfl

/-- **The cascade sets decrease every two steps.** For every `i`, `Tᵢ₊₂ ⊆ Tᵢ`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem cascadeSet_add_two_subset (i : ℕ) :
    cascadeSet H T₀ nbhd (i + 2) ⊆ cascadeSet H T₀ nbhd i :=
  Finset.filter_subset _ _

/-- **Even cascade sets consist of nodes.** For every `j`, `T₂ⱼ ⊆ T₀`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem cascadeSet_two_mul_subset (j : ℕ) : cascadeSet H T₀ nbhd (2 * j) ⊆ T₀ := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact (cascadeSet_add_two_subset H T₀ nbhd (2 * j)).trans ih

/-- **Odd cascade sets consist of critical false positives.** For every `j`, `T₂ⱼ₊₁ ⊆ T₁`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem cascadeSet_two_mul_add_one_subset (j : ℕ) :
    cascadeSet H T₀ nbhd (2 * j + 1) ⊆ cascadeSet H T₀ nbhd 1 := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact (cascadeSet_add_two_subset H T₀ nbhd (2 * j + 1)).trans ih

/-- **Nodes are no critical false positives.** `T₀ ∩ T₁ = ∅`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem disjoint_cascadeSet_zero_one : Disjoint T₀ (cascadeSet H T₀ nbhd 1) := by
  rw [Finset.disjoint_left]
  intro v hv hv1
  exact (Finset.mem_filter.1 hv1).2.2 hv

/-- **Membership in a cascade set decides membership in the node set.** If `u ∈ Tᵢ`, then `u` is
a node if and only if `i` is even.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", proof of Lemma 1.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem mem_iff_even_of_mem_cascadeSet {i : ℕ} {u : α} (hu : u ∈ cascadeSet H T₀ nbhd i) :
    u ∈ T₀ ↔ Even i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact iff_of_true (cascadeSet_two_mul_subset H T₀ nbhd j hu) (even_two_mul j)
  · have h1 := cascadeSet_two_mul_add_one_subset H T₀ nbhd j hu
    refine iff_of_false (fun h0 => ?_) (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))
    exact Finset.disjoint_left.1 (disjoint_cascadeSet_zero_one H T₀ nbhd) h0 h1

/-- **Consecutive cascade sets are disjoint.** For every `i`, `Tᵢ ∩ Tᵢ₊₁ = ∅`: the elements of
`Tᵢ₊₁`, which the filter `Bᵢ₊₁` storing `Tᵢ` accepts, do not belong to `Tᵢ`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem disjoint_cascadeSet_succ (i : ℕ) :
    Disjoint (cascadeSet H T₀ nbhd i) (cascadeSet H T₀ nbhd (i + 1)) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  have h := (mem_iff_even_of_mem_cascadeSet H T₀ nbhd hu).symm.trans
    (mem_iff_even_of_mem_cascadeSet H T₀ nbhd hu')
  rw [Nat.even_add_one] at h
  exact iff_not_self h

/-- **A rejected word is not in the stored set.** If the filter `Bᵢ₊₁` rejects `u`, then
`u ∉ Tᵢ`: Bloom filters have no false negatives.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", proof of Lemma 1.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem not_mem_cascadeSet_of_mayContain_eq_false {i : ℕ} {u : α}
    (hu : (cascadeFilter H T₀ nbhd i).mayContain u = false) : u ∉ cascadeSet H T₀ nbhd i := by
  intro h
  rw [cascadeFilter, mayContain_storeSet_of_mem _ h] at hu
  exact absurd hu (by decide)

/-- **A queried word that passes the first filters lies in two consecutive sets.** Let `u` be a
node or a potential neighbour of a node. If the filters `B₁, …, Bᵢ₊₁` all accept `u`, then
`u ∈ Tᵢ ∪ Tᵢ₊₁`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", proof of Lemma 1.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem mem_cascadeSet_or_mem_cascadeSet {u : α} (hu : u ∈ T₀ ∪ T₀.biUnion nbhd) :
    ∀ i : ℕ, (∀ j ≤ i, (cascadeFilter H T₀ nbhd j).mayContain u = true) →
      u ∈ cascadeSet H T₀ nbhd i ∨ u ∈ cascadeSet H T₀ nbhd (i + 1)
  | 0, hpass => by
      by_cases h0 : u ∈ T₀
      · exact Or.inl h0
      · refine Or.inr ?_
        change u ∈ criticalFalsePositives H T₀ nbhd
        refine Finset.mem_filter.2 ⟨?_, hpass 0 le_rfl, h0⟩
        rcases Finset.mem_union.1 hu with h | h
        · exact absurd h h0
        · exact h
  | i + 1, hpass => by
      rcases mem_cascadeSet_or_mem_cascadeSet hu i (fun j hj => hpass j (by omega)) with h | h
      · refine Or.inr ?_
        rw [show i + 1 + 1 = i + 2 from rfl, cascadeSet_add_two]
        exact Finset.mem_filter.2 ⟨h, hpass (i + 1) le_rfl⟩
      · exact Or.inl h

/-- **Membership of a queried word that passes the first filters.** Let `u` be a node or a
potential neighbour of a node that the filters `B₁, …, Bᵢ` all accept. If `u ∉ Tᵢ`, then `u` is
a node if and only if `i` is odd.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", proof of Lemma 1.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem mem_iff_odd_of_not_mem_cascadeSet {i : ℕ} {u : α} (hu : u ∈ T₀ ∪ T₀.biUnion nbhd)
    (hpass : ∀ j < i, (cascadeFilter H T₀ nbhd j).mayContain u = true)
    (hnot : u ∉ cascadeSet H T₀ nbhd i) : u ∈ T₀ ↔ Odd i := by
  cases i with
  | zero => exact iff_of_false hnot (by decide)
  | succ i =>
      rcases mem_cascadeSet_or_mem_cascadeSet H T₀ nbhd hu i
          (fun j hj => hpass j (Nat.lt_succ_of_le hj)) with h | h
      · rw [mem_iff_even_of_mem_cascadeSet H T₀ nbhd h, ← Nat.not_even_iff_odd, Nat.even_add_one,
          not_not]
      · exact absurd h hnot

/-- **Correctness of the cascading Bloom filter (Lemma 1).** Let `u` be a node or a potential
neighbour of a node, and let `Bᵢ₊₁` be the first filter of the cascade that rejects `u`: the
filters `B₁, …, Bᵢ` accept `u` and `Bᵢ₊₁` rejects it (`i = 0` when `B₁` rejects `u`). Then `u` is
a node if and only if `i` is odd.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", Lemma 1.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem mem_iff_odd_of_first_reject {i : ℕ} {u : α} (hu : u ∈ T₀ ∪ T₀.biUnion nbhd)
    (hpass : ∀ j < i, (cascadeFilter H T₀ nbhd j).mayContain u = true)
    (hreject : (cascadeFilter H T₀ nbhd i).mayContain u = false) : u ∈ T₀ ↔ Odd i :=
  mem_iff_odd_of_not_mem_cascadeSet H T₀ nbhd hu hpass
    (not_mem_cascadeSet_of_mayContain_eq_false H T₀ nbhd hreject)

-- Correctness of `queryFrom` after the filters `B₁, …, Bᵢ` have accepted `u`.
private theorem queryFrom_eq_decide {u : α} (hu : u ∈ T₀ ∪ T₀.biUnion nbhd) :
    ∀ (n i : ℕ), (∀ j < i, (cascadeFilter H T₀ nbhd j).mayContain u = true) →
      queryFrom H T₀ nbhd u i n = decide (u ∈ T₀)
  | 0, i, hpass => by
      rw [queryFrom]
      refine decide_eq_decide.2 ?_
      by_cases h : u ∈ cascadeSet H T₀ nbhd i
      · rw [mem_iff_even_of_mem_cascadeSet H T₀ nbhd h]
        exact iff_true_left h
      · rw [mem_iff_odd_of_not_mem_cascadeSet H T₀ nbhd hu hpass h, ← Nat.not_even_iff_odd]
        exact iff_false_left h
  | n + 1, i, hpass => by
      rw [queryFrom]
      split
      · next hacc =>
        refine queryFrom_eq_decide hu n (i + 1) fun j hj => ?_
        by_cases hji : j < i
        · exact hpass j hji
        · obtain rfl : j = i := by omega
          exact hacc
      · next hrej =>
        have hrej' : (cascadeFilter H T₀ nbhd i).mayContain u = false := by simpa using hrej
        exact decide_eq_decide.2 (mem_iff_odd_of_first_reject H T₀ nbhd hu hpass hrej').symm

/-- **Correctness of the truncated cascade.** Let `u` be a node or a potential neighbour of a
node. For every `t`, the cascade truncated after `t` filters, which stores `Tₜ` explicitly,
answers the query for `u` correctly: `query H T₀ nbhd t u` is true if and only if `u ∈ T₀`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Cascading Bloom filter", Lemma 1 and the paragraphs after it.
https://doi.org/10.1186/1748-7188-9-2 -/
theorem query_eq_decide {u : α} (hu : u ∈ T₀ ∪ T₀.biUnion nbhd) (t : ℕ) :
    query H T₀ nbhd t u = decide (u ∈ T₀) :=
  queryFrom_eq_decide H T₀ nbhd hu t 0 fun _ hj => absurd hj (Nat.not_lt_zero _)

end Cascade

section DeBruijn

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Right extensions of a word.** For a word `u` over a finite alphabet `Σ`, the right
extensions of `u` are the words `u.tail ++ [a]` for `a ∈ Σ`: delete the first letter of `u` and
append a letter. For a `k`-mer `u` with `k ≥ 1` they are the `k`-mers whose length-`(k - 1)`
prefix is the length-`(k - 1)` suffix of `u`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
def rightExtensions (u : List σ) : Finset (List σ) :=
  Finset.univ.image fun a => u.tail ++ [a]

/-- **Left extensions of a word.** For a word `u` over a finite alphabet `Σ`, the left extensions
of `u` are the words `a :: u.dropLast` for `a ∈ Σ`: delete the last letter of `u` and prepend a
letter. For a `k`-mer `u` with `k ≥ 1` they are the `k`-mers whose length-`(k - 1)` suffix is the
length-`(k - 1)` prefix of `u`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
def leftExtensions (u : List σ) : Finset (List σ) :=
  Finset.univ.image fun a => a :: u.dropLast

/-- **Potential neighbours of a de Bruijn graph node.** The potential neighbours of a word `u`
are its right and its left extensions: for a `k`-mer `u` with `k ≥ 1`, the `k`-mers that overlap
`u` by `k - 1` letters.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
def potentialNeighbors (u : List σ) : Finset (List σ) :=
  rightExtensions u ∪ leftExtensions u

/-- **A node has at most `2 |Σ|` potential neighbours.** Every word over a finite alphabet `Σ`
has at most `2 |Σ|` potential neighbours; over the DNA alphabet, at most eight.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem card_potentialNeighbors_le (u : List σ) :
    (potentialNeighbors u).card ≤ 2 * Fintype.card σ := by
  unfold potentialNeighbors rightExtensions leftExtensions
  calc _ ≤ (Finset.univ.image fun a => u.tail ++ [a]).card +
        (Finset.univ.image fun a => a :: u.dropLast).card := Finset.card_union_le _ _
    _ ≤ Fintype.card σ + Fintype.card σ := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Fintype.card σ := (two_mul _).symm

/-- **Right extensions are the out-neighbour candidates.** For a nonempty word `u`, a word `v` is
a right extension of `u` if and only if `v` has the length of `u` and the de Bruijn edge
`kmerEdge u` of `u` ends where that of `v` starts: `u.tail = v.dropLast`. -/
theorem mem_rightExtensions_iff {u v : List σ} (hu : u ≠ []) :
    v ∈ rightExtensions u ↔ v.length = u.length ∧ (kmerEdge u).2 = (kmerEdge v).1 := by
  have hlen : 0 < u.length := List.length_pos_iff.2 hu
  simp only [rightExtensions, Finset.mem_image, Finset.mem_univ, true_and, kmerEdge]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, List.dropLast_concat.symm⟩
    simp only [List.length_append, List.length_tail, List.length_singleton]
    omega
  · rintro ⟨hl, he⟩
    have hv : v ≠ [] := List.ne_nil_of_length_pos (hl ▸ hlen)
    exact ⟨v.getLast hv, by rw [he]; exact List.dropLast_append_getLast hv⟩

/-- **Left extensions are the in-neighbour candidates.** For a nonempty word `u`, a word `v` is a
left extension of `u` if and only if `v` has the length of `u` and the de Bruijn edge
`kmerEdge v` of `v` ends where that of `u` starts: `v.tail = u.dropLast`. -/
theorem mem_leftExtensions_iff {u v : List σ} (hu : u ≠ []) :
    v ∈ leftExtensions u ↔ v.length = u.length ∧ (kmerEdge v).2 = (kmerEdge u).1 := by
  have hlen : 0 < u.length := List.length_pos_iff.2 hu
  simp only [leftExtensions, Finset.mem_image, Finset.mem_univ, true_and, kmerEdge]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [List.length_cons, List.length_dropLast]
    omega
  · rintro ⟨hl, he⟩
    have hv : v ≠ [] := List.ne_nil_of_length_pos (hl ▸ hlen)
    exact ⟨v.head hv, by rw [← he]; exact List.cons_head_tail hv⟩

variable (H : CascadeHashes (List σ)) (T₀ : Finset (List σ))

/-- **The truncated cascade gives the out-neighbours of a node.** Let `T₀` be a finite set of
`k`-mers with `k ≥ 1` and `u ∈ T₀`. For every `t`, a word `v` is an out-neighbour of `u` in the
de Bruijn graph of `T₀` if and only if `v` is a right extension of `u` and the cascade truncated
after `t` filters, built with the potential neighbours, answers yes for `v`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections
"Preliminaries" and "Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem deBruijnAdj_iff_query_right {k : ℕ} (hk : 1 ≤ k) (hT : ∀ w ∈ T₀, w.length = k)
    {u v : List σ} (hu : u ∈ T₀) (t : ℕ) :
    deBruijnAdj T₀ u v ↔ v ∈ rightExtensions u ∧ query H T₀ potentialNeighbors t v = true := by
  have hu0 : u ≠ [] := List.ne_nil_of_length_pos (by rw [hT u hu]; omega)
  have hq : v ∈ rightExtensions u → v ∈ T₀ ∪ T₀.biUnion potentialNeighbors := fun hv =>
    Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ hv⟩)
  constructor
  · rintro ⟨-, hv, he⟩
    have hr : v ∈ rightExtensions u :=
      (mem_rightExtensions_iff hu0).2 ⟨(hT v hv).trans (hT u hu).symm, he⟩
    refine ⟨hr, ?_⟩
    rw [query_eq_decide H T₀ potentialNeighbors (hq hr)]
    exact decide_eq_true hv
  · rintro ⟨hr, hquery⟩
    rw [query_eq_decide H T₀ potentialNeighbors (hq hr), decide_eq_true_iff] at hquery
    exact ⟨hu, hquery, ((mem_rightExtensions_iff hu0).1 hr).2⟩

/-- **The truncated cascade gives the in-neighbours of a node.** Let `T₀` be a finite set of
`k`-mers with `k ≥ 1` and `v ∈ T₀`. For every `t`, a word `u` is an in-neighbour of `v` in the de
Bruijn graph of `T₀` if and only if `u` is a left extension of `v` and the cascade truncated after
`t` filters, built with the potential neighbours, answers yes for `u`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections
"Preliminaries" and "Cascading Bloom filter".
https://doi.org/10.1186/1748-7188-9-2 -/
theorem deBruijnAdj_iff_query_left {k : ℕ} (hk : 1 ≤ k) (hT : ∀ w ∈ T₀, w.length = k)
    {u v : List σ} (hv : v ∈ T₀) (t : ℕ) :
    deBruijnAdj T₀ u v ↔ u ∈ leftExtensions v ∧ query H T₀ potentialNeighbors t u = true := by
  have hv0 : v ≠ [] := List.ne_nil_of_length_pos (by rw [hT v hv]; omega)
  have hq : u ∈ leftExtensions v → u ∈ T₀ ∪ T₀.biUnion potentialNeighbors := fun hu =>
    Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_union_right _ hu⟩)
  constructor
  · rintro ⟨hu, -, he⟩
    have hl : u ∈ leftExtensions v :=
      (mem_leftExtensions_iff hv0).2 ⟨(hT u hu).trans (hT v hv).symm, he⟩
    refine ⟨hl, ?_⟩
    rw [query_eq_decide H T₀ potentialNeighbors (hq hl)]
    exact decide_eq_true hu
  · rintro ⟨hl, hquery⟩
    rw [query_eq_decide H T₀ potentialNeighbors (hq hl), decide_eq_true_iff] at hquery
    exact ⟨hquery, hv, ((mem_leftExtensions_iff hv0).1 hl).2⟩

end DeBruijn

section Memory

/-- **Base of the optimal Bloom filter false-positive rate.** `fpBase` is the number
`c = (1 / 2) ^ log 2 = exp (-(log 2) ^ 2) ≈ 0.6185`: a Bloom filter with `r` bits per stored
element and the optimal number `r log 2` of hash functions has the false-positive rate
`(1 / 2) ^ (r log 2) = c ^ r` in the exponential approximation.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries", Eqs. (1) and (2).
https://doi.org/10.1186/1748-7188-9-2 -/
noncomputable def fpBase : ℝ := (1 / 2) ^ Real.log 2

/-- **Estimated sizes of the cascade sets.** For a number `e` of non-node extensions per node and
the false-positive rates `q i` of the filters `Bᵢ₊₁`, `estimatedSize e q i` is the source's
estimate of `|Tᵢ| / |T₀|`: `1` for `T₀`, `e q 0` for the critical false positives `T₁`, and
`q (i + 1)` times the estimate for `Tᵢ` for `Tᵢ₊₂`, the elements of `Tᵢ` that `Bᵢ₊₂` accepts.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory
and time usage".
https://doi.org/10.1186/1748-7188-9-2 -/
noncomputable def estimatedSize (e : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => e * q 0
  | i + 2 => q (i + 1) * estimatedSize e q i

/-- **Estimated bits of a cascade filter.** For a number `e` of non-node extensions per node and
the numbers `r i` of bits per stored element of the filters `Bᵢ₊₁`, `filterBits e r i` is the
source's estimate of the bits of `Bᵢ₊₁` per node: `r i` times the estimated size of `Tᵢ`, where
each filter `Bⱼ₊₁` has the false-positive rate `c ^ r j`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, sections "Memory
and time usage" and "Using different values of r for different filters".
https://doi.org/10.1186/1748-7188-9-2 -/
noncomputable def filterBits (e : ℝ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  r i * estimatedSize e (fun j => fpBase ^ r j) i

/-- **The false-positive base as an exponential.** `c = (1 / 2) ^ log 2 = exp (-(log 2) ^ 2)`. -/
theorem fpBase_eq_exp : fpBase = Real.exp (-Real.log 2 ^ 2) := by
  rw [fpBase, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
  congr 1
  ring

theorem fpBase_pos : 0 < fpBase := Real.rpow_pos_of_pos (by norm_num) _

/-- **The false-positive rate is below one.** For `r > 0`, `c ^ r < 1`. -/
theorem fpBase_rpow_lt_one {r : ℝ} (hr : 0 < r) : fpBase ^ r < 1 := by
  rw [fpBase, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos (Real.log_pos (by norm_num)) hr)

/-- **The optimal false-positive rate is `c ^ r`.** For a Bloom filter with `m > 0` bits storing
`n > 0` elements, the exponential approximation `(1 - exp (-κ n / m)) ^ κ` of its false-positive
rate at the optimal number `κ = (m / n) log 2` of hash functions is `c ^ r`, where `r = m / n` is
the number of bits per stored element.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries", Eq. (2).
https://doi.org/10.1186/1748-7188-9-2 -/
theorem expApprox_at_optimum_eq_fpBase_rpow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    BloomFilter.expApprox m n (m / n * Real.log 2) = fpBase ^ ((m : ℝ) / n) := by
  rw [BloomFilter.expApprox_at_optimum hm hn, fpBase, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **Numerical value of the false-positive base.** `0.6185 < c < 0.6186`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section
"Preliminaries", Eq. (2).
https://doi.org/10.1186/1748-7188-9-2 -/
theorem fpBase_mem_Ioo : fpBase ∈ Set.Ioo (0.6185 : ℝ) 0.6186 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hy0 : 0 ≤ Real.log 2 ^ 2 := sq_nonneg _
  have hylo : (0.6931471803 : ℝ) ^ 2 ≤ Real.log 2 ^ 2 := by gcongr
  have hyhi : Real.log 2 ^ 2 ≤ (0.6931471808 : ℝ) ^ 2 := by
    have : 0 ≤ Real.log 2 := by linarith
    gcongr
  have hy1 : Real.log 2 ^ 2 ≤ 1 := hyhi.trans (by norm_num)
  have he := Real.exp_pos (Real.log 2 ^ 2)
  have hupper := Real.exp_bound' hy0 hy1 (n := 7) (by norm_num)
  have hlower := Real.sum_le_exp_of_nonneg hy0 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, Nat.cast_add, zero_add, pow_zero,
    pow_one] at hupper hlower
  have hU : Real.exp (Real.log 2 ^ 2) * 0.6185 < 1 := by
    have hpoly : (Real.log 2 ^ 2) ^ 2 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 2 ∧
        (Real.log 2 ^ 2) ^ 3 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 3 ∧
        (Real.log 2 ^ 2) ^ 4 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 4 ∧
        (Real.log 2 ^ 2) ^ 5 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 5 ∧
        (Real.log 2 ^ 2) ^ 6 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 6 ∧
        (Real.log 2 ^ 2) ^ 7 ≤ ((0.6931471808 : ℝ) ^ 2) ^ 7 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gcongr
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hpoly
    norm_num at hupper h2 h3 h4 h5 h6 h7 ⊢
    nlinarith
  have hL : 1 < 0.6186 * Real.exp (Real.log 2 ^ 2) := by
    have hpoly : ((0.6931471803 : ℝ) ^ 2) ^ 2 ≤ (Real.log 2 ^ 2) ^ 2 ∧
        ((0.6931471803 : ℝ) ^ 2) ^ 3 ≤ (Real.log 2 ^ 2) ^ 3 ∧
        ((0.6931471803 : ℝ) ^ 2) ^ 4 ≤ (Real.log 2 ^ 2) ^ 4 ∧
        ((0.6931471803 : ℝ) ^ 2) ^ 5 ≤ (Real.log 2 ^ 2) ^ 5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> gcongr
    obtain ⟨h2, h3, h4, h5⟩ := hpoly
    norm_num at hlower h2 h3 h4 h5 hylo ⊢
    nlinarith
  rw [fpBase_eq_exp, Real.exp_neg, inv_eq_one_div]
  exact ⟨(lt_div_iff₀ he).2 (by linarith), (div_lt_iff₀ he).2 (by linarith)⟩

-- The estimated sizes when `B₁` has `a` and every later filter `b` bits per stored element.
private theorem estimatedSize_two (e a b : ℝ) {r : ℕ → ℝ} (h0 : r 0 = a)
    (hs : ∀ i, r (i + 1) = b) (j : ℕ) :
    estimatedSize e (fun j => fpBase ^ r j) (2 * j) = (fpBase ^ b) ^ j ∧
      estimatedSize e (fun j => fpBase ^ r j) (2 * j + 1) = e * fpBase ^ a * (fpBase ^ b) ^ j := by
  induction j with
  | zero => simp [estimatedSize, h0]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring]
    simp only [estimatedSize, hs]
    rw [ih.1, ih.2]
    constructor <;> ring

/-- **Terms of the memory series of a uniform cascade.** When every filter has `r` bits per stored
element, the estimated bits per node of the filters are `r (c ^ r) ^ j` for `B₂ⱼ₊₁`, which stores
nodes, and `e r (c ^ r) ^ (j + 1)` for `B₂ⱼ₊₂`, which stores critical false positives: the series
`r + e r c ^ r + r c ^ r + e r c ^ (2 r) + ⋯`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory
and time usage", Eq. (3).
https://doi.org/10.1186/1748-7188-9-2 -/
theorem filterBits_const (e r : ℝ) (j : ℕ) :
    filterBits e (fun _ => r) (2 * j) = r * (fpBase ^ r) ^ j ∧
      filterBits e (fun _ => r) (2 * j + 1) = e * r * (fpBase ^ r) ^ (j + 1) := by
  obtain ⟨h1, h2⟩ := estimatedSize_two e r r (r := fun _ => r) rfl (fun _ => rfl) j
  refine ⟨by rw [filterBits, h1], ?_⟩
  rw [filterBits, h2, pow_succ]
  ring

/-- **Memory of a cascade with a different first filter (Eq. (4)).** Let `B₁` have `a` bits per
stored element and every later filter `b > 0`. Under the source's size estimates, with `e`
non-node extensions per node, the infinite cascade uses
`a + b (e c ^ a + c ^ b) / (1 - c ^ b)` bits per node: the sum of the series
`a + e b c ^ a + b c ^ b + e b c ^ (a + b) + ⋯`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Using
different values of r for different filters", Eq. (4).
https://doi.org/10.1186/1748-7188-9-2 -/
theorem hasSum_filterBits_two {e a b : ℝ} (hb : 0 < b) {r : ℕ → ℝ} (h0 : r 0 = a)
    (hs : ∀ i, r (i + 1) = b) :
    HasSum (filterBits e r) (a + b * (e * fpBase ^ a + fpBase ^ b) / (1 - fpBase ^ b)) := by
  have hx0 : 0 ≤ fpBase ^ b := (Real.rpow_pos_of_pos fpBase_pos b).le
  have hx1 : fpBase ^ b < 1 := fpBase_rpow_lt_one hb
  have hne : 1 - fpBase ^ b ≠ 0 := (sub_pos.2 hx1).ne'
  have hgeo := hasSum_geometric_of_lt_one hx0 hx1
  have heven : HasSum (fun j => filterBits e r (2 * j))
      (b * (1 - fpBase ^ b)⁻¹ + (a - b)) := by
    convert (hgeo.mul_left b).add (hasSum_ite_eq 0 (a - b)) using 1
    funext j
    rcases j with _ | j
    · rw [filterBits, (estimatedSize_two e a b h0 hs 0).1]
      simp [h0]
    · rw [filterBits, (estimatedSize_two e a b h0 hs (j + 1)).1,
        show 2 * (j + 1) = 2 * j + 1 + 1 by ring, hs]
      simp
  have hodd : HasSum (fun j => filterBits e r (2 * j + 1))
      (b * (e * fpBase ^ a) * (1 - fpBase ^ b)⁻¹) := by
    convert hgeo.mul_left (b * (e * fpBase ^ a)) using 1
    funext j
    rw [filterBits, (estimatedSize_two e a b h0 hs j).2, hs]
    ring
  convert heven.even_add_odd hodd using 1
  field_simp
  ring

/-- **Memory of a uniform cascade (Eq. (3)).** Let every filter have `r > 0` bits per stored
element. Under the source's size estimates, with `e` non-node extensions per node, the infinite
cascade uses `(1 + e c ^ r) r / (1 - c ^ r)` bits per node: the sum of the series
`r + e r c ^ r + r c ^ r + e r c ^ (2 r) + ⋯`. The source takes `e = 6`.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", *Algorithms for Molecular Biology* 9 (2014) 2, section "Memory
and time usage", Eq. (3).
https://doi.org/10.1186/1748-7188-9-2 -/
theorem hasSum_filterBits_const {e r : ℝ} (hr : 0 < r) :
    HasSum (filterBits e fun _ => r) ((1 + e * fpBase ^ r) * r / (1 - fpBase ^ r)) := by
  convert hasSum_filterBits_two (e := e) hr (r := fun _ => r) rfl (fun _ => rfl) using 1
  have hne : 1 - fpBase ^ r ≠ 0 := (sub_pos.2 (fpBase_rpow_lt_one hr)).ne'
  field_simp
  ring

end Memory

end Domains.Biology.ComputationalBiology.CascadingBloomFilter
