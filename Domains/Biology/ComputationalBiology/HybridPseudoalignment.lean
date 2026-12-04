/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop

/-!
# Hybrid pseudoalignment and key k-mers of a colored de Bruijn graph

Alanko, Vuohtoniemi, Mäklin and Puglisi (2023) index a database of reference sequences
`R₁, …, Rₙ` for pseudoalignment in Themisto. Here the database is a colored database `D`: a list
of sequences, each paired with its color, the index of the reference it belongs to. A reference
with its reverse complement (`referenceDatabase`), or a reference made of several disjoint
sequences, gives several entries of one color. The node-centric de Bruijn graph of order `k` of
`D` has the distinct `k`-mers of the sequences of `D` as nodes (`nodes`) and the edges `u → v`
with `u[2..k] = v[1..k-1]` (`deBruijnAdj` of the base `CompactedDeBruijn` module, with its
`outDeg` and `inDeg`); the `k`-mers of a sequence are its length-`k` windows in order of position
(`kmers` of the base `DeBruijn` module). The color set `S(x)` of a `k`-mer `x` is the set of
colors of the sequences that contain it (`colorSet`).

For a query `Q` with `n` `k`-mers (counted with repetitions) and a threshold `τ`, the threshold
method reports `Rᵢ` when at least `τ · n` of them lie in `Rᵢ` (`ThresholdReports`), the intersection
method reports the intersection of the nonempty color sets of the `k`-mers of `Q`
(`IntersectionReports`), and the hybrid method of Themisto applies the rule of the threshold method
to the list `K(Q)` of the `k`-mers of `Q` found in some reference (`foundKmers`, `HybridReports`);
both counting rules are `PresenceAtLeast` on a list of `k`-mers, so the hybrid method computed over
all `k`-mers of `Q` is the threshold method by definition.

A node `v` is a key `k`-mer (`IsKeyKmer`, the set `keyKmers`) if an out-neighbour of `v` is the
first `k`-mer of a sequence of `D`, `v` is the last `k`-mer of a sequence of `D`, an
out-neighbour of `v` has in-degree at least `2`, or `v` has out-degree at least `2`.

## Main results

* `existsUnique_adj_and_colorSet_eq` (Lemma 1 of the source): a node that is not a key `k`-mer
  has exactly one out-neighbour `u`, and `S(v) = S(u)`; so its out-degree is `1`
  (`outDeg_eq_one_of_not_isKeyKmer`).
* `exists_isWalkToKey`, `IsWalkToKey.eq_of_head?_eq`, `IsWalkToKey.colorSet_eq`: from every node
  there is exactly one forward walk that passes only through nodes that are not key `k`-mers and
  stops at the first key `k`-mer it reaches (`IsWalkToKey`), and the color set of the node is
  that of this key `k`-mer; hence every color set of a node is the color set of a key `k`-mer
  (`exists_mem_keyKmers_colorSet_eq`, `image_colorSet_keyKmers`).
* `hybridReports_one_iff`: the hybrid method with `τ = 1` is the intersection method, whose
  reported set is the intersection of the color sets of the `k`-mers in `K(Q)`
  (`setOf_intersectionReports`).
* `HybridReports.of_thresholdReports`: for `τ ≥ 0`, every reference the threshold method reports
  is reported by the hybrid method, since `k`-mers in no reference count for no reference
  (`hitCount_foundKmers`); the two methods agree when every `k`-mer of `Q` is a node
  (`thresholdReports_iff_hybridReports`).
* `mem_colorSet_referenceDatabase`: with the reverse complement of each reference added under
  the reference's color, `i ∈ S(x)` exactly when `x` or its reverse complement is a `k`-mer of
  `Rᵢ`.

The succinct `k`-mer index (the spectral Burrows–Wheeler transform), the storage of color sets
and of sampled color-set pointers on every `d`-th node of the forward walks, and the running
times of construction and queries are not formalized here.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 2, 3.1, 3.2 and 3.3.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HybridPseudoalignment

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmerEdge)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (deBruijnAdj outDeg inDeg)

variable {α ι : Type*}

/-! ### Windows of a sequence -/

private theorem mem_kmers_iff_window {k : ℕ} {s x : List α} :
    x ∈ kmers k s ↔ ∃ p, p + k ≤ s.length ∧ (s.drop p).take k = x := by
  simp only [kmers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, by omega, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, by omega, rfl⟩

private theorem window_mem_kmers {k p : ℕ} {s : List α} (hp : p + k ≤ s.length) :
    (s.drop p).take k ∈ kmers k s :=
  mem_kmers_iff_window.2 ⟨p, hp, rfl⟩

private theorem head?_kmers {k : ℕ} {s : List α} (h : k ≤ s.length) :
    (kmers k s).head? = some ((s.drop 0).take k) := by
  rw [List.head?_eq_getElem?]
  simp [kmers, show 0 < s.length + 1 - k by omega]

private theorem getLast?_kmers {k p : ℕ} {s : List α} (hp : p + k ≤ s.length)
    (hlast : s.length < p + 1 + k) : (kmers k s).getLast? = some ((s.drop p).take k) := by
  have hl : s.length + 1 - k = p + 1 := by omega
  simp only [kmers, List.getLast?_map, hl, List.getLast?_range]
  rfl

private theorem tail_window {k p : ℕ} {s : List α} (hp : p + 1 + k ≤ s.length) :
    (kmerEdge ((s.drop p).take k)).2 = (kmerEdge ((s.drop (p + 1)).take k)).1 := by
  have hd : k ≤ (s.drop (p + 1)).length := by
    simp only [List.length_drop]
    omega
  simp only [kmerEdge]
  rw [List.dropLast_take hd, List.tail_take_eq_take_tail, List.tail_drop]

private theorem mem_kmers_iff {k : ℕ} {s x : List α} :
    x ∈ kmers k s ↔ x.length = k ∧ x <:+: s := by
  rw [mem_kmers_iff_window]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by simp only [List.length_take, List.length_drop]; omega, ?_⟩
    exact (List.take_prefix k _).isInfix.trans (List.drop_suffix p s).isInfix
  · rintro ⟨hx, l₁, l₂, rfl⟩
    refine ⟨l₁.length, by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, ← hx, List.take_left]

/-! ### Reverse complements -/

/-- **Reverse complement.** `reverseComplement comp s` reverses `s` and replaces each letter `a`
by its complement `comp a`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (color sets contain the colors of
reverse complements). -/
def reverseComplement (comp : α → α) (s : List α) : List α :=
  (s.map comp).reverse

private theorem reverseComplement_reverseComplement {comp : α → α}
    (hc : Function.Involutive comp) (s : List α) :
    reverseComplement comp (reverseComplement comp s) = s := by
  simp [reverseComplement, List.map_reverse, hc.comp_self]

private theorem IsInfix.reverseComplement {comp : α → α} {x s : List α} (h : x <:+: s) :
    reverseComplement comp x <:+: reverseComplement comp s :=
  List.reverse_infix.2 (h.map comp)

/-- **`k`-mers of a reverse complement.** For an involutive complement, `x` is a `k`-mer of the
reverse complement of `s` exactly when the reverse complement of `x` is a `k`-mer of `s`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3. -/
theorem mem_kmers_reverseComplement {comp : α → α} (hc : Function.Involutive comp) {k : ℕ}
    {s x : List α} :
    x ∈ kmers k (reverseComplement comp s) ↔ reverseComplement comp x ∈ kmers k s := by
  simp only [mem_kmers_iff]
  have hlen : (reverseComplement comp x).length = x.length := by simp [reverseComplement]
  rw [hlen]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [reverseComplement_reverseComplement hc] using
      IsInfix.reverseComplement (comp := comp) h
  · simpa only [reverseComplement_reverseComplement hc] using
      IsInfix.reverseComplement (comp := comp) h

variable [DecidableEq α]

/-! ### The colored de Bruijn graph -/

/-- **Nodes of the de Bruijn graph of a colored database.** For a colored database `D`, a list
of sequences each paired with its color, `nodes k D` is the set of distinct `k`-mers of the
sequences of `D`: the node set of the node-centric de Bruijn graph of order `k`, whose edges are
`deBruijnAdj (nodes k D)`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 2 (node-centric de Bruijn graph). -/
def nodes (k : ℕ) (D : List (ι × List α)) : Finset (List α) :=
  (D.flatMap fun r => kmers k r.2).toFinset

/-- **Color set of a `k`-mer.** `colorSet k D x` is the set `S(x)` of the colors of the
sequences of the colored database `D` that have `x` among their `k`-mers.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 3.1 and 3.3. -/
def colorSet [DecidableEq ι] (k : ℕ) (D : List (ι × List α)) (x : List α) : Finset ι :=
  ((D.filter fun r => decide (x ∈ kmers k r.2)).map Prod.fst).toFinset

/-- **First `k`-mer of a sequence of the database.** `u` is the `k`-mer at the first position
of some sequence of the colored database `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (Case 1 of the key `k`-mers). -/
def IsFirstKmer (k : ℕ) (D : List (ι × List α)) (u : List α) : Prop :=
  ∃ r ∈ D, (kmers k r.2).head? = some u

instance (k : ℕ) (D : List (ι × List α)) : DecidablePred (IsFirstKmer k D) := fun u => by
  unfold IsFirstKmer
  infer_instance

/-- **Last `k`-mer of a sequence of the database.** `v` is the `k`-mer at the last position of
some sequence of the colored database `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (Case 2 of the key `k`-mers). -/
def IsLastKmer (k : ℕ) (D : List (ι × List α)) (v : List α) : Prop :=
  ∃ r ∈ D, (kmers k r.2).getLast? = some v

instance (k : ℕ) (D : List (ι × List α)) : DecidablePred (IsLastKmer k D) := fun v => by
  unfold IsLastKmer
  infer_instance

/-- **Key `k`-mer.** A word `v` is a key `k`-mer of the colored database `D` when (1) some
out-neighbour of `v` in the de Bruijn graph of `D` is the first `k`-mer of a sequence of `D`,
(2) `v` is the last `k`-mer of a sequence of `D`, (3) some out-neighbour of `v` has in-degree at
least `2`, or (4) `v` has out-degree at least `2`. Every key `k`-mer is a node
(`IsKeyKmer.mem_nodes`).

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3, Cases 1 to 4. -/
def IsKeyKmer (k : ℕ) (D : List (ι × List α)) (v : List α) : Prop :=
  (∃ u ∈ nodes k D, deBruijnAdj (nodes k D) v u ∧ IsFirstKmer k D u) ∨
    IsLastKmer k D v ∨
    (∃ u ∈ nodes k D, deBruijnAdj (nodes k D) v u ∧ 2 ≤ inDeg (nodes k D) u) ∨
    2 ≤ outDeg (nodes k D) v

instance (k : ℕ) (D : List (ι × List α)) : DecidablePred (IsKeyKmer k D) := fun v => by
  unfold IsKeyKmer
  infer_instance

/-- **Set of key `k`-mers.** `keyKmers k D` is the set `C(D)` of the nodes of the de Bruijn graph
of the colored database `D` that are key `k`-mers.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3. -/
def keyKmers (k : ℕ) (D : List (ι × List α)) : Finset (List α) :=
  (nodes k D).filter (IsKeyKmer k D)

/-- **Forward walk to a key `k`-mer.** A nonempty list `[v₀, …, vₘ]` of words is a forward walk
to a key `k`-mer in the de Bruijn graph of the colored database `D` when each `vⱼ → vⱼ₊₁` is an
edge, `v₀, …, vₘ₋₁` are not key `k`-mers and `vₘ` is one: the walk forward from `v₀` that stops
at the first key `k`-mer it reaches.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1). -/
def IsWalkToKey (k : ℕ) (D : List (ι × List α)) (p : List (List α)) : Prop :=
  p ≠ [] ∧ p.IsChain (deBruijnAdj (nodes k D)) ∧ (∀ v ∈ p.dropLast, ¬IsKeyKmer k D v) ∧
    ∀ v ∈ p.getLast?, IsKeyKmer k D v

instance (k : ℕ) (D : List (ι × List α)) : DecidablePred (IsWalkToKey k D) := fun p => by
  unfold IsWalkToKey
  infer_instance

/-! ### Pseudoalignment rules -/

/-- **`k`-mers of a query found in the database.** `foundKmers k D Q` is the list `K(Q)` of the
`k`-mers of the query `Q`, in order of position and with repetitions, whose color set is
nonempty, that is, which lie in some sequence of the colored database `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2. -/
def foundKmers [DecidableEq ι] (k : ℕ) (D : List (ι × List α)) (Q : List α) : List (List α) :=
  (kmers k Q).filter fun x => decide (colorSet k D x).Nonempty

/-- **Hit count of a reference.** `hitCount k D L i` is the number of entries `x` of the list `L`
of `k`-mers, counted with repetitions, whose color set contains `i`: those found in the
reference `Rᵢ`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 3.1 and 3.2. -/
def hitCount [DecidableEq ι] (k : ℕ) (D : List (ι × List α)) (L : List (List α)) (i : ι) : ℕ :=
  L.countP fun x => decide (i ∈ colorSet k D x)

/-- **Presence rule.** `PresenceAtLeast k D τ L i` says that at least `τ · |L|` of the entries of
the list `L` of `k`-mers are found in the reference `Rᵢ`: `τ · |L| ≤ hitCount k D L i`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 3.1 and 3.2. -/
def PresenceAtLeast [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (L : List (List α)) (i : ι) : Prop :=
  τ * (L.length : 𝕜) ≤ (hitCount k D L i : 𝕜)

instance [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] [DecidableLE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (L : List (List α)) : DecidablePred (PresenceAtLeast k D τ L) :=
  fun i => by
    unfold PresenceAtLeast
    infer_instance

/-- **Threshold method.** The threshold method with threshold `τ` reports the reference `Rᵢ` for
the query `Q` with `n` `k`-mers, counted with repetitions, when at least `τ · n` of them are found
in `Rᵢ`: the presence rule on all `k`-mers of `Q`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.1 (the threshold method of Bifrost and
Metagraph). -/
def ThresholdReports [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (Q : List α) (i : ι) : Prop :=
  PresenceAtLeast k D τ (kmers k Q) i

instance [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] [DecidableLE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (Q : List α) : DecidablePred (ThresholdReports k D τ Q) :=
  fun i => by
    unfold ThresholdReports
    infer_instance

/-- **Intersection method.** The intersection method reports the reference `Rᵢ` for the query `Q`
when `i` lies in the color set of every `k`-mer of `Q` whose color set is nonempty, so that
`k`-mers found in no reference are ignored.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.1 (the intersection method of
Kallisto). -/
def IntersectionReports [DecidableEq ι] (k : ℕ) (D : List (ι × List α)) (Q : List α) (i : ι) :
    Prop :=
  ∀ x ∈ kmers k Q, (colorSet k D x).Nonempty → i ∈ colorSet k D x

instance [DecidableEq ι] (k : ℕ) (D : List (ι × List α)) (Q : List α) :
    DecidablePred (IntersectionReports k D Q) := fun i => by
  unfold IntersectionReports
  infer_instance

/-- **Hybrid method.** The hybrid pseudoalignment method of Themisto with threshold `τ` reports
the reference `Rᵢ` for the query `Q` when at least `τ · |K(Q)|` of the `k`-mers in the list
`K(Q) = foundKmers k D Q` are found in `Rᵢ`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2. -/
def HybridReports [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (Q : List α) (i : ι) : Prop :=
  PresenceAtLeast k D τ (foundKmers k D Q) i

instance [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] [DecidableLE 𝕜] (k : ℕ)
    (D : List (ι × List α)) (τ : 𝕜) (Q : List α) : DecidablePred (HybridReports k D τ Q) :=
  fun i => by
    unfold HybridReports
    infer_instance

/-! ### References with their reverse complements -/

/-- **Colored database of references with reverse complements.** For references
`R : Fin n → List α`, `referenceDatabase comp R` lists each reference `R i` and its reverse
complement, both with color `i`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the proof of Lemma 1 adds the
reverse complements to the references). -/
def referenceDatabase {n : ℕ} (comp : α → α) (R : Fin n → List α) : List (Fin n × List α) :=
  (List.finRange n).flatMap fun i => [(i, R i), (i, reverseComplement comp (R i))]

/-! ### Basic facts -/

section Graph

variable {k : ℕ} {D : List (ι × List α)}

/-- **Nodes are the `k`-mers of the database.** A word is a node of the de Bruijn graph of `D`
exactly when it is a `k`-mer of some sequence of `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 2. -/
theorem mem_nodes {x : List α} : x ∈ nodes k D ↔ ∃ r ∈ D, x ∈ kmers k r.2 := by
  simp [nodes]

private theorem adj_window {r : ι × List α} (hr : r ∈ D) {p : ℕ}
    (hp : p + 1 + k ≤ r.2.length) :
    deBruijnAdj (nodes k D) ((r.2.drop p).take k) ((r.2.drop (p + 1)).take k) :=
  ⟨mem_nodes.2 ⟨r, hr, window_mem_kmers (by omega)⟩, mem_nodes.2 ⟨r, hr, window_mem_kmers hp⟩,
    tail_window hp⟩

private theorem eq_of_adj_of_outDeg_lt {K : Finset (List α)} {v w₁ w₂ : List α}
    (h : outDeg K v < 2) (h₁ : deBruijnAdj K v w₁) (h₂ : deBruijnAdj K v w₂) : w₁ = w₂ := by
  by_contra hne
  have hc : 1 < (K.filter (deBruijnAdj K v)).card :=
    Finset.one_lt_card.2 ⟨w₁, Finset.mem_filter.2 ⟨h₁.2.1, h₁⟩, w₂,
      Finset.mem_filter.2 ⟨h₂.2.1, h₂⟩, hne⟩
  unfold outDeg at h
  omega

private theorem eq_of_adj_of_inDeg_lt {K : Finset (List α)} {u w₁ w₂ : List α}
    (h : inDeg K u < 2) (h₁ : deBruijnAdj K w₁ u) (h₂ : deBruijnAdj K w₂ u) : w₁ = w₂ := by
  by_contra hne
  have hc : 1 < (K.filter (fun w => deBruijnAdj K w u)).card :=
    Finset.one_lt_card.2 ⟨w₁, Finset.mem_filter.2 ⟨h₁.1, h₁⟩, w₂,
      Finset.mem_filter.2 ⟨h₂.1, h₂⟩, hne⟩
  unfold inDeg at h
  omega

/-- **Key `k`-mers are nodes.** Every key `k`-mer of `D` is a node of its de Bruijn graph.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3. -/
theorem IsKeyKmer.mem_nodes {v : List α} (h : IsKeyKmer k D v) : v ∈ nodes k D := by
  rcases h with ⟨u, -, huv, -⟩ | ⟨r, hr, hv⟩ | ⟨u, -, huv, -⟩ | h
  · exact huv.1
  · exact HybridPseudoalignment.mem_nodes.2 ⟨r, hr, List.mem_of_getLast? hv⟩
  · exact huv.1
  · obtain ⟨u, hu⟩ : ((nodes k D).filter (deBruijnAdj (nodes k D) v)).Nonempty := by
      rw [← Finset.card_pos]
      unfold outDeg at h
      omega
    exact (Finset.mem_filter.1 hu).2.1

/-- **Membership in the set of key `k`-mers.** A word lies in `C(D)` exactly when it is a key
`k`-mer of `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3. -/
theorem mem_keyKmers {v : List α} : v ∈ keyKmers k D ↔ IsKeyKmer k D v := by
  simp only [keyKmers, Finset.mem_filter, and_iff_right_iff_imp]
  exact IsKeyKmer.mem_nodes

-- The next window of a sequence through a node that is not a key `k`-mer exists, since that
-- node is not the last `k`-mer of the sequence (Case 2).
private theorem next_window {v : List α} (hkey : ¬IsKeyKmer k D v) {r : ι × List α}
    (hr : r ∈ D) {p : ℕ} (hp : p + k ≤ r.2.length) (hpv : (r.2.drop p).take k = v) :
    p + 1 + k ≤ r.2.length := by
  by_contra hlt
  exact hkey (Or.inr (Or.inl ⟨r, hr, by rw [getLast?_kmers hp (by omega), hpv]⟩))

-- A node that is not a key `k`-mer has at most one out-neighbour (Case 4).
private theorem eq_of_adj_of_not_isKeyKmer {v w₁ w₂ : List α} (hkey : ¬IsKeyKmer k D v)
    (h₁ : deBruijnAdj (nodes k D) v w₁) (h₂ : deBruijnAdj (nodes k D) v w₂) : w₁ = w₂ :=
  eq_of_adj_of_outDeg_lt (not_le.1 fun h => hkey (Or.inr (Or.inr (Or.inr h)))) h₁ h₂

-- A node that is not a key `k`-mer has an out-neighbour: the next window of a sequence
-- through it.
private theorem exists_adj_of_not_isKeyKmer {v : List α} (hv : v ∈ nodes k D)
    (hkey : ¬IsKeyKmer k D v) : ∃ u, deBruijnAdj (nodes k D) v u := by
  obtain ⟨r, hr, hvr⟩ := mem_nodes.1 hv
  obtain ⟨p, hp, hpv⟩ := mem_kmers_iff_window.1 hvr
  exact ⟨_, hpv ▸ adj_window hr (next_window hkey hr hp hpv)⟩

/-- **A node that is not a key `k`-mer has out-degree one.** In the de Bruijn graph of `D`, a
node that is not a key `k`-mer has out-degree exactly `1`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3, the proof of Lemma 1. -/
theorem outDeg_eq_one_of_not_isKeyKmer {v : List α} (hv : v ∈ nodes k D)
    (hkey : ¬IsKeyKmer k D v) : outDeg (nodes k D) v = 1 := by
  obtain ⟨u, hu⟩ := exists_adj_of_not_isKeyKmer hv hkey
  unfold outDeg
  rw [Finset.card_eq_one]
  refine ⟨u, Finset.ext fun w => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h => eq_of_adj_of_not_isKeyKmer hkey h.2 hu
  · rintro rfl
    exact ⟨hu.2.1, hu⟩

/-! ### Lemma 1 -/

section Colors

variable [DecidableEq ι]

/-- **Membership in a color set.** `i ∈ S(x)` exactly when some sequence of color `i` in `D` has
`x` among its `k`-mers.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 3.1 and 3.3. -/
theorem mem_colorSet {x : List α} {i : ι} :
    i ∈ colorSet k D x ↔ ∃ s, (i, s) ∈ D ∧ x ∈ kmers k s := by
  simp [colorSet]

/-- **Nonempty color sets are those of nodes.** The color set of a word is nonempty exactly when
the word is a node of the de Bruijn graph of `D`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Sections 3.1 and 3.2. -/
theorem colorSet_nonempty_iff {x : List α} : (colorSet k D x).Nonempty ↔ x ∈ nodes k D := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨s, hs, hx⟩ := mem_colorSet.1 hi
    exact mem_nodes.2 ⟨(i, s), hs, hx⟩
  · intro hx
    obtain ⟨r, hr, hxr⟩ := mem_nodes.1 hx
    exact ⟨r.1, mem_colorSet.2 ⟨r.2, hr, hxr⟩⟩

/-- **A node that is not a key `k`-mer has one out-neighbour, of the same color set** (Lemma 1
of the source). If a node `v` of the de Bruijn graph of `D` is not a key `k`-mer, then it has
exactly one out-neighbour `u`, and `S(v) = S(u)`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3, Lemma 1 and its proof. -/
theorem existsUnique_adj_and_colorSet_eq {v : List α} (hv : v ∈ nodes k D)
    (hkey : ¬IsKeyKmer k D v) :
    ∃ u, (∀ w, deBruijnAdj (nodes k D) v w ↔ w = u) ∧ colorSet k D v = colorSet k D u := by
  obtain ⟨u, hadj⟩ := exists_adj_of_not_isKeyKmer hv hkey
  have huniq : ∀ w, deBruijnAdj (nodes k D) v w ↔ w = u :=
    fun w => ⟨fun hw => eq_of_adj_of_not_isKeyKmer hkey hw hadj, fun hw => hw ▸ hadj⟩
  refine ⟨u, huniq, ?_⟩
  ext c
  simp only [mem_colorSet]
  constructor
  · rintro ⟨s, hs, hvs⟩
    obtain ⟨q, hq, hqv⟩ := mem_kmers_iff_window.1 hvs
    have hq1 : q + 1 + k ≤ s.length := next_window hkey (r := (c, s)) hs hq hqv
    have hadj' : deBruijnAdj (nodes k D) v ((s.drop (q + 1)).take k) :=
      hqv ▸ adj_window (r := (c, s)) hs hq1
    exact ⟨s, hs, (huniq _).1 hadj' ▸ window_mem_kmers hq1⟩
  · rintro ⟨s, hs, hus⟩
    obtain ⟨q, hq, hqu⟩ := mem_kmers_iff_window.1 hus
    cases q with
    | zero =>
      have hfirst : IsFirstKmer k D u :=
        ⟨(c, s), hs, by rw [head?_kmers (s := s) (by omega), hqu]⟩
      exact absurd (Or.inl ⟨u, hadj.2.1, hadj, hfirst⟩) hkey
    | succ q =>
      have hadj' : deBruijnAdj (nodes k D) ((s.drop q).take k) u :=
        hqu ▸ adj_window (r := (c, s)) hs (p := q) hq
      have hin : inDeg (nodes k D) u < 2 :=
        not_le.1 fun h => hkey (Or.inr (Or.inr (Or.inl ⟨u, hadj.2.1, hadj, h⟩)))
      have hw := eq_of_adj_of_inDeg_lt hin hadj' hadj
      exact ⟨s, hs, hw ▸ window_mem_kmers (by omega)⟩

end Colors

/-! ### Forward walks to key `k`-mers -/

private theorem isWalkToKey_singleton {v : List α} : IsWalkToKey k D [v] ↔ IsKeyKmer k D v := by
  simp [IsWalkToKey]

private theorem isWalkToKey_cons_cons {v u : List α} {p : List (List α)} :
    IsWalkToKey k D (v :: u :: p) ↔
      deBruijnAdj (nodes k D) v u ∧ ¬IsKeyKmer k D v ∧ IsWalkToKey k D (u :: p) := by
  simp only [IsWalkToKey, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
    List.isChain_cons_cons, List.getLast?_cons_cons]
  rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil u p)]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

/-- **Forward walks to key `k`-mers exist.** From every node `v` of the de Bruijn graph of `D`
there is a forward walk to a key `k`-mer that starts at `v`: following a sequence through an
occurrence of `v` reaches a key `k`-mer at the latest at the last `k`-mer of that sequence.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1). -/
theorem exists_isWalkToKey {v : List α} (hv : v ∈ nodes k D) :
    ∃ p, p.head? = some v ∧ IsWalkToKey k D p := by
  obtain ⟨r, hr, hvr⟩ := mem_nodes.1 hv
  obtain ⟨p₀, hp₀, rfl⟩ := mem_kmers_iff_window.1 hvr
  suffices H : ∀ n p, p + k ≤ r.2.length → r.2.length - (p + k) = n →
      ∃ w, w.head? = some ((r.2.drop p).take k) ∧ IsWalkToKey k D w from H _ p₀ hp₀ rfl
  intro n
  induction n with
  | zero =>
    intro p hp hn
    refine ⟨[_], rfl, isWalkToKey_singleton.2 (Or.inr (Or.inl ⟨r, hr, ?_⟩))⟩
    exact getLast?_kmers hp (by omega)
  | succ n ih =>
    intro p hp hn
    by_cases hkey : IsKeyKmer k D ((r.2.drop p).take k)
    · exact ⟨[_], rfl, isWalkToKey_singleton.2 hkey⟩
    · obtain ⟨w, hw, hwalk⟩ := ih (p + 1) (by omega) (by omega)
      obtain ⟨u, w', rfl⟩ := List.exists_cons_of_ne_nil hwalk.1
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      exact ⟨_, rfl, isWalkToKey_cons_cons.2 ⟨adj_window hr (by omega), hkey, hwalk⟩⟩

/-- **The forward walk to a key `k`-mer is unique.** Two forward walks to key `k`-mers in the de
Bruijn graph of `D` that start at the same word are equal, since every node before the stop has
exactly one out-neighbour.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1). -/
theorem IsWalkToKey.eq_of_head?_eq {p q : List (List α)} (hp : IsWalkToKey k D p)
    (hq : IsWalkToKey k D q) (h : p.head? = q.head?) : p = q := by
  induction p generalizing q with
  | nil => exact absurd rfl hp.1
  | cons v p ih =>
    obtain ⟨v', q, rfl⟩ := List.exists_cons_of_ne_nil hq.1
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons u q => exact absurd (isWalkToKey_singleton.1 hp) (isWalkToKey_cons_cons.1 hq).2.1
    | cons u p =>
      obtain ⟨hvu, hkey, hp'⟩ := isWalkToKey_cons_cons.1 hp
      cases q with
      | nil => exact absurd (isWalkToKey_singleton.1 hq) hkey
      | cons u' q =>
        obtain ⟨hvu', -, hq'⟩ := isWalkToKey_cons_cons.1 hq
        obtain rfl := eq_of_adj_of_not_isKeyKmer hkey hvu hvu'
        rw [ih hp' hq' rfl]

section Colors

variable [DecidableEq ι]

/-- **Color sets are constant along a forward walk to a key `k`-mer.** If a forward walk to a key
`k`-mer in the de Bruijn graph of `D` starts at `v` and stops at `w`, then `S(v) = S(w)`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1). -/
theorem IsWalkToKey.colorSet_eq {p : List (List α)} (hp : IsWalkToKey k D p) {v w : List α}
    (hv : p.head? = some v) (hw : p.getLast? = some w) : colorSet k D v = colorSet k D w := by
  induction p generalizing v with
  | nil => exact absurd rfl hp.1
  | cons v' p ih =>
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    cases p with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      rw [hw]
    | cons u p =>
      obtain ⟨hvu, hkey, hp'⟩ := isWalkToKey_cons_cons.1 hp
      obtain ⟨u', hu', hS⟩ := existsUnique_adj_and_colorSet_eq hvu.1 hkey
      rw [List.getLast?_cons_cons] at hw
      rw [hS, ← (hu' u).1 hvu]
      exact ih hp' rfl hw

/-- **Only key `k`-mers need explicit color sets.** The color set of every node of the de Bruijn
graph of `D` is the color set of a key `k`-mer: the one at which the forward walk from the node
stops.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the paragraph after Lemma 1). -/
theorem exists_mem_keyKmers_colorSet_eq {v : List α} (hv : v ∈ nodes k D) :
    ∃ w ∈ keyKmers k D, colorSet k D v = colorSet k D w := by
  obtain ⟨p, hp, hwalk⟩ := exists_isWalkToKey hv
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hwalk.1)
  exact ⟨w, mem_keyKmers.2 (hwalk.2.2.2 w hw), hwalk.colorSet_eq hp hw⟩

/-- **The distinct color sets are those of the key `k`-mers.** The color sets of the nodes of the
de Bruijn graph of `D` are exactly the color sets of its key `k`-mers.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3. -/
theorem image_colorSet_keyKmers :
    (keyKmers k D).image (colorSet k D) = (nodes k D).image (colorSet k D) := by
  ext S
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (Finset.mem_filter.1 hw).1, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hS⟩ := exists_mem_keyKmers_colorSet_eq hv
    exact ⟨w, hw, hS.symm⟩

/-! ### Pseudoalignment rules -/

/-- **The threshold and hybrid methods agree when every `k`-mer of the query is indexed.** If
every `k`-mer of `Q` is a node of the de Bruijn graph of `D`, then `K(Q)` is the list of all
`k`-mers of `Q`, and the hybrid method reports exactly what the threshold method reports.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2 (last paragraph). -/
theorem thresholdReports_iff_hybridReports {𝕜 : Type*} [Semiring 𝕜] [LE 𝕜] {τ : 𝕜} {Q : List α}
    (hQ : ∀ x ∈ kmers k Q, x ∈ nodes k D) {i : ι} :
    ThresholdReports k D τ Q i ↔ HybridReports k D τ Q i := by
  have h : foundKmers k D Q = kmers k Q :=
    List.filter_eq_self.2 fun x hx => decide_eq_true (colorSet_nonempty_iff.2 (hQ x hx))
  simp only [ThresholdReports, HybridReports, h]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Hit counts over `K(Q)`.** A `k`-mer of `Q` found in `Rᵢ` lies in `K(Q)`, so the hit count of
`Rᵢ` over `K(Q)` equals its hit count over all `k`-mers of `Q`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2. -/
theorem hitCount_foundKmers {Q : List α} {i : ι} :
    hitCount k D (foundKmers k D Q) i = hitCount k D (kmers k Q) i := by
  simp only [hitCount, foundKmers, List.countP_filter]
  refine List.countP_congr fun x _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_iff_left_iff_imp]
  exact fun hi => ⟨i, hi⟩

/-- **The hybrid method with `τ = 1` is the intersection method.** With threshold `1`, the hybrid
method reports exactly the references the intersection method reports.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2 (last paragraph). -/
theorem hybridReports_one_iff {Q : List α} {i : ι} :
    HybridReports k D (1 : 𝕜) Q i ↔ IntersectionReports k D Q i := by
  simp only [HybridReports, PresenceAtLeast, one_mul, Nat.cast_le, hitCount]
  constructor
  · intro h x hx hne
    have hall := List.countP_eq_length.1 (le_antisymm List.countP_le_length h)
    exact of_decide_eq_true (hall x (List.mem_filter.2 ⟨hx, decide_eq_true hne⟩))
  · intro h
    refine (List.countP_eq_length.2 fun x hx => ?_).ge
    obtain ⟨hx, hne⟩ := List.mem_filter.1 hx
    exact decide_eq_true (h x hx (of_decide_eq_true hne))

/-- **The reported set of the intersection method.** The intersection method reports exactly the
colors in the intersection of the color sets of the `k`-mers in `K(Q)`, that is, of the nonempty
color sets of the `k`-mers of `Q`.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.1. -/
theorem setOf_intersectionReports {Q : List α} :
    {i | IntersectionReports k D Q i} = ⋂ x ∈ foundKmers k D Q, (colorSet k D x : Set ι) := by
  ext i
  simp [IntersectionReports, foundKmers]

/-- **The hybrid method reports every reference the threshold method reports.** For `τ ≥ 0`,
ignoring the `k`-mers of `Q` found in no reference never removes a reported reference.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.2. -/
theorem HybridReports.of_thresholdReports {τ : 𝕜} (hτ : 0 ≤ τ) {Q : List α} {i : ι}
    (h : ThresholdReports k D τ Q i) : HybridReports k D τ Q i := by
  unfold HybridReports PresenceAtLeast
  rw [hitCount_foundKmers]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ) h
  exact_mod_cast List.length_filter_le _ _

end Colors

end Graph

/-! ### Reverse complements in the database -/

/-- **Color sets with reverse complements.** In the colored database of the references `R` with
their reverse complements, the color set of `x` contains `i` exactly when `x` or its reverse
complement is a `k`-mer of `R i`, for an involutive complement.

Source: J. N. Alanko, J. Vuohtoniemi, T. Mäklin and S. J. Puglisi, *Themisto: a scalable colored
k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes*,
Bioinformatics 39 (Supplement 1) (2023) i260–i269, Section 3.3 (the color set of `x` also contains
the colors of the reverse complement of `x`). -/
theorem mem_colorSet_referenceDatabase {n k : ℕ} {comp : α → α} (hc : Function.Involutive comp)
    {R : Fin n → List α} {x : List α} {i : Fin n} :
    i ∈ colorSet k (referenceDatabase comp R) x ↔
      x ∈ kmers k (R i) ∨ reverseComplement comp x ∈ kmers k (R i) := by
  rw [mem_colorSet, ← mem_kmers_reverseComplement hc]
  simp only [referenceDatabase, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨_, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hx⟩
    · exact ⟨_, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, hx⟩

end Domains.Biology.ComputationalBiology.HybridPseudoalignment
