/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Fintype.Card
import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Distinguishing flanking k-mers

A `k`-mer pseudoalignment index built from target sequences `T` (such as transcripts) mismaps
reads that come from elsewhere but share long substrings with the targets. Sullivan et al. (2025)
add to the index only those `k`-mers of a D-list `D` of background sequences (by default the
genome) that flank such shared stretches: along a sequence of `D`, the `k`-mer right before a
maximal run of consecutive `k`-mers of `T` and the `k`-mer right after it. These distinguishing
flanking `k`-mers (DFKs) are left uncoloured in the index, so that a read containing one is
masked. Only the set of DFKs is modelled here, not the index, its colours, pseudoalignment or
masking.

Here `kmerSet k S` is the set of distinct `k`-mers of the sequences `S`. The `k`-mers of the de
Bruijn graph of the targets, compacted or not, are those of `kmerSet k T`, so `N_k` and `M_k` are
the cardinalities of `kmerSet k T` and `kmerSet k D`. Each `(k + 1)`-mer `w` of a sequence is an
edge of its de Bruijn multigraph of order `k + 1` (`deBruijnEdges`), from its first `k`-mer
`w.dropLast` to its last `k`-mer `w.tail`; `distinguishingFlankingKmers k T D` takes, over these
edges for the sequences of `D`, the endpoint outside `kmerSet k T` of each edge whose other
endpoint is in it.

## Main results

* `mem_distinguishingFlankingKmers_iff_flank`: the DFKs are exactly the `k`-mers that are not
  `k`-mers of `T` and lie, in a sequence `s` of `D`, immediately upstream or immediately downstream
  of a substring of `s` of length at least `k` that is contained in a sequence of `T` but,
  extended by one letter of `s` to the left or to the right, is contained in no sequence of `T`
  (`IsMaximalShared`; maximality is that of an occurrence in `s`, not among shared strings).
* `card_distinguishingFlankingKmers_le`: over an alphabet of `q` letters, at most `q` DFKs precede
  a word and at most `q` follow it, at most `q - 1` on a side where a `k`-mer of `T` precedes or
  follows it, and there are at most `min(2 q N_k, M_k)` DFKs.
* `card_distinguishingFlankingKmers_le_of_card_eq_four`: over a four-letter alphabet such as
  `{A, C, G, T}`, at most four DFKs on each side of a `k`-mer of `T`, at most three on a side
  where a `k`-mer of `T` flanks it, and at most `min(8 N_k, M_k) ≤ 8 min(N_k, M_k)` DFKs.

The bound is attained: for `k = 3`, the target `ACG` and the D-list `AACGA`, `CACGC`, `GACGG`,
`TACGT` there are eight DFKs and `N_k = 1`, as the tests check. The source's Lemma 1 states that
the worst-case space of the DFKs is `O(min(N_k, M_k))`; counting the stored `k`-mers, this holds
with constant `8` (`card_distinguishingFlankingKmers_le_of_card_eq_four`). Its proof derives
`min(6 N_k, M_k)` by assuming that a `k`-mer of the de Bruijn graph flanks every `k`-mer of the
graph on each side; this example shows that `6 N_k` fails without that, so the proof's constant
`6` becomes `8`.

The source's printed Algorithm 1 uses `lb = -1` both for a leading position not yet set and for
a run of `k`-mers of the graph that starts at position `0`. When such a run continues on another
unitig, or at another position of its unitig, the pseudocode sets `lb` again, and then adds a
`k`-mer of the graph as a leading DFK: for `k = 2`, the targets `ACG` and `ACT` and the D-list
`ACGA`, it adds `AC` as well as `GA`. Like the source's prose and the proof of Lemma 1, which take
the flanking `k`-mers that are not in the graph, `distinguishingFlankingKmers` corrects that slip
and gives `GA` alone there, as the tests check.

As in the source's own description of its algorithm, a `k`-mer is not identified with its reverse
complement and each DFK is a single `k`-mer (an overhang of one); the canonical `k`-mers and the
longer overhangs of its implementation are not treated.

## References

* D. K. Sullivan, K. E. Hjörleifsson, N. P. Swarna, C. Oakes, G. Holley, P. Melsted and
  L. Pachter, *Accurate quantification of nascent and mature RNAs from single-cell and
  single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods
  ("The D-list", "Generating DFKs", Algorithm 1 and Lemma 1),
  <https://doi.org/10.1093/nar/gkae1137>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.DistinguishingFlankingKmers

open Finset Cslib.Bioinformatics.Assembly.DeBruijn Cslib.Bioinformatics.Assembly.BidirectedDeBruijn

variable {α : Type*}

private theorem mem_deBruijnEdges_succ {k : ℕ} {s : List α} {e : List α × List α} :
    e ∈ deBruijnEdges (k + 1) s ↔
      ∃ p, p + k + 1 ≤ s.length ∧ e = ((s.drop p).take k, (s.drop (p + 1)).take k) := by
  simp only [deBruijnEdges, kmers, List.map_map, List.mem_map, List.mem_range, Function.comp_def,
    kmerEdge]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, by omega, ?_⟩
    rw [List.dropLast_take (by simp; omega), List.tail_take_eq_take_tail, List.tail_drop]
    rfl
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, by omega, ?_⟩
    rw [List.dropLast_take (by simp; omega), List.tail_take_eq_take_tail, List.tail_drop]
    rfl

private theorem tail_eq_dropLast_of_mem_deBruijnEdges {n : ℕ} {s : List α}
    {e : List α × List α} (he : e ∈ deBruijnEdges n s) : e.1.tail = e.2.dropLast := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp he
  exact List.tail_dropLast

private theorem take_drop_mem_kmers {k p : ℕ} {s : List α} (h : p + k ≤ s.length) :
    (s.drop p).take k ∈ kmers k s :=
  List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), rfl⟩

private theorem extract_infix_extract {s : List α} {i j i' j' : ℕ} (hi : i ≤ i') (hj : j' ≤ j) :
    s.extract i' j' <:+: s.extract i j := by
  have h : s.extract i' j' = ((s.extract i j).drop (i' - i)).take (j' - i') := by
    simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
    rw [show i + (i' - i) = i' by omega, show min (j' - i') (j - i - (i' - i)) = j' - i' by omega]
  rw [h]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem extract_eq_take_drop' (s : List α) (p k : ℕ) :
    s.extract p (p + k) = (s.drop p).take k := by
  simp [List.extract_eq_take_drop]

/-- **Maximal shared substrings for distinguishing flanking k-mers.** For target sequences `T`,
a sequence `s` and positions `i` and `j`, `IsMaximalShared T s i j` holds when `i ≤ j ≤ |s|`, the
substring `s.extract i j` (the letters of `s` at the positions `i ≤ p < j`) is contained in some
sequence of `T`, and it is maximal: extended by one letter of `s` to the left (when `0 < i`) or to
the right (when `j < |s|`), it is contained in no sequence of `T`.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods,
"The D-list". -/
def IsMaximalShared (T : List (List α)) (s : List α) (i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ s.length ∧ (∃ t ∈ T, s.extract i j <:+: t) ∧
    (0 < i → ∀ t ∈ T, ¬s.extract (i - 1) j <:+: t) ∧
    (j < s.length → ∀ t ∈ T, ¬s.extract i (j + 1) <:+: t)

variable [DecidableEq α]

-- The distinct `k`-mers of the sequences `S`.
def kmerSet (k : ℕ) (S : List (List α)) : Finset (List α) :=
  (S.flatMap (kmers k)).toFinset

theorem mem_kmerSet {k : ℕ} {S : List (List α)} {x : List α} :
    x ∈ kmerSet k S ↔ ∃ s ∈ S, x.length = k ∧ x <:+: s := by
  simp [kmerSet, mem_kmers_iff]

/-- **Distinguishing flanking k-mers.** Given a `k`-mer length `k`, target sequences `T` and a
D-list `D` of background sequences, the distinguishing flanking `k`-mers (DFKs) come from the
edges of the de Bruijn multigraphs of order `k + 1` of the sequences of `D`
(`deBruijnEdges (k + 1)`): each `(k + 1)`-mer `w` of a sequence of `D` gives the edge from its
first `k`-mer `u = w.dropLast` to its last `k`-mer `v = w.tail`, and `u` is a DFK when `v` is a
`k`-mer of a sequence of `T` and `u` is not, while `v` is a DFK when `u` is a `k`-mer of a
sequence of `T` and `v` is not.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods,
"The D-list" and "Generating DFKs", Algorithm 1. -/
def distinguishingFlankingKmers (k : ℕ) (T D : List (List α)) : Finset (List α) :=
  (D.flatMap fun s => (deBruijnEdges (k + 1) s).flatMap fun e =>
    (if e.1 ∉ kmerSet k T ∧ e.2 ∈ kmerSet k T then [e.1] else []) ++
      if e.1 ∈ kmerSet k T ∧ e.2 ∉ kmerSet k T then [e.2] else []).toFinset

theorem mem_distinguishingFlankingKmers {k : ℕ} {T D : List (List α)} {x : List α} :
    x ∈ distinguishingFlankingKmers k T D ↔ ∃ s ∈ D, ∃ e ∈ deBruijnEdges (k + 1) s,
      (e.1 = x ∧ e.1 ∉ kmerSet k T ∧ e.2 ∈ kmerSet k T) ∨
        (e.2 = x ∧ e.1 ∈ kmerSet k T ∧ e.2 ∉ kmerSet k T) := by
  simp only [distinguishingFlankingKmers, List.mem_toFinset, List.mem_flatMap, List.mem_append]
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun e =>
    and_congr_right fun _ => or_congr ?_ ?_
  · split_ifs with h <;> simp [h, eq_comm]
  · split_ifs with h <;> simp [h, eq_comm]

/-- **Distinguishing flanking k-mers flank maximal shared substrings.** A word `x` is a
distinguishing flanking `k`-mer of the targets `T` and the D-list `D` exactly when `x` is not a
`k`-mer of a sequence of `T` and, for some sequence `s` of `D` and positions `i + k ≤ j ≤ |s|`
such that the substring `s.extract i j` (the letters of `s` at the positions `i ≤ p < j`) is
contained in some sequence of `T` but, extended by one letter of `s` to the left or to the right,
is contained in no sequence of `T` (`IsMaximalShared`), `x` is the `k`-mer of `s` immediately
upstream of that substring (starting at position `i - 1`, for `0 < i`) or the one immediately
downstream of it (ending at position `j`, for `j < |s|`).

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods,
"The D-list". -/
theorem mem_distinguishingFlankingKmers_iff_flank {k : ℕ} {T D : List (List α)} {x : List α} :
    x ∈ distinguishingFlankingKmers k T D ↔ x ∉ kmerSet k T ∧ ∃ s ∈ D, ∃ i j, i + k ≤ j ∧
      IsMaximalShared T s i j ∧ ((0 < i ∧ x = s.extract (i - 1) (i - 1 + k)) ∨
        (j < s.length ∧ x = s.extract (j + 1 - k) (j + 1))) := by
  constructor
  · intro hx
    obtain ⟨s, hs, e, he, h⟩ := mem_distinguishingFlankingKmers.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_deBruijnEdges_succ.mp he
    rcases h with ⟨rfl, hu, hv⟩ | ⟨rfl, hu, hv⟩
    · -- `x` is upstream: extend the shared `k`-mer at `p + 1` as far to the right as possible.
      refine ⟨hu, s, hs, ?_⟩
      obtain ⟨t, ht, -, hvt⟩ := mem_kmerSet.mp hv
      let P : ℕ → Prop := fun m => ∃ t ∈ T, s.extract (p + 1) m <:+: t
      have hP : P (p + 1 + k) := ⟨t, ht, by rwa [extract_eq_take_drop']⟩
      set j := Nat.findGreatest P s.length with hj
      have hj₁ : p + 1 + k ≤ j := Nat.le_findGreatest (by omega) hP
      have hj₂ : j ≤ s.length := Nat.findGreatest_le _
      have hj₃ : P j := Nat.findGreatest_spec (by omega) hP
      refine ⟨p + 1, j, by omega,
        ⟨by omega, hj₂, hj₃, fun _ t' ht' hinf => hu ?_, fun hjs t' ht' hinf => ?_⟩,
        Or.inl ⟨by omega, by simp⟩⟩
      · refine mem_kmerSet.mpr ⟨t', ht', by simp; omega, ?_⟩
        rw [← extract_eq_take_drop']
        have hinf' : s.extract p j <:+: t' := by simpa using hinf
        exact (extract_infix_extract (s := s) (i := p) (j := j) le_rfl (by omega)).trans hinf'
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hjs ⟨t', ht', hinf⟩
    · -- `x` is downstream: extend the shared `k`-mer at `p` as far to the left as possible.
      refine ⟨hv, s, hs, ?_⟩
      obtain ⟨t, ht, -, hut⟩ := mem_kmerSet.mp hu
      have hQ : ∃ n, n ≤ p ∧ ∃ t ∈ T, s.extract n (p + k) <:+: t :=
        ⟨p, le_rfl, t, ht, by rwa [extract_eq_take_drop']⟩
      obtain ⟨hi₁, hi₂⟩ := Nat.find_spec hQ
      refine ⟨Nat.find hQ, p + k, by omega,
        ⟨by omega, by omega, hi₂, fun hi t' ht' hinf => ?_, fun _ t' ht' hinf => hv ?_⟩,
        Or.inr ⟨by omega, ?_⟩⟩
      · exact Nat.find_min hQ (show Nat.find hQ - 1 < Nat.find hQ by omega)
          ⟨by omega, t', ht', hinf⟩
      · refine mem_kmerSet.mpr ⟨t', ht', by simp; omega, ?_⟩
        change (s.drop (p + 1)).take k <:+: t'
        rw [← extract_eq_take_drop']
        exact (extract_infix_extract (s := s) (i := Nat.find hQ) (j := p + k + 1) (i' := p + 1)
          (j' := p + 1 + k) (by omega) (by omega)).trans hinf
      · rw [show p + k + 1 - k = p + 1 by omega, show p + k + 1 = p + 1 + k by omega,
          extract_eq_take_drop']
  · rintro ⟨hx, s, hs, i, j, hij, ⟨-, hjs, ⟨t, ht, hinf⟩, -, -⟩, h⟩
    refine mem_distinguishingFlankingKmers.mpr ⟨s, hs, ?_⟩
    rcases h with ⟨hi, rfl⟩ | ⟨hj, rfl⟩
    · have hx' : (s.drop (i - 1)).take k ∉ kmerSet k T := by rwa [← extract_eq_take_drop']
      refine ⟨((s.drop (i - 1)).take k, (s.drop i).take k),
        mem_deBruijnEdges_succ.mpr ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]⟩,
        Or.inl ⟨by rw [extract_eq_take_drop'], hx', ?_⟩⟩
      refine mem_kmerSet.mpr ⟨t, ht, by simp; omega, ?_⟩
      change (s.drop i).take k <:+: t
      rw [← extract_eq_take_drop']
      exact (extract_infix_extract (s := s) (i := i) (j := j) le_rfl hij).trans hinf
    · have he : s.extract (j + 1 - k) (j + 1) = (s.drop (j + 1 - k)).take k := by
        rw [← extract_eq_take_drop', show j + 1 - k + k = j + 1 by omega]
      rw [he] at hx ⊢
      refine ⟨((s.drop (j - k)).take k, (s.drop (j + 1 - k)).take k),
        mem_deBruijnEdges_succ.mpr ⟨j - k, by omega, by rw [show j - k + 1 = j + 1 - k by omega]⟩,
        Or.inr ⟨rfl, ?_, hx⟩⟩
      refine mem_kmerSet.mpr ⟨t, ht, by simp; omega, ?_⟩
      change (s.drop (j - k)).take k <:+: t
      rw [← extract_eq_take_drop', show j - k + k = j by omega]
      exact (extract_infix_extract (s := s) (i := i) (j := j) (by omega) le_rfl).trans hinf

private theorem length_of_mem {k : ℕ} {T D : List (List α)} {x : List α}
    (hx : x ∈ distinguishingFlankingKmers k T D) : x.length = k ∧ 0 < k ∧ x ∉ kmerSet k T := by
  obtain ⟨s, -, e, he, h⟩ := mem_distinguishingFlankingKmers.mp hx
  obtain ⟨p, hp, rfl⟩ := mem_deBruijnEdges_succ.mp he
  rcases h with ⟨rfl, hu, hv⟩ | ⟨rfl, hu, hv⟩
  · refine ⟨by simp; omega, Nat.pos_of_ne_zero fun hk => ?_, hu⟩
    subst hk
    exact hu (by simpa using hv)
  · refine ⟨by simp; omega, Nat.pos_of_ne_zero fun hk => ?_, hv⟩
    subst hk
    exact hv (by simpa using hu)

-- Every distinguishing flanking `k`-mer is a `k`-mer of a sequence of the D-list.
theorem distinguishingFlankingKmers_subset_kmerSet (k : ℕ) (T D : List (List α)) :
    distinguishingFlankingKmers k T D ⊆ kmerSet k D := by
  intro x hx
  obtain ⟨s, hs, e, he, h⟩ := mem_distinguishingFlankingKmers.mp hx
  obtain ⟨p, hp, rfl⟩ := mem_deBruijnEdges_succ.mp he
  simp only [kmerSet, List.mem_toFinset, List.mem_flatMap]
  rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨s, hs, take_drop_mem_kmers (by omega)⟩
  · exact ⟨s, hs, take_drop_mem_kmers (by omega)⟩

-- Every distinguishing flanking `k`-mer `x` precedes (`x.tail = y.dropLast`) or follows
-- (`x.dropLast = y.tail`) a `k`-mer `y` of a sequence of the targets.
theorem exists_flanked_of_mem {k : ℕ} {T D : List (List α)} {x : List α}
    (hx : x ∈ distinguishingFlankingKmers k T D) :
    ∃ y ∈ kmerSet k T, x.tail = y.dropLast ∨ x.dropLast = y.tail := by
  obtain ⟨s, -, e, he, h⟩ := mem_distinguishingFlankingKmers.mp hx
  have hte := tail_eq_dropLast_of_mem_deBruijnEdges he
  rcases h with ⟨rfl, -, hv⟩ | ⟨rfl, hu, -⟩
  · exact ⟨e.2, hv, Or.inl hte⟩
  · exact ⟨e.1, hu, Or.inr hte.symm⟩

private theorem eq_empty_of_eq_zero {k : ℕ} (hk : k = 0) (T D : List (List α)) :
    distinguishingFlankingKmers k T D = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => (length_of_mem hx).2.1.ne' hk

private theorem card_filter_tail_le [Fintype α] (k : ℕ) (T D : List (List α)) (y : List α) :
    ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤ Fintype.card α ∧
      ((∃ z ∈ kmerSet k T, z.tail = y.dropLast) →
        ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤
          Fintype.card α - 1) := by
  have hsub (a : Finset α) (ha : ∀ c, c :: y.dropLast ∈ distinguishingFlankingKmers k T D → c ∈ a) :
      (distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast) ⊆
        a.image (· :: y.dropLast) := by
    intro x hx
    obtain ⟨hx, hxy⟩ := mem_filter.mp hx
    obtain ⟨hl, hk, -⟩ := length_of_mem hx
    obtain ⟨c, x', rfl⟩ := List.exists_cons_of_length_pos (l := x) (by omega)
    simp only [List.tail_cons] at hxy
    subst hxy
    exact mem_image.mpr ⟨c, ha c hx, rfl⟩
  refine ⟨(card_le_card (hsub univ fun _ _ => mem_univ _)).trans
    (card_image_le.trans card_univ.le), ?_⟩
  rintro ⟨z, hz, hzy⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [eq_empty_of_eq_zero hk]
  obtain ⟨-, -, hzl, -⟩ := mem_kmerSet.mp hz
  obtain ⟨c₀, z', rfl⟩ := List.exists_cons_of_length_pos (l := z) (by omega)
  simp only [List.tail_cons] at hzy
  subst hzy
  refine (card_le_card (hsub (univ.erase c₀) fun c hc => mem_erase.mpr ⟨?_, mem_univ _⟩)).trans
    (card_image_le.trans (by rw [card_erase_of_mem (mem_univ _), card_univ]))
  rintro rfl
  exact (length_of_mem hc).2.2 hz

private theorem card_filter_dropLast_le [Fintype α] (k : ℕ) (T D : List (List α)) (y : List α) :
    ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤ Fintype.card α ∧
      ((∃ z ∈ kmerSet k T, z.dropLast = y.tail) →
        ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤
          Fintype.card α - 1) := by
  have hsub (a : Finset α) (ha : ∀ c, y.tail ++ [c] ∈ distinguishingFlankingKmers k T D → c ∈ a) :
      (distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail) ⊆
        a.image (y.tail ++ [·]) := by
    intro x hx
    obtain ⟨hx, hxy⟩ := mem_filter.mp hx
    have hne : x ≠ [] := by
      obtain ⟨hl, hk, -⟩ := length_of_mem hx
      rintro rfl
      simp at hl
      omega
    have hx' : y.tail ++ [x.getLast hne] = x := by rw [← hxy, List.dropLast_append_getLast hne]
    exact mem_image.mpr ⟨x.getLast hne, ha _ (by rw [hx']; exact hx), hx'⟩
  refine ⟨(card_le_card (hsub univ fun _ _ => mem_univ _)).trans
    (card_image_le.trans card_univ.le), ?_⟩
  rintro ⟨z, hz, hzy⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [eq_empty_of_eq_zero hk]
  have hne : z ≠ [] := by
    obtain ⟨-, -, hzl, -⟩ := mem_kmerSet.mp hz
    rintro rfl
    simp at hzl
    omega
  have hz' : y.tail ++ [z.getLast hne] = z := by rw [← hzy, List.dropLast_append_getLast hne]
  refine (card_le_card (hsub (univ.erase (z.getLast hne)) fun c hc =>
    mem_erase.mpr ⟨?_, mem_univ _⟩)).trans
    (card_image_le.trans (by rw [card_erase_of_mem (mem_univ _), card_univ]))
  rintro rfl
  exact (length_of_mem hc).2.2 (by rw [hz']; exact hz)

private theorem card_le_two_mul [Fintype α] (k : ℕ) (T D : List (List α)) :
    (distinguishingFlankingKmers k T D).card ≤ 2 * Fintype.card α * (kmerSet k T).card := by
  have hsub : distinguishingFlankingKmers k T D ⊆ (kmerSet k T).biUnion fun y =>
      (distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast) ∪
        (distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail) := by
    intro x hx
    obtain ⟨y, hy, h⟩ := exists_flanked_of_mem hx
    refine mem_biUnion.mpr ⟨y, hy, ?_⟩
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
  calc (distinguishingFlankingKmers k T D).card
      ≤ ((kmerSet k T).biUnion fun y =>
          (distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast) ∪
            (distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card :=
        card_le_card hsub
    _ ≤ (kmerSet k T).card * (2 * Fintype.card α) :=
        card_biUnion_le_card_mul _ _ _ fun y _ => (card_union_le _ _).trans (by
          have h₁ := (card_filter_tail_le k T D y).1
          have h₂ := (card_filter_dropLast_le k T D y).1
          omega)
    _ = 2 * Fintype.card α * (kmerSet k T).card := mul_comm _ _

/-- **Distinguishing flanking k-mers over q letters number at most min(2q N_k, M_k).** Over an
alphabet of `q` letters, for a `k`-mer length `k`, target sequences `T` and a D-list `D`, where
`N_k` and `M_k` are the numbers of distinct `k`-mers of the sequences of `T` and of `D`: at most
`q` distinguishing flanking `k`-mers `x` precede a word `y` (`x.tail = y.dropLast`), and at most
`q - 1` when a `k`-mer of a sequence of `T` precedes `y`; at most `q` follow `y`
(`x.dropLast = y.tail`), and at most `q - 1` when a `k`-mer of a sequence of `T` follows `y`; and
there are at most `min(2 q N_k, M_k)` DFKs.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods,
"Generating DFKs", Lemma 1 (the `O(min(N_k, M_k))` space bound over four letters) and its proof,
whose bound `min(6 N_k, M_k)` assumes that every `k`-mer of the de Bruijn graph has a neighbour in
it on each side. -/
theorem card_distinguishingFlankingKmers_le [Fintype α] (k : ℕ) (T D : List (List α)) :
    (∀ y : List α,
      ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤ Fintype.card α ∧
        ((∃ z ∈ kmerSet k T, z.tail = y.dropLast) →
          ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤
            Fintype.card α - 1)) ∧
    (∀ y : List α,
      ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤ Fintype.card α ∧
        ((∃ z ∈ kmerSet k T, z.dropLast = y.tail) →
          ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤
            Fintype.card α - 1)) ∧
    (distinguishingFlankingKmers k T D).card ≤
      min (2 * Fintype.card α * (kmerSet k T).card) (kmerSet k D).card :=
  ⟨card_filter_tail_le k T D, card_filter_dropLast_le k T D,
    le_min (card_le_two_mul k T D)
      (card_le_card (distinguishingFlankingKmers_subset_kmerSet k T D))⟩

/-- **Distinguishing flanking k-mers number at most min(8 N_k, M_k).** Over a four-letter
alphabet such as `{A, C, G, T}`, for a `k`-mer length `k`, target sequences `T` and a D-list `D`,
where `N_k` and `M_k` are the numbers of distinct `k`-mers of the sequences of `T` and of `D`:
each `k`-mer `y` of a sequence of `T` is preceded (`x.tail = y.dropLast`) by at most four
distinguishing flanking `k`-mers `x`, and by at most three when a `k`-mer of a sequence of `T`
precedes it, and is likewise followed (`x.dropLast = y.tail`) by at most four, and by at most
three when a `k`-mer of a sequence of `T` follows it; there are at most `min(8 N_k, M_k)` DFKs,
hence at most `8 min(N_k, M_k)`, so their number is `O(min(N_k, M_k))` with constant `8`.

Source: D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell
and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods,
"Generating DFKs", Lemma 1 (the `O(min(N_k, M_k))` space bound) and its proof, whose bound
`min(6 N_k, M_k)` assumes that every `k`-mer of the de Bruijn graph has a neighbour in it on each
side; without that assumption, the bound here has `8` in place of `6`. -/
theorem card_distinguishingFlankingKmers_le_of_card_eq_four [Fintype α]
    (hα : Fintype.card α = 4) (k : ℕ) (T D : List (List α)) :
    (∀ y ∈ kmerSet k T,
      ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤ 4 ∧
        ((∃ z ∈ kmerSet k T, z.tail = y.dropLast) →
          ((distinguishingFlankingKmers k T D).filter (·.tail = y.dropLast)).card ≤ 3)) ∧
    (∀ y ∈ kmerSet k T,
      ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤ 4 ∧
        ((∃ z ∈ kmerSet k T, z.dropLast = y.tail) →
          ((distinguishingFlankingKmers k T D).filter (·.dropLast = y.tail)).card ≤ 3)) ∧
    (distinguishingFlankingKmers k T D).card ≤ min (8 * (kmerSet k T).card) (kmerSet k D).card ∧
    (distinguishingFlankingKmers k T D).card ≤ 8 * min (kmerSet k T).card (kmerSet k D).card := by
  obtain ⟨hl, hr, hc⟩ := card_distinguishingFlankingKmers_le k T D
  rw [hα] at hl hr hc
  refine ⟨fun y _ => hl y, fun y _ => hr y, hc, ?_⟩
  omega

end Cslib.Bioinformatics.Indexing.DistinguishingFlankingKmers
