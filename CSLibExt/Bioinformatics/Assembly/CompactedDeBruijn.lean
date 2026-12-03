/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-!
# Unitigs and the compacted de Bruijn graph

The node-centric de Bruijn graph of a finite set `K` of `k`-mers (`deBruijnAdj K`) has vertex set
`K` and an edge `u → v` when the de Bruijn edge `kmerEdge u` of `u` ends where that of `v` starts,
`u.tail = v.dropLast`: the length-`(k-1)` suffix of `u` is the length-`(k-1)` prefix of `v`. A
non-branching path (`IsNonBranching`) is a nonempty list of pairwise distinct elements of `K` in
which every step `u → v` is an edge with `u` of out-degree `1` and `v` of in-degree `1`, and a
unitig (`IsUnitig`) is a non-branching path that no element of `K` extends at either end. A unitig
is circular when its last element and its first also form such a step; its elements then form a
cycle of in- and out-degree `1`, and each of its rotations is a unitig. The vertices of the
compacted de Bruijn graph (`compactedVertices`) are the unitigs, a circular one taken once, as its
rotation that starts at its least element (this needs a linear order on the alphabet); a vertex
`P` spells the string `spell P`. Its edges (`compactedAdj`) join `P` to `Q` when the last element
of `P` and the first of `Q` form an edge of the de Bruijn graph.

## Main results

`compactedDeBruijn_properties`, for `1 ≤ k` and a finite set `K` of words of length `k` over a
linearly ordered alphabet:

* a unitig of `ℓ` elements spells a string of `k + ℓ - 1` letters whose `k`-mers are the unitig;
* the unitigs partition `K`: each element of `K` lies on exactly one vertex of the compacted
  graph, two unitigs that share an element are rotations of one another, a unitig differs from
  the vertex it is a rotation of only when it is circular, the elements of a circular unitig have
  in- and out-degree `1`, and every cycle of elements of in- and out-degree `1` is a circular
  unitig;
* compaction keeps the walks: reading a walk of the compacted graph at `k`-mer resolution, from
  an offset in its first vertex to an offset before the end of its last one (`reading`), gives a
  walk of the de Bruijn graph, and each walk of the de Bruijn graph is read so from exactly one walk
  with offsets. So both graphs spell the same strings: those of at least `k` letters whose `k`-mers
  all lie in `K`. A walk is the list of `k`-mers of its string, and its steps are the de Bruijn
  edges of order `k + 1` of that string (`zip_tail_kmers`);
* the compacted graph has at most `|K|` vertices.

The graph-theoretic statements hold for every finite set of words; only those about spelled
strings use that the words have length `k ≥ 1`.

## Notes

* The source works over the alphabet `{A, C, G, T}`; here any alphabet with decidable equality
  will do, and the linear order serves only to choose where a circular unitig is cut.
* The source proves that the maximal unitigs partition `K` for inputs without circular unitigs,
  which its algorithm's output strings cannot represent; here a circular unitig is a vertex of the
  compacted graph like any other, with an edge to itself.
* The bidirected de Bruijn graph, in which a `k`-mer and its reverse complement are identified,
  and the BCALM 2 algorithm are not formalized here.

## References

* R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data quickly
  and in low memory*, Bioinformatics 32(12) (2016) i201–i208: Section 3 (definitions) and
  Section 5, Lemma 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.CompactedDeBruijn

open Cslib.Bioinformatics.Assembly.DeBruijn

variable {α : Type*} [DecidableEq α]

/-- **De Bruijn graph of a set of `k`-mers.** For a finite set `K` of words,
`deBruijnAdj K u v` says that `u → v` is an edge of the node-centric de Bruijn graph of `K`: `u`
and `v` lie in `K`, and the de Bruijn edge `kmerEdge u` of `u` ends where the de Bruijn edge
`kmerEdge v` of `v` starts, that is `u.tail = v.dropLast`. For `k`-mers this says that the
length-`(k-1)` suffix of `u` equals the length-`(k-1)` prefix of `v`. The graph has vertex set `K`
and these edges, self-loops included.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 3. -/
def deBruijnAdj (K : Finset (List α)) (u v : List α) : Prop :=
  u ∈ K ∧ v ∈ K ∧ (kmerEdge u).2 = (kmerEdge v).1

instance (K : Finset (List α)) : DecidableRel (deBruijnAdj K) := fun u v => by
  unfold deBruijnAdj
  infer_instance

-- The out-degree of `u` in the de Bruijn graph of `K`.
def outDeg (K : Finset (List α)) (u : List α) : ℕ := (K.filter (deBruijnAdj K u)).card

-- The in-degree of `v` in the de Bruijn graph of `K`.
def inDeg (K : Finset (List α)) (v : List α) : ℕ := (K.filter (fun u => deBruijnAdj K u v)).card

-- A forced step `u → v`: an edge whose source has out-degree `1` and whose target has
-- in-degree `1` (the source calls `u` and `v` compactable).
def Forced (K : Finset (List α)) (u v : List α) : Prop :=
  deBruijnAdj K u v ∧ outDeg K u = 1 ∧ inDeg K v = 1

instance (K : Finset (List α)) : DecidableRel (Forced K) := fun u v => by
  unfold Forced
  infer_instance

/-- **Non-branching path of a de Bruijn graph.** For a finite set `K` of words, a list
`p = [v₁, …, vₗ]` with `ℓ ≥ 1` of pairwise distinct elements of `K` such that, for `1 ≤ i < ℓ`,
`vᵢ → vᵢ₊₁` is an edge of the de Bruijn graph of `K` (`deBruijnAdj K`), `vᵢ` has out-degree `1`
and `vᵢ₊₁` has in-degree `1`.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 3 (there called a
unitig). -/
def IsNonBranching (K : Finset (List α)) (p : List (List α)) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v ∈ K) ∧ p.Nodup ∧ p.IsChain (Forced K)

instance (K : Finset (List α)) : DecidablePred (IsNonBranching K) := fun p => by
  unfold IsNonBranching
  infer_instance

/-- **Unitig of a de Bruijn graph.** For a finite set `K` of words, a maximal non-branching path
of the de Bruijn graph of `K`: a non-branching path `p` (`IsNonBranching K p`) that no `u ∈ K`
extends at either end, so that neither `u :: p` nor `p ++ [u]` is a non-branching path.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 3 (there a maximal
unitig). -/
def IsUnitig (K : Finset (List α)) (p : List (List α)) : Prop :=
  IsNonBranching K p ∧ ∀ u ∈ K, ¬IsNonBranching K (u :: p) ∧ ¬IsNonBranching K (p ++ [u])

instance (K : Finset (List α)) : DecidablePred (IsUnitig K) := fun p => by
  unfold IsUnitig
  infer_instance

-- A path is circular when its last element and its first form a forced step.
def IsCircular (K : Finset (List α)) (p : List (List α)) : Prop :=
  ∃ u ∈ p.head?, ∃ v ∈ p.getLast?, Forced K v u

instance (K : Finset (List α)) : DecidablePred (IsCircular K) := fun p => by
  unfold IsCircular
  infer_instance

-- The non-branching paths of at most `n + 1` elements, each obtained from a shorter one by a
-- forced step at its end.
def forcedPaths (K : Finset (List α)) : ℕ → Finset (List (List α))
  | 0 => K.image fun v => [v]
  | n + 1 => forcedPaths K n ∪ (((forcedPaths K n) ×ˢ K).filter
      fun x => IsNonBranching K (x.1 ++ [x.2])).image fun x => x.1 ++ [x.2]

-- The unitigs of `K`, as a finite set.
def unitigs (K : Finset (List α)) : Finset (List (List α)) :=
  (forcedPaths K K.card).filter (IsUnitig K)

/-- **Vertices of the compacted de Bruijn graph.** For a finite set `K` of words over a linearly
ordered alphabet, the unitigs `p` of the de Bruijn graph of `K` (`IsUnitig K p`) that are not
circular, and the circular ones whose first element is their least in the lexicographic order of
words. A unitig is circular when its last element `v` and its first element `u` form an edge
`v → u` with `v` of out-degree `1` and `u` of in-degree `1`.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Sections 1 and 3 (compaction
turns each maximal unitig into a single vertex). -/
def compactedVertices [LinearOrder α] (K : Finset (List α)) : Finset (List (List α)) :=
  (unitigs K).filter fun p => IsCircular K p → ∀ u ∈ p.head?, ∀ v ∈ p, u ≤ v

/-- **Edges of the compacted de Bruijn graph.** For a finite set `K` of words over a linearly
ordered alphabet and vertices `P` and `Q` of the compacted de Bruijn graph of `K`
(`compactedVertices K`), `P → Q` is an edge when the last element `u` of `P` and the first element
`v` of `Q` form an edge `u → v` of the de Bruijn graph of `K`: for `k`-mers, a `(k-1)`-overlap
between the end of `P` and the start of `Q`.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 1 (compaction turns
each unitig into a single vertex). -/
def compactedAdj [LinearOrder α] (K : Finset (List α)) (P Q : List (List α)) : Prop :=
  P ∈ compactedVertices K ∧ Q ∈ compactedVertices K ∧
    ∃ u ∈ P.getLast?, ∃ v ∈ Q.head?, deBruijnAdj K u v

instance [LinearOrder α] (K : Finset (List α)) : DecidableRel (compactedAdj K) := fun P Q => by
  unfold compactedAdj
  infer_instance

-- A walk of the de Bruijn graph of `K`: a nonempty list of elements of `K`, consecutive ones
-- joined by edges.
def IsWalk (K : Finset (List α)) (W : List (List α)) : Prop :=
  W ≠ [] ∧ (∀ w ∈ W, w ∈ K) ∧ W.IsChain (deBruijnAdj K)

instance (K : Finset (List α)) : DecidablePred (IsWalk K) := fun W => by
  unfold IsWalk
  infer_instance

-- A walk `Ps` of the compacted graph read at `k`-mer resolution, from offset `a` in its first
-- vertex to offset `b` before the end of its last vertex: the concatenated `k`-mers of the
-- vertices, with `a` of them dropped at the front and `b` at the back.
def reading (Ps : List (List (List α))) (a b : ℕ) : List (List α) :=
  (Ps.flatten.drop a).take (Ps.flatten.length - a - b)

-- `(Ps, a, b)` is a walk of the compacted graph with valid offsets.
def IsOffsetWalk [LinearOrder α] (K : Finset (List α)) (Ps : List (List (List α))) (a b : ℕ) :
    Prop :=
  Ps ≠ [] ∧ (∀ P ∈ Ps, P ∈ compactedVertices K) ∧ Ps.IsChain (compactedAdj K) ∧
    (∀ P ∈ Ps.head?, a < P.length) ∧ (∀ P ∈ Ps.getLast?, b < P.length) ∧
    (Ps.length = 1 → ∀ P ∈ Ps.head?, a + b < P.length)

instance [LinearOrder α] (K : Finset (List α)) (Ps : List (List (List α))) (a b : ℕ) :
    Decidable (IsOffsetWalk K Ps a b) := by
  unfold IsOffsetWalk
  infer_instance

section Graph

variable {K : Finset (List α)}

private theorem forced_adj {u v : List α} (h : Forced K u v) : deBruijnAdj K u v := h.1

-- An edge out of the source of a forced step is that step.
theorem eq_of_forced_of_adj {u v w : List α} (h : Forced K u v) (h' : deBruijnAdj K u w) :
    w = v := by
  have hv : v ∈ K.filter (deBruijnAdj K u) := Finset.mem_filter.2 ⟨h.1.2.1, h.1⟩
  have hw : w ∈ K.filter (deBruijnAdj K u) := Finset.mem_filter.2 ⟨h'.2.1, h'⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h.2.1
  rw [hx, Finset.mem_singleton] at hv hw
  rw [hv, hw]

-- An edge into the target of a forced step is that step.
theorem eq_of_forced_of_adj' {u v w : List α} (h : Forced K u v) (h' : deBruijnAdj K w v) :
    w = u := by
  have hu : u ∈ K.filter (fun x => deBruijnAdj K x v) := Finset.mem_filter.2 ⟨h.1.1, h.1⟩
  have hw : w ∈ K.filter (fun x => deBruijnAdj K x v) := Finset.mem_filter.2 ⟨h'.1, h'⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h.2.2
  rw [hx, Finset.mem_singleton] at hu hw
  rw [hu, hw]

theorem IsNonBranching.ne_nil {p : List (List α)} (h : IsNonBranching K p) : p ≠ [] := h.1

theorem IsNonBranching.mem {p : List (List α)} (h : IsNonBranching K p) {v : List α}
    (hv : v ∈ p) : v ∈ K := h.2.1 v hv

theorem IsNonBranching.nodup {p : List (List α)} (h : IsNonBranching K p) : p.Nodup := h.2.2.1

theorem IsNonBranching.forced {p : List (List α)} (h : IsNonBranching K p) (i : ℕ)
    (hi : i + 1 < p.length) : Forced K p[i] p[i + 1] :=
  h.2.2.2.getElem i hi

-- Two non-branching paths that agree at one position agree from there on.
theorem IsNonBranching.getElem_add {p q : List (List α)} (hp : IsNonBranching K p)
    (hq : IsNonBranching K q) {i j : ℕ} (hi : i < p.length) (hj : j < q.length)
    (h : p[i] = q[j]) (t : ℕ) (hit : i + t < p.length) (hjt : j + t < q.length) :
    p[i + t] = q[j + t] := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := hp.forced (i + t) (by omega)
    have h2 := hq.forced (j + t) (by omega)
    have e := ih (by omega) (by omega)
    have h3 : deBruijnAdj K p[i + t] q[j + t + 1] := by
      rw [e]
      exact forced_adj h2
    exact (eq_of_forced_of_adj h1 h3).symm

-- Two non-branching paths that agree at one position agree up to there.
theorem IsNonBranching.getElem_sub {p q : List (List α)} (hp : IsNonBranching K p)
    (hq : IsNonBranching K q) {i j : ℕ} (hi : i < p.length) (hj : j < q.length)
    (h : p[i] = q[j]) (t : ℕ) (hit : t ≤ i) (hjt : t ≤ j) :
    p[i - t] = q[j - t] := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := hp.forced (i - (t + 1)) (by omega)
    have h2 := hq.forced (j - (t + 1)) (by omega)
    have e := ih (by omega) (by omega)
    have ei : i - (t + 1) + 1 = i - t := by omega
    have ej : j - (t + 1) + 1 = j - t := by omega
    simp only [ei, ej] at h1 h2
    have h3 : deBruijnAdj K q[j - (t + 1)] p[i - t] := by
      rw [e]
      exact forced_adj h2
    exact (eq_of_forced_of_adj' h1 h3).symm

theorem IsNonBranching.take {p : List (List α)} (hp : IsNonBranching K p) {n : ℕ} (hn : 0 < n) :
    IsNonBranching K (p.take n) := by
  refine ⟨?_, fun v hv => hp.mem (List.mem_of_mem_take hv),
    hp.nodup.sublist (List.take_sublist _ _), hp.2.2.2.take n⟩
  intro h
  rw [List.take_eq_nil_iff] at h
  rcases h with h | h
  · omega
  · exact hp.ne_nil h

theorem mem_forcedPaths {p : List (List α)} :
    ∀ n, p ∈ forcedPaths K n ↔ IsNonBranching K p ∧ p.length ≤ n + 1
  | 0 => by
    simp only [forcedPaths, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨List.cons_ne_nil _ _, by simpa using hv, List.nodup_singleton v,
        List.isChain_singleton v⟩, by simp⟩
    · rintro ⟨hp, hl⟩
      obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hp.1
      have hvs : vs = [] := by
        simp only [List.length_cons] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hvs
      exact ⟨v, hp.2.1 v (List.mem_singleton_self v), rfl⟩
  | n + 1 => by
    simp only [forcedPaths, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, mem_forcedPaths n]
    constructor
    · rintro (⟨hp, hl⟩ | ⟨x, ⟨⟨⟨-, hl⟩, -⟩, hx⟩, rfl⟩)
      · exact ⟨hp, by omega⟩
      · exact ⟨hx, by simp only [List.length_append, List.length_singleton]; omega⟩
    · rintro ⟨hp, hl⟩
      rcases Nat.lt_or_ge p.length (n + 2) with h | h
      · exact Or.inl ⟨hp, by omega⟩
      · right
        have hne := hp.1
        refine ⟨(p.dropLast, p.getLast hne), ⟨⟨⟨?_, ?_⟩, hp.2.1 _ (List.getLast_mem hne)⟩, ?_⟩, ?_⟩
        · rw [List.dropLast_eq_take]
          exact IsNonBranching.take hp (by omega)
        · simp only [List.length_dropLast]
          omega
        · simpa only [List.dropLast_concat_getLast hne] using hp
        · exact List.dropLast_concat_getLast hne

theorem mem_unitigs {p : List (List α)} : p ∈ unitigs K ↔ IsUnitig K p := by
  simp only [unitigs, Finset.mem_filter, mem_forcedPaths, and_iff_right_iff_imp]
  intro h
  refine ⟨h.1, ?_⟩
  have := Finset.card_le_card (fun v hv => h.1.2.1 v (List.mem_toFinset.1 hv) : p.toFinset ⊆ K)
  rw [List.toFinset_card_of_nodup h.1.2.2.1] at this
  omega

theorem IsUnitig.nonBranching {p : List (List α)} (h : IsUnitig K p) : IsNonBranching K p := h.1

theorem IsNonBranching.infix {p q : List (List α)} (hq : IsNonBranching K q) (h : p <:+: q)
    (hp : p ≠ []) : IsNonBranching K p :=
  ⟨hp, fun _ hv => hq.mem (h.subset hv), hq.nodup.sublist h.sublist, hq.2.2.2.infix h⟩

-- The unitigs are the maximal non-branching paths for the infix order.
theorem isUnitig_iff_maximal {p : List (List α)} :
    IsUnitig K p ↔ IsNonBranching K p ∧ ∀ q, IsNonBranching K q → p <:+: q → q = p := by
  constructor
  · intro hp
    refine ⟨hp.1, fun q hq hpq => ?_⟩
    obtain ⟨s, t, rfl⟩ := hpq
    have hs : s = [] := by
      by_contra hs
      obtain ⟨s', u, rfl⟩ := (List.eq_nil_or_concat s).resolve_left hs
      apply (hp.2 u (hq.mem (by simp))).1
      exact hq.infix ⟨s', t, by simp⟩ (List.cons_ne_nil _ _)
    have ht : t = [] := by
      by_contra ht
      obtain ⟨u, t', rfl⟩ := List.exists_cons_of_ne_nil ht
      apply (hp.2 u (hq.mem (by simp))).2
      exact hq.infix ⟨s, t', by simp⟩ (by simp)
    simp [hs, ht]
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := congrArg List.length (hmax _ h (List.suffix_cons u p).isInfix)
      simp at this
    · have := congrArg List.length (hmax _ h (List.prefix_append p [u]).isInfix)
      simp at this

-- Two unitigs with the same first element are equal.
theorem IsUnitig.eq_of_head {p q : List (List α)} (hp : IsUnitig K p) (hq : IsUnitig K q)
    (hp0 : 0 < p.length) (hq0 : 0 < q.length) (h : p[0] = q[0]) : p = q := by
  have key : ∀ {p q : List (List α)}, IsUnitig K p → IsUnitig K q → ∀ (hp0 : 0 < p.length)
      (hq0 : 0 < q.length), p[0] = q[0] → p.length ≤ q.length → p = q := by
    intro p q hp hq hp0 hq0 h hle
    have agree : ∀ t (ht : t < p.length), p[t] = q[t] := fun t ht => by
      simpa using hp.1.getElem_add hq.1 hp0 hq0 h t (by omega) (by omega)
    have hpq : p = q.take p.length := by
      apply List.ext_getElem
      · simp only [List.length_take]; omega
      · intro t h1 h2
        rw [List.getElem_take]
        exact agree t h1
    rcases Nat.lt_or_ge p.length q.length with hlt | hge
    · exfalso
      have hext : p ++ [q[p.length]] = q.take (p.length + 1) := by
        rw [← List.take_concat_get' q p.length hlt, ← hpq]
      refine (hp.2 q[p.length] (hq.1.mem (List.getElem_mem _))).2 ?_
      rw [hext]
      exact hq.1.take (by omega)
    · apply List.ext_getElem (by omega)
      intro t h1 h2
      exact agree t h1
  rcases le_total p.length q.length with hle | hle
  · exact key hp hq hp0 hq0 h hle
  · exact (key hq hp hq0 hp0 h.symm hle).symm

-- If a unitig `p` meets a unitig `q` at an earlier position of `p` than of `q`, then `p` is
-- circular.
theorem IsUnitig.isCircular_of_lt {p q : List (List α)} (hp : IsUnitig K p) (hq : IsUnitig K q)
    {i j : ℕ} (hi : i < p.length) (hj : j < q.length) (h : p[i] = q[j]) (hij : i < j) :
    IsCircular K p := by
  have hp0 : 0 < p.length := by omega
  have e0 : p[0] = q[j - i] := by
    simpa using hp.1.getElem_sub hq.1 hi hj h i le_rfl hij.le
  set d := q[j - i - 1] with hd
  have hfd : Forced K d p[0] := by
    have := hq.1.forced (j - i - 1) (by omega)
    have e : j - i - 1 + 1 = j - i := by omega
    simp only [e] at this
    rw [e0]
    exact this
  have hdK : d ∈ K := hfd.1.1
  by_cases hdp : d ∈ p
  · obtain ⟨r, hr, hrd⟩ := List.getElem_of_mem hdp
    rcases Nat.lt_or_ge (r + 1) p.length with hlt | hge
    · exfalso
      have h1 := hp.1.forced r hlt
      have h3 : deBruijnAdj K p[r] p[0] := by rw [hrd]; exact hfd.1
      have h4 := eq_of_forced_of_adj h1 h3
      have := (List.Nodup.getElem_inj_iff hp.1.nodup).1 h4
      omega
    · have hr' : r = p.length - 1 := by omega
      refine ⟨p[0], ?_, d, ?_, hfd⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp0]; rfl
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← hrd]
        simp only [hr']
        exact rfl
  · exfalso
    refine (hp.2 d hdK).1 ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hdK
      · exact hp.1.mem hv
    · exact List.nodup_cons.2 ⟨hdp, hp.1.nodup⟩
    · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hp.1.ne_nil
      have hx0 : p[0] = x := by simp [hx]
      rw [hx, List.isChain_cons_cons]
      refine ⟨hx0 ▸ hfd, ?_⟩
      have := hp.1.2.2.2
      rwa [hx] at this

theorem isCircular_iff {p : List (List α)} (hp : 0 < p.length) :
    IsCircular K p ↔ Forced K p[p.length - 1] p[0] := by
  have h1 : p.head? = some p[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
  have h2 : p.getLast? = some p[p.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [IsCircular, h1, h2, Option.mem_def, Option.some.injEq, exists_eq_left']

-- Along a circular non-branching path every step is forced, the last one included.
theorem IsNonBranching.forced_mod {p : List (List α)} (hp : IsNonBranching K p)
    (hc : IsCircular K p) (i : ℕ) (hi : i < p.length) :
    Forced K p[i] (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := by
  rcases Nat.lt_or_ge (i + 1) p.length with h | h
  · have e : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt h
    simp only [e]
    exact hp.forced i h
  · obtain rfl : i = p.length - 1 := by omega
    have e : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    simp only [e]
    exact (isCircular_iff (by omega)).1 hc

-- The forced step into position `i` of a circular non-branching path.
theorem IsNonBranching.forced_pred {p : List (List α)} (hp : IsNonBranching K p)
    (hc : IsCircular K p) (i : ℕ) (hi : i < p.length) :
    Forced K (p[(i + p.length - 1) % p.length]'(Nat.mod_lt _ (by omega))) p[i] := by
  have h := hp.forced_mod hc ((i + p.length - 1) % p.length) (Nat.mod_lt _ (by omega))
  have e : ((i + p.length - 1) % p.length + 1) % p.length = i := by
    rw [Nat.mod_add_mod, show i + p.length - 1 + 1 = i + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  simp only [e] at h
  exact h

-- Every rotation of a circular non-branching path is a circular non-branching path.
theorem IsNonBranching.rotate {p : List (List α)} (hp : IsNonBranching K p) (hc : IsCircular K p)
    (n : ℕ) : IsNonBranching K (p.rotate n) ∧ IsCircular K (p.rotate n) := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.ne_nil
  have step : ∀ t (ht : t + 1 < p.length + 1), t < p.length →
      Forced K ((p.rotate n)[t]'(by rw [List.length_rotate]; omega))
        ((p.rotate n)[(t + 1) % p.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hL)) := by
    intro t _ htl
    rw [List.getElem_rotate, List.getElem_rotate]
    have h := hp.forced_mod hc ((t + n) % p.length) (Nat.mod_lt _ hL)
    have e : ((t + n) % p.length + 1) % p.length = ((t + 1) % p.length + n) % p.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show t + n + 1 = t + 1 + n by omega]
    simp only [e] at h
    exact h
  refine ⟨⟨?_, fun v hv => hp.mem (List.mem_rotate.1 hv), List.nodup_rotate.2 hp.nodup, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [List.length_rotate, List.length_nil] at this
    omega
  · rw [List.isChain_iff_getElem]
    intro t ht
    rw [List.length_rotate] at ht
    have h := step t (by omega) (by omega)
    have e : (t + 1) % p.length = t + 1 := Nat.mod_eq_of_lt ht
    simp only [e] at h
    exact h
  · rw [isCircular_iff (by rw [List.length_rotate]; exact hL)]
    have h := step (p.length - 1) (by omega) (by omega)
    have e : (p.length - 1 + 1) % p.length = 0 := by
      rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    simp only [e] at h
    simpa only [List.length_rotate] using h

private theorem forced_of_cons {u : List α} {p : List (List α)} (h : IsNonBranching K (u :: p))
    (hp : 0 < p.length) : Forced K u p[0] ∧ u ∉ p := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 hp)
  have hc := h.2.2.2
  subst hx
  rw [List.isChain_cons_cons] at hc
  exact ⟨hc.1, (List.nodup_cons.1 h.nodup).1⟩

private theorem forced_of_append {u : List α} {p : List (List α)}
    (h : IsNonBranching K (p ++ [u])) (hp : 0 < p.length) :
    Forced K p[p.length - 1] u ∧ u ∉ p := by
  have hf := h.forced (p.length - 1) (by simp; omega)
  rw [List.getElem_append_left (by omega)] at hf
  simp only [show p.length - 1 + 1 = p.length by omega, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_singleton] at hf
  refine ⟨hf, fun hu => ?_⟩
  have := h.nodup
  rw [List.nodup_append] at this
  exact this.2.2 u hu u (List.mem_singleton_self u) rfl

-- Every rotation of a circular unitig is a unitig.
theorem IsUnitig.rotate {p : List (List α)} (hp : IsUnitig K p) (hc : IsCircular K p) (n : ℕ) :
    IsUnitig K (p.rotate n) := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.1.ne_nil
  obtain ⟨hr, -⟩ := hp.1.rotate hc n
  have hrL : 0 < (p.rotate n).length := by rw [List.length_rotate]; exact hL
  refine ⟨hr, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨hf, hu⟩ := forced_of_cons h hrL
    rw [List.getElem_rotate] at hf
    have hpred := hp.1.forced_pred hc ((0 + n) % p.length) (Nat.mod_lt _ hL)
    have := eq_of_forced_of_adj' hpred hf.1
    exact hu (List.mem_rotate.2 (this ▸ List.getElem_mem _))
  · obtain ⟨hf, hu⟩ := forced_of_append h hrL
    rw [List.getElem_rotate] at hf
    have hsucc := hp.1.forced_mod hc ((((p.rotate n).length - 1) + n) % p.length)
      (Nat.mod_lt _ hL)
    have := eq_of_forced_of_adj hsucc hf.1
    exact hu (List.mem_rotate.2 (this ▸ List.getElem_mem _))

-- A unitig that meets a circular unitig `p` is a rotation of `p`.
theorem IsUnitig.eq_rotate {p q : List (List α)} (hp : IsUnitig K p) (hc : IsCircular K p)
    (hq : IsUnitig K q) {v : List α} (hvp : v ∈ p) (hvq : v ∈ q) : ∃ n, q = p.rotate n := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.1.ne_nil
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hvp
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvq
  have fwd : ∀ t (ht : j + t < q.length), q[j + t] ∈ p := by
    intro t
    induction t with
    | zero => intro _; simpa [hjv] using hvp
    | succ t ih =>
      intro ht
      obtain ⟨r, hr, hrq⟩ := List.getElem_of_mem (ih (by omega))
      have h1 := hp.1.forced_mod hc r hr
      have h2 := hq.1.forced (j + t) (by omega)
      have h3 : deBruijnAdj K p[r] q[j + t + 1] := by rw [hrq]; exact h2.1
      simp only [← Nat.add_assoc]
      rw [eq_of_forced_of_adj h1 h3]
      exact List.getElem_mem _
  have bwd : ∀ t (ht : t ≤ j), q[j - t] ∈ p := by
    intro t
    induction t with
    | zero => intro _; simpa [hjv] using hvp
    | succ t ih =>
      intro ht
      obtain ⟨r, hr, hrq⟩ := List.getElem_of_mem (ih (by omega))
      have h1 := hp.1.forced_pred hc r hr
      have h2 := hq.1.forced (j - (t + 1)) (by omega)
      simp only [show j - (t + 1) + 1 = j - t by omega] at h2
      have h3 : deBruijnAdj K q[j - (t + 1)] p[r] := by rw [hrq]; exact h2.1
      rw [eq_of_forced_of_adj' h1 h3]
      exact List.getElem_mem _
  have hsub : q ⊆ p := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
    rcases le_total j s with h | h
    · simpa [show j + (s - j) = s by omega] using fwd (s - j) (by omega)
    · simpa [show j - (j - s) = s by omega] using bwd (j - s) (by omega)
  have hlen : q.length ≤ p.length := List.Nodup.length_le_of_subset hq.1.nodup hsub
  refine ⟨i + p.length - j, ?_⟩
  have hr := hp.rotate hc (i + p.length - j)
  have hrj : j < (p.rotate (i + p.length - j)).length := by rw [List.length_rotate]; omega
  have e : (p.rotate (i + p.length - j))[j] = q[j] := by
    rw [List.getElem_rotate, hjv, ← hiv]
    congr 1
    rw [show j + (i + p.length - j) = i + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  have e0 := hr.1.getElem_sub hq.1 hrj hj e j le_rfl le_rfl
  simp only [Nat.sub_self] at e0
  exact (hr.eq_of_head hq (by omega) (by omega) e0).symm

-- Every element of `K` lies on a unitig.
theorem exists_unitig_mem {v : List α} (hv : v ∈ K) : ∃ p, IsUnitig K p ∧ v ∈ p := by
  have hlen : ∀ q, IsNonBranching K q → q.length ≤ K.card + 1 := by
    intro q hq
    have := Finset.card_le_card (fun w hw => hq.mem (List.mem_toFinset.1 hw) : q.toFinset ⊆ K)
    rw [List.toFinset_card_of_nodup hq.nodup] at this
    omega
  set S := (forcedPaths K K.card).filter fun p => v ∈ p
  have hvS : [v] ∈ S := by
    refine Finset.mem_filter.2 ⟨(mem_forcedPaths _).2 ⟨⟨List.cons_ne_nil _ _, by simpa using hv,
      List.nodup_singleton v, List.isChain_singleton v⟩, by simp⟩, List.mem_singleton_self v⟩
  obtain ⟨p, hpS, hmax⟩ := Finset.exists_max_image S List.length ⟨_, hvS⟩
  obtain ⟨hpF, hvp⟩ := Finset.mem_filter.1 hpS
  have hpnb := ((mem_forcedPaths _).1 hpF).1
  have inS : ∀ q, IsNonBranching K q → v ∈ q → q ∈ S := fun q hq hvq =>
    Finset.mem_filter.2 ⟨(mem_forcedPaths _).2 ⟨hq, hlen q hq⟩, hvq⟩
  refine ⟨p, ⟨hpnb, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩, hvp⟩
  · have := hmax _ (inS _ h (List.mem_cons_of_mem u hvp))
    simp only [List.length_cons] at this
    omega
  · have := hmax _ (inS _ h (List.mem_append_left _ hvp))
    simp only [List.length_append, List.length_singleton] at this
    omega

theorem IsUnitig.degrees_of_isCircular {p : List (List α)} (hp : IsUnitig K p)
    (hc : IsCircular K p) {v : List α} (hv : v ∈ p) : outDeg K v = 1 ∧ inDeg K v = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨(hp.1.forced_mod hc i hi).2.1, (hp.1.forced_pred hc i hi).2.2⟩

-- A cycle of elements of `K` of in- and out-degree `1` is a circular unitig.
theorem isUnitig_of_cycle {c : List (List α)} (hne : c ≠ []) (hnd : c.Nodup)
    (hdeg : ∀ v ∈ c, v ∈ K ∧ outDeg K v = 1 ∧ inDeg K v = 1)
    (hch : (c ++ c.take 1).IsChain (deBruijnAdj K)) : IsUnitig K c ∧ IsCircular K c := by
  have hL : 0 < c.length := List.length_pos_iff.2 hne
  have hstep : ∀ i (hi : i + 1 < c.length), Forced K c[i] c[i + 1] := by
    intro i hi
    have h := hch.getElem i (by simp; omega)
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h
    exact ⟨h, (hdeg _ (List.getElem_mem _)).2.1, (hdeg _ (List.getElem_mem _)).2.2⟩
  have hclose : Forced K c[c.length - 1] c[0] := by
    have h := hch.getElem (c.length - 1) (by simp; omega)
    rw [List.getElem_append_left (by omega)] at h
    simp only [show c.length - 1 + 1 = c.length by omega, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_take] at h
    exact ⟨h, (hdeg _ (List.getElem_mem _)).2.1, (hdeg _ (List.getElem_mem _)).2.2⟩
  have hnb : IsNonBranching K c :=
    ⟨hne, fun v hv => (hdeg v hv).1, hnd, List.isChain_iff_getElem.2 hstep⟩
  refine ⟨⟨hnb, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩, (isCircular_iff hL).2 hclose⟩
  · obtain ⟨hf, hu⟩ := forced_of_cons h hL
    exact hu (eq_of_forced_of_adj' hclose hf.1 ▸ List.getElem_mem _)
  · obtain ⟨hf, hu⟩ := forced_of_append h hL
    exact hu (eq_of_forced_of_adj hclose hf.1 ▸ List.getElem_mem _)

end Graph

section Compacted

variable [LinearOrder α] {K : Finset (List α)}

omit [DecidableEq α] [LinearOrder α] in
private theorem head?_eq_getElem {P : List (List α)} (h : 0 < P.length) : P.head? = some P[0] := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]

theorem mem_compactedVertices {P : List (List α)} :
    P ∈ compactedVertices K ↔ IsUnitig K P ∧ (IsCircular K P → ∀ u ∈ P.head?, ∀ v ∈ P, u ≤ v) := by
  simp only [compactedVertices, Finset.mem_filter, mem_unitigs]

theorem IsUnitig.mem_compactedVertices {P : List (List α)} (hP : IsUnitig K P)
    (hc : ¬IsCircular K P) : P ∈ compactedVertices K :=
  CompactedDeBruijn.mem_compactedVertices.2 ⟨hP, fun h => absurd h hc⟩

private theorem isUnitig_of_mem {P : List (List α)} (hP : P ∈ compactedVertices K) :
    IsUnitig K P :=
  (mem_compactedVertices.1 hP).1

-- Every element of `K` lies on a vertex of the compacted graph.
theorem exists_compactedVertex {v : List α} (hv : v ∈ K) : ∃ P ∈ compactedVertices K, v ∈ P := by
  obtain ⟨p, hp, hvp⟩ := exists_unitig_mem hv
  by_cases hc : IsCircular K p
  · have hne : p.toFinset.Nonempty := ⟨v, List.mem_toFinset.2 hvp⟩
    have hm : p.toFinset.min' hne ∈ p := List.mem_toFinset.1 (Finset.min'_mem _ _)
    obtain ⟨i, hi, him⟩ := List.getElem_of_mem hm
    have hL : 0 < p.length := by omega
    refine ⟨p.rotate i, mem_compactedVertices.2 ⟨hp.rotate hc i, fun _ u hu w hw => ?_⟩,
      List.mem_rotate.2 hvp⟩
    have h0 : (p.rotate i).head? = some (p.toFinset.min' hne) := by
      rw [head?_eq_getElem (by rw [List.length_rotate]; exact hL), List.getElem_rotate]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hi, him]
    rw [h0, Option.mem_def, Option.some.injEq] at hu
    rw [← hu]
    exact Finset.min'_le _ _ (List.mem_toFinset.2 (List.mem_rotate.1 hw))
  · exact ⟨p, hp.mem_compactedVertices hc, hvp⟩

private theorem eq_of_isCircular {P Q : List (List α)} (hP : P ∈ compactedVertices K)
    (hQ : Q ∈ compactedVertices K) (hc : IsCircular K P) {v : List α} (hvP : v ∈ P)
    (hvQ : v ∈ Q) : P = Q := by
  obtain ⟨hPu, hPm⟩ := mem_compactedVertices.1 hP
  obtain ⟨hQu, hQm⟩ := mem_compactedVertices.1 hQ
  obtain ⟨n, rfl⟩ := hPu.eq_rotate hc hQu hvP hvQ
  have hL : 0 < P.length := List.length_pos_iff.2 hPu.1.ne_nil
  have hRL : 0 < (P.rotate n).length := by rw [List.length_rotate]; exact hL
  have hcQ := (hPu.1.rotate hc n).2
  have h1 : P[0] ≤ (P.rotate n)[0] :=
    hPm hc P[0] (head?_eq_getElem hL) _ (List.mem_rotate.1 (List.getElem_mem _))
  have h2 : (P.rotate n)[0] ≤ P[0] :=
    hQm hcQ _ (head?_eq_getElem hRL) _ (List.mem_rotate.2 (List.getElem_mem _))
  exact hPu.eq_of_head hQu hL hRL (le_antisymm h1 h2)

-- Each element of `K` lies on exactly one vertex of the compacted graph.
theorem compactedVertex_unique {P Q : List (List α)} (hP : P ∈ compactedVertices K)
    (hQ : Q ∈ compactedVertices K) {v : List α} (hvP : v ∈ P) (hvQ : v ∈ Q) : P = Q := by
  by_cases hcP : IsCircular K P
  · exact eq_of_isCircular hP hQ hcP hvP hvQ
  by_cases hcQ : IsCircular K Q
  · exact (eq_of_isCircular hQ hP hcQ hvQ hvP).symm
  have hPu := isUnitig_of_mem hP
  have hQu := isUnitig_of_mem hQ
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hvP
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvQ
  have e : P[i] = Q[j] := hiv.trans hjv.symm
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd (hPu.isCircular_of_lt hQu hi hj e h) hcP
  · have e0 := hPu.1.getElem_sub hQu.1 hi hj e i le_rfl le_rfl
    simp only [Nat.sub_self] at e0
    exact hPu.eq_of_head hQu (by omega) (by omega) e0
  · exact absurd (hQu.isCircular_of_lt hPu hj hi e.symm h) hcQ

-- Every unitig is a rotation of a vertex of the compacted graph, and differs from it only if it
-- is circular.
theorem exists_compactedVertex_isRotated {p : List (List α)} (hp : IsUnitig K p) :
    ∃ P ∈ compactedVertices K, p ~r P ∧ (p ≠ P → IsCircular K p) := by
  have hL : 0 < p.length := List.length_pos_iff.2 hp.1.ne_nil
  obtain ⟨P, hP, hvP⟩ := exists_compactedVertex (hp.1.mem (List.getElem_mem hL))
  have hPu := isUnitig_of_mem hP
  by_cases hc : IsCircular K p
  · obtain ⟨n, hn⟩ := hp.eq_rotate hc hPu (List.getElem_mem hL) hvP
    exact ⟨P, hP, ⟨n, hn.symm⟩, fun _ => hc⟩
  · have hcP : ¬IsCircular K P := by
      intro hcP
      obtain ⟨n, rfl⟩ := hPu.eq_rotate hcP hp hvP (List.getElem_mem hL)
      exact hc (hPu.1.rotate hcP n).2
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvP
    have hj0 : j = 0 := by
      by_contra hne
      exact hc (hp.isCircular_of_lt hPu hL hj hjv.symm (by omega))
    subst hj0
    have e := hp.eq_of_head hPu hL hj hjv.symm
    exact ⟨P, hP, e ▸ List.IsRotated.refl p, fun h => absurd e h⟩

-- The compacted graph has at most as many vertices as the de Bruijn graph.
theorem card_compactedVertices_le : (compactedVertices K).card ≤ K.card := by
  refine Finset.card_le_card_of_injOn (fun P => P.headD []) ?_ ?_
  · intro P hP
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (isUnitig_of_mem hP).1.ne_nil
    exact (isUnitig_of_mem hP).1.mem (List.mem_cons_self ..)
  · intro P hP Q hQ h
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (isUnitig_of_mem hP).1.ne_nil
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (isUnitig_of_mem hQ).1.ne_nil
    simp only [List.headD_cons] at h
    subst h
    exact compactedVertex_unique hP hQ (List.mem_cons_self ..) (List.mem_cons_self ..)

end Compacted

section Walks

variable [LinearOrder α] {K : Finset (List α)}

private theorem length_le_length_flatten {β : Type*} :
    ∀ (L : List (List β)), ∀ l ∈ L, l.length ≤ L.flatten.length
  | [], l, hl => absurd hl List.not_mem_nil
  | m :: L, l, hl => by
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.1 hl with rfl | hl
    · omega
    · have := length_le_length_flatten L l hl
      omega

omit [DecidableEq α] [LinearOrder α] in
private theorem length_reading (Ps : List (List (List α))) (a b : ℕ) :
    (reading Ps a b).length = Ps.flatten.length - a - b := by
  simp only [reading, List.length_take, List.length_drop]
  omega

omit [DecidableEq α] [LinearOrder α] in
private theorem reading_eq_cons {Ps : List (List (List α))} {a b : ℕ}
    (h : a + b < Ps.flatten.length) :
    reading Ps a b = Ps.flatten[a] :: reading Ps (a + 1) b := by
  unfold reading
  rw [List.drop_eq_getElem_cons (by omega),
    show Ps.flatten.length - a - b = Ps.flatten.length - (a + 1) - b + 1 by omega,
    List.take_succ_cons]

omit [DecidableEq α] [LinearOrder α] in
private theorem reading_cons_length (P : List (List α)) (Ps : List (List (List α))) (b : ℕ) :
    reading (P :: Ps) P.length b = reading Ps 0 b := by
  unfold reading
  rw [List.flatten_cons, List.drop_left, List.drop_zero, List.length_append]
  congr 1
  omega

omit [DecidableEq α] [LinearOrder α] in
private theorem flatten_getElem_of_lt {P : List (List α)} {Ps : List (List (List α))} {a : ℕ}
    (h : a < P.length) :
    (P :: Ps).flatten[a]'(by rw [List.flatten_cons, List.length_append]; omega) = P[a] := by
  simp only [List.flatten_cons]
  rw [List.getElem_append_left h]

private theorem IsOffsetWalk.lt_length {Ps : List (List (List α))} {a b : ℕ}
    (h : IsOffsetWalk K Ps a b) : a + b < Ps.flatten.length := by
  obtain ⟨hne, -, -, ha, hb, h1⟩ := h
  obtain ⟨P, Ps', rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha' := ha P rfl
  by_cases hPs' : Ps' = []
  · subst hPs'
    have := h1 rfl P rfl
    simpa using this
  · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hPs'
    have hl := hb ((y :: ys).getLast (List.cons_ne_nil _ _)) (by
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
      exact rfl)
    have h2 := length_le_length_flatten (y :: ys) _ (List.getLast_mem (List.cons_ne_nil y ys))
    rw [List.flatten_cons, List.length_append]
    omega

private theorem flatten_isChain {Ps : List (List (List α))}
    (hPs : ∀ P ∈ Ps, P ∈ compactedVertices K) (hch : Ps.IsChain (compactedAdj K)) :
    Ps.flatten.IsChain (deBruijnAdj K) := by
  rw [List.isChain_flatten (fun h => (isUnitig_of_mem (hPs [] h)).1.ne_nil rfl)]
  refine ⟨fun P hP => (isUnitig_of_mem (hPs P hP)).1.2.2.2.imp fun _ _ h => h.1, ?_⟩
  refine hch.imp fun P Q h => ?_
  obtain ⟨-, -, u, hu, v, hv, huv⟩ := h
  intro x hx y hy
  rw [Option.mem_def] at hu hv hx hy
  have hxu : x = u := Option.some.inj (hx.symm.trans hu)
  have hyv : y = v := Option.some.inj (hy.symm.trans hv)
  rw [hxu, hyv]
  exact huv

-- A walk of the compacted graph read at `k`-mer resolution is a walk of the de Bruijn graph.
theorem IsOffsetWalk.isWalk {Ps : List (List (List α))} {a b : ℕ} (h : IsOffsetWalk K Ps a b) :
    IsWalk K (reading Ps a b) := by
  refine ⟨?_, fun w hw => ?_, ?_⟩
  · intro h0
    have := congrArg List.length h0
    rw [length_reading, List.length_nil] at this
    have := h.lt_length
    omega
  · have hw' : w ∈ Ps.flatten := List.mem_of_mem_drop (List.mem_of_mem_take hw)
    obtain ⟨P, hP, hwP⟩ := List.mem_flatten.1 hw'
    exact (isUnitig_of_mem (h.2.1 P hP)).1.mem hwP
  · exact ((flatten_isChain h.2.1 h.2.2.1).drop a).take _

-- Every walk of the de Bruijn graph is a walk of the compacted graph read at `k`-mer resolution.
theorem exists_offsetWalk : ∀ (W : List (List α)), IsWalk K W →
    ∃ Ps a b, IsOffsetWalk K Ps a b ∧ reading Ps a b = W
  | [], hW => absurd rfl hW.1
  | [w], hW => by
    obtain ⟨P, hP, hwP⟩ := exists_compactedVertex (hW.2.1 w (List.mem_singleton_self w))
    obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwP
    refine ⟨[P], i, P.length - 1 - i, ⟨List.cons_ne_nil _ _, by simpa using hP,
      List.isChain_singleton _, fun Q hQ => ?_, fun Q hQ => ?_, fun _ Q hQ => ?_⟩, ?_⟩
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hQ
      subst hQ
      exact hi
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hQ
      subst hQ
      omega
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hQ
      subst hQ
      omega
    · have hF : [P].flatten.length = P.length := by simp
      rw [reading_eq_cons (by omega)]
      have hnil : reading [P] (i + 1) (P.length - 1 - i) = [] := by
        rw [← List.length_eq_zero_iff, length_reading]
        omega
      rw [hnil, flatten_getElem_of_lt hi, hiw]
  | w :: t :: T, hW => by
    have hT : IsWalk K (t :: T) :=
      ⟨List.cons_ne_nil _ _, fun x hx => hW.2.1 x (List.mem_cons_of_mem w hx),
        List.isChain_of_isChain_cons hW.2.2⟩
    have hwt : deBruijnAdj K w t := (List.isChain_cons_cons.1 hW.2.2).1
    obtain ⟨Ps, a, b, hX, hread⟩ := exists_offsetWalk (t :: T) hT
    have hlt := hX.lt_length
    obtain ⟨P, Ps', rfl⟩ := List.exists_cons_of_ne_nil hX.1
    have hPv : P ∈ compactedVertices K := hX.2.1 P (List.mem_cons_self ..)
    have ha : a < P.length := hX.2.2.2.1 P rfl
    have ht : t = P[a] := by
      rw [reading_eq_cons hlt, flatten_getElem_of_lt ha] at hread
      exact (List.cons.inj hread).1.symm
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · -- `w` ends the vertex before `P`
      subst ha0
      obtain ⟨Q, hQ, hwQ⟩ := exists_compactedVertex (hW.2.1 w (List.mem_cons_self ..))
      obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwQ
      have hiL : i = Q.length - 1 := by
        by_contra hne
        have hf := (isUnitig_of_mem hQ).1.forced i (by omega)
        have h1 : deBruijnAdj K Q[i] P[0] := by rw [hiw, ← ht]; exact hwt
        have e := eq_of_forced_of_adj hf h1
        have hPQ : P = Q := compactedVertex_unique hPv hQ (v := P[0]) (List.getElem_mem ha)
          (by rw [e]; exact List.getElem_mem _)
        subst hPQ
        have := (List.Nodup.getElem_inj_iff (isUnitig_of_mem hPv).1.nodup).1 e
        omega
      subst hiL
      have hQP : compactedAdj K Q P := by
        refine ⟨hQ, hPv, w, ?_, P[0], head?_eq_getElem ha, ht ▸ hwt⟩
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hiw]
        rfl
      refine ⟨Q :: P :: Ps', Q.length - 1, b, ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro R hR
        rcases List.mem_cons.1 hR with rfl | hR
        · exact hQ
        · exact hX.2.1 R hR
      · exact List.isChain_cons_cons.2 ⟨hQP, hX.2.2.1⟩
      · intro R hR
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
        subst hR
        omega
      · intro R hR
        rw [List.getLast?_cons_cons] at hR
        exact hX.2.2.2.2.1 R hR
      · intro h
        simp at h
      · have hlt' : Q.length - 1 + b < (Q :: P :: Ps').flatten.length := by
          rw [List.flatten_cons, List.length_append]
          omega
        rw [reading_eq_cons hlt', flatten_getElem_of_lt (by omega),
          show Q.length - 1 + 1 = Q.length by omega, reading_cons_length, hread, hiw]
    · -- `w` precedes `t` inside `P`
      have hf := (isUnitig_of_mem hPv).1.forced (a - 1) (by omega)
      simp only [show a - 1 + 1 = a by omega] at hf
      have e := eq_of_forced_of_adj' hf (ht ▸ hwt)
      refine ⟨P :: Ps', a - 1, b, ⟨hX.1, hX.2.1, hX.2.2.1, fun R hR => ?_, hX.2.2.2.2.1,
        fun h1 R hR => ?_⟩, ?_⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
        subst hR
        omega
      · have := hX.2.2.2.2.2 h1 R hR
        omega
      · rw [reading_eq_cons (by omega), show a - 1 + 1 = a by omega, hread,
          flatten_getElem_of_lt (by omega), e]

-- A walk of the de Bruijn graph is read from only one walk of the compacted graph with offsets.
theorem offsetWalk_unique : ∀ (W : List (List α)) (Ps Qs : List (List (List α))) (a b c d : ℕ),
    IsOffsetWalk K Ps a b → IsOffsetWalk K Qs c d → reading Ps a b = W → reading Qs c d = W →
    Ps = Qs ∧ a = c ∧ b = d
  | [], Ps, _, a, b, _, _, hX, _, h1, _ => by
    have := congrArg List.length h1
    rw [length_reading, List.length_nil] at this
    have := hX.lt_length
    omega
  | w :: T, Ps, Qs, a, b, c, d, hX, hY, h1, h2 => by
    have hltX := hX.lt_length
    have hltY := hY.lt_length
    obtain ⟨P, Ps', rfl⟩ := List.exists_cons_of_ne_nil hX.1
    obtain ⟨Q, Qs', rfl⟩ := List.exists_cons_of_ne_nil hY.1
    have hPv : P ∈ compactedVertices K := hX.2.1 P (List.mem_cons_self ..)
    have hQv : Q ∈ compactedVertices K := hY.2.1 Q (List.mem_cons_self ..)
    have ha : a < P.length := hX.2.2.2.1 P rfl
    have hc : c < Q.length := hY.2.2.2.1 Q rfl
    rw [reading_eq_cons hltX, flatten_getElem_of_lt ha] at h1
    rw [reading_eq_cons hltY, flatten_getElem_of_lt hc] at h2
    obtain ⟨hwa, hT1⟩ := List.cons.inj h1
    obtain ⟨hwc, hT2⟩ := List.cons.inj h2
    have hPQ : P = Q := compactedVertex_unique hPv hQv (hwa ▸ List.getElem_mem _)
      (hwc ▸ List.getElem_mem _)
    subst hPQ
    have hac : a = c :=
      (List.Nodup.getElem_inj_iff (isUnitig_of_mem hPv).1.nodup).1 (hwa.trans hwc.symm)
    subst hac
    -- the tail of a walk with valid offsets is again one, or empty
    have last_ge : ∀ (Rs : List (List (List α))) (e : ℕ), IsOffsetWalk K (P :: Rs) a e →
        Rs ≠ [] → P.length + e < (P :: Rs).flatten.length := by
      intro Rs e hR hne
      have hl := hR.2.2.2.2.1 (Rs.getLast hne) (by
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
        exact rfl)
      have h2 := length_le_length_flatten Rs _ (List.getLast_mem hne)
      rw [List.flatten_cons, List.length_append]
      omega
    by_cases hTne : T = []
    · subst hTne
      have l1 := congrArg List.length hT1
      have l2 := congrArg List.length hT2
      rw [length_reading, List.length_nil] at l1 l2
      have hPs' : Ps' = [] := by
        by_contra hne
        have := last_ge Ps' b hX hne
        omega
      have hQs' : Qs' = [] := by
        by_contra hne
        have := last_ge Qs' d hY hne
        omega
      subst hPs' hQs'
      exact ⟨rfl, rfl, by omega⟩
    · have hTlen : 0 < T.length := List.length_pos_iff.2 hTne
      have l1 := congrArg List.length hT1
      have l2 := congrArg List.length hT2
      rw [length_reading] at l1 l2
      rcases Nat.lt_or_ge (a + 1) P.length with hlt | hge
      · have hX' : IsOffsetWalk K (P :: Ps') (a + 1) b := by
          refine ⟨hX.1, hX.2.1, hX.2.2.1, fun R hR => ?_, hX.2.2.2.2.1, fun h1 R hR => ?_⟩
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
            subst hR
            exact hlt
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
            subst hR
            have : Ps' = [] := by simpa using h1
            subst this
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at l1
            omega
        have hY' : IsOffsetWalk K (P :: Qs') (a + 1) d := by
          refine ⟨hY.1, hY.2.1, hY.2.2.1, fun R hR => ?_, hY.2.2.2.2.1, fun h1 R hR => ?_⟩
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
            subst hR
            exact hlt
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR
            subst hR
            have : Qs' = [] := by simpa using h1
            subst this
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at l2
            omega
        obtain ⟨e1, -, e3⟩ := offsetWalk_unique T _ _ _ _ _ _ hX' hY' hT1 hT2
        exact ⟨e1, rfl, e3⟩
      · have haL : a + 1 = P.length := by omega
        have tail_valid : ∀ (Rs : List (List (List α))) (e : ℕ), IsOffsetWalk K (P :: Rs) a e →
            (reading (P :: Rs) (a + 1) e).length = T.length → IsOffsetWalk K Rs 0 e := by
          intro Rs e hR hlen
          have hne : Rs ≠ [] := by
            intro h0
            subst h0
            rw [length_reading] at hlen
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hlen
            omega
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
          have hyv : y ∈ compactedVertices K := hR.2.1 y (by simp)
          refine ⟨List.cons_ne_nil _ _, fun R hR' => hR.2.1 R (List.mem_cons_of_mem _ hR'),
            List.isChain_of_isChain_cons hR.2.2.1, fun R hR' => ?_, fun R hR' => ?_,
            fun h1 R hR' => ?_⟩
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR'
            subst hR'
            exact List.length_pos_iff.2 (isUnitig_of_mem hyv).1.ne_nil
          · exact hR.2.2.2.2.1 R (by rw [List.getLast?_cons_cons]; exact hR')
          · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hR'
            subst hR'
            have : ys = [] := by simpa using h1
            subst this
            simpa using hR.2.2.2.2.1 y (by simp)
        have hX' := tail_valid Ps' b hX (by rw [hT1])
        have hY' := tail_valid Qs' d hY (by rw [hT2])
        rw [haL, reading_cons_length] at hT1 hT2
        obtain ⟨e1, -, e3⟩ := offsetWalk_unique T _ _ _ _ _ _ hX' hY' hT1 hT2
        exact ⟨by rw [e1], rfl, e3⟩

end Walks

section Spelling

variable {K : Finset (List α)}

omit [DecidableEq α] in
private theorem kmers_cons_of_le (k : ℕ) (a : α) (s : List α) (hk : k ≤ s.length + 1) :
    kmers k (a :: s) = (a :: s).take k :: kmers k s := by
  apply List.ext_getElem
  · simp only [kmers, List.length_cons, List.length_map, List.length_range]
    omega
  · intro i h1 h2
    cases i with
    | zero => simp [kmers]
    | succ i => simp [kmers]

omit [DecidableEq α] in
private theorem kmers_of_length_eq (k : ℕ) (v : List α) (hv : v.length = k) : kmers k v = [v] := by
  simp [kmers, hv]

-- A nonempty list of `k`-mers (`1 ≤ k`) whose consecutive members overlap in `k - 1` letters is the
-- list of `k`-mers of the string it spells, and that string has `k + ℓ - 1` letters.
omit [DecidableEq α] in
theorem kmers_spell_of_isChain (k : ℕ) (hk : 1 ≤ k) : ∀ (W : List (List α)), W ≠ [] →
    (∀ w ∈ W, w.length = k) → W.IsChain (fun u v => (kmerEdge u).2 = (kmerEdge v).1) →
    kmers k (spell W) = W ∧ (spell W).length = k + W.length - 1
  | [], h, _, _ => absurd rfl h
  | [v], _, hl, _ => by
    have hv := hl v (List.mem_singleton_self v)
    simp only [spell, List.flatMap_nil, List.append_nil, List.length_singleton]
    exact ⟨kmers_of_length_eq k v hv, by omega⟩
  | v :: u :: T, _, hl, hch => by
    have hv := hl v (List.mem_cons_self ..)
    have hu := hl u (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨hvu, hch'⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨ih1, ih2⟩ := kmers_spell_of_isChain k hk (u :: T) (List.cons_ne_nil _ _)
      (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hch'
    simp only [kmerEdge] at hvu
    obtain ⟨x, v', rfl⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (show 0 < v.length by omega))
    simp only [List.tail_cons] at hvu
    have hune : u ≠ [] := List.ne_nil_of_length_pos (show 0 < u.length by omega)
    have hsp : spell ((x :: v') :: u :: T) = x :: spell (u :: T) := by
      simp only [spell, List.flatMap_cons, List.cons_append]
      rw [hvu, List.getLast?_eq_some_getLast hune, Option.toList_some, ← List.append_assoc,
        List.dropLast_concat_getLast hune]
    have htake : (spell (u :: T)).take (k - 1) = v' := by
      simp only [spell]
      rw [List.take_append, show k - 1 - u.length = 0 by omega, List.take_zero, List.append_nil,
        hvu, List.dropLast_eq_take, hu]
    rw [hsp]
    refine ⟨?_, ?_⟩
    · have hlen : k ≤ (spell (u :: T)).length + 1 := by
        rw [ih2, List.length_cons]
        omega
      rw [kmers_cons_of_le k x _ hlen, ih1]
      congr 1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.take_succ_cons, ← htake, Nat.add_sub_cancel]
    · simp only [List.length_cons] at ih2 ⊢
      omega

-- The `k`-mers of the string spelled by a walk of the de Bruijn graph of a set of `k`-mers are the
-- walk, and the string has `k + ℓ - 1` letters for a walk of `ℓ` `k`-mers.
omit [DecidableEq α] in
theorem IsWalk.kmers_spell {k : ℕ} (hk : 1 ≤ k) (hK : ∀ w ∈ K, w.length = k)
    {W : List (List α)} (hW : IsWalk K W) :
    kmers k (spell W) = W ∧ (spell W).length = k + W.length - 1 :=
  kmers_spell_of_isChain k hk W hW.1 (fun w hw => hK w (hW.2.1 w hw))
    (hW.2.2.imp fun _ _ h => h.2.2)

-- The steps of a walk of the de Bruijn graph of a set of `k`-mers are the de Bruijn edges of order
-- `k + 1` of the string it spells.
omit [DecidableEq α] in
theorem IsWalk.zip_tail_eq {k : ℕ} (hk : 1 ≤ k) (hK : ∀ w ∈ K, w.length = k)
    {W : List (List α)} (hW : IsWalk K W) :
    W.zip W.tail = deBruijnEdges (k + 1) (spell W) := by
  have h := zip_tail_kmers (k + 1) (by omega) (spell W)
  simp only [Nat.add_sub_cancel] at h
  rwa [(hW.kmers_spell hk hK).1] at h

-- The strings spelled by walks of the de Bruijn graph of a set `K` of `k`-mers are the strings with
-- at least `k` letters whose `k`-mers all lie in `K`.
omit [DecidableEq α] in
theorem setOf_spell_isWalk {k : ℕ} (hk : 1 ≤ k) (hK : ∀ w ∈ K, w.length = k) :
    {s | ∃ W, IsWalk K W ∧ spell W = s} = {s | k ≤ s.length ∧ ∀ w ∈ kmers k s, w ∈ K} := by
  ext s
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨h1, h2⟩ := hW.kmers_spell hk hK
    have := List.length_pos_iff.2 hW.1
    refine ⟨by omega, fun w hw => ?_⟩
    rw [h1] at hw
    exact hW.2.1 w hw
  · rintro ⟨hs, hsK⟩
    refine ⟨kmers k s, ⟨?_, hsK, ?_⟩, ?_⟩
    · intro h
      have := congrArg List.length h
      simp only [kmers, List.length_map, List.length_range, List.length_nil] at this
      omega
    · rw [List.isChain_iff_getElem]
      intro i hi
      refine ⟨hsK _ (List.getElem_mem _), hsK _ (List.getElem_mem _), ?_⟩
      have hz := zip_tail_kmers (k + 1) (by omega) s
      simp only [Nat.add_sub_cancel] at hz
      have hlen : i < ((kmers k s).zip (kmers k s).tail).length := by
        simp only [List.length_zip, List.length_tail]
        omega
      have e := List.getElem_of_eq hz hlen
      simp only [List.getElem_zip, List.getElem_tail, deBruijnEdges, List.getElem_map, kmerEdge,
        Prod.mk.injEq] at e
      simp only [kmerEdge]
      rw [e.1, e.2, List.tail_dropLast]
    · simpa using spell_kmers (k + 1) (by omega) s (by omega)

end Spelling

/-- **Compacted de Bruijn graph: unitigs partition the `k`-mers and compaction keeps walks.**
Let `K` be a finite set of words of length `k` (`1 ≤ k`) over a linearly ordered alphabet, with de
Bruijn graph `deBruijnAdj K`, unitigs `IsUnitig K` and compacted graph `compactedVertices K`,
`compactedAdj K`.

* The unitigs are the maximal non-branching paths: the non-branching paths that are an infix of no
  other non-branching path. A unitig `p` of `ℓ` `k`-mers spells a string `spell p` of `k + ℓ - 1`
  letters whose `k`-mers (`kmers k`) are `p`.
* The unitigs partition `K`: every element of `K` lies on exactly one vertex of the compacted
  graph; every unitig is a rotation of a vertex of the compacted graph, and differs from it only if
  it is circular (its last `k`-mer is joined to its first by an edge, with out-degree `1` and
  in-degree `1`); two unitigs that share a `k`-mer are rotations of one another; the `k`-mers of a
  circular unitig all have in- and out-degree `1`; and every cycle of pairwise distinct elements of
  `K` of in- and out-degree `1`, each joined by an edge to the next and the last to the first, is a
  circular unitig.
* Compaction keeps the walks: for a walk `Ps` of the compacted graph and offsets `a`, `b` (`a`
  less than the length of its first vertex, `b` less than that of its last, and `a + b` less than
  the length of the vertex when the walk has only one), the list of the `k`-mers of its vertices
  with `a` of them dropped at the front and `b` at the back (`reading Ps a b`) is a walk of the de
  Bruijn graph (a nonempty list of elements of `K`, each joined by an edge to the next), and every
  walk of the de Bruijn graph is obtained so from exactly one such walk with offsets. Hence the
  strings spelled by walks of the de Bruijn graph are those spelled by walks of the compacted graph
  read at `k`-mer resolution; they are the strings of at least `k` letters whose `k`-mers all lie
  in `K`; and a walk `W` of the de Bruijn graph is the list of `k`-mers of its string, and its steps
  are the de Bruijn edges of order `k + 1` of its string (`deBruijnEdges (k + 1) (spell W)`).
* The compacted graph has at most as many vertices as the de Bruijn graph.

Source: R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data
quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 3 (the de Bruijn graph
of a set of `k`-mers, unitigs and maximal unitigs) and Section 5, Lemma 2 (the maximal unitigs
partition `K`, there for inputs without circular unitigs). -/
theorem compactedDeBruijn_properties [LinearOrder α] (k : ℕ) (hk : 1 ≤ k) (K : Finset (List α))
    (hK : ∀ w ∈ K, w.length = k) :
    (∀ p, IsUnitig K p ↔ IsNonBranching K p ∧ ∀ q, IsNonBranching K q → p <:+: q → q = p) ∧
    (∀ p, IsUnitig K p → (spell p).length = k + p.length - 1 ∧ kmers k (spell p) = p) ∧
    (∀ v ∈ K, ∃! P, P ∈ compactedVertices K ∧ v ∈ P) ∧
    (∀ p, IsUnitig K p → ∃ P ∈ compactedVertices K, p ~r P ∧ (p ≠ P → IsCircular K p)) ∧
    (∀ p q, IsUnitig K p → IsUnitig K q → ∀ v ∈ p, v ∈ q → p ~r q) ∧
    (∀ p, IsUnitig K p → IsCircular K p → ∀ v ∈ p, outDeg K v = 1 ∧ inDeg K v = 1) ∧
    (∀ c : List (List α), c ≠ [] → c.Nodup → (∀ v ∈ c, v ∈ K ∧ outDeg K v = 1 ∧ inDeg K v = 1) →
      (c ++ c.take 1).IsChain (deBruijnAdj K) → IsUnitig K c ∧ IsCircular K c) ∧
    (∀ Ps a b, IsOffsetWalk K Ps a b → IsWalk K (reading Ps a b)) ∧
    (∀ W, IsWalk K W → ∃ Ps a b, IsOffsetWalk K Ps a b ∧ reading Ps a b = W) ∧
    (∀ Ps Qs a b c d, IsOffsetWalk K Ps a b → IsOffsetWalk K Qs c d →
      reading Ps a b = reading Qs c d → Ps = Qs ∧ a = c ∧ b = d) ∧
    {s | ∃ W, IsWalk K W ∧ spell W = s} =
      {s | ∃ Ps a b, IsOffsetWalk K Ps a b ∧ spell (reading Ps a b) = s} ∧
    {s | ∃ W, IsWalk K W ∧ spell W = s} = {s | k ≤ s.length ∧ ∀ w ∈ kmers k s, w ∈ K} ∧
    (∀ W, IsWalk K W → kmers k (spell W) = W ∧ W.zip W.tail = deBruijnEdges (k + 1) (spell W)) ∧
    (compactedVertices K).card ≤ K.card := by
  refine ⟨fun p => isUnitig_iff_maximal, fun p hp => ?_, fun v hv => ?_,
    fun p hp => exists_compactedVertex_isRotated hp,
    fun p q hp hq v hvp hvq => ?_, fun p hp hc v hv => hp.degrees_of_isCircular hc hv,
    fun c hne hnd hdeg hch => isUnitig_of_cycle hne hnd hdeg hch,
    fun Ps a b h => h.isWalk, exists_offsetWalk,
    fun Ps Qs a b c d hX hY h => offsetWalk_unique _ Ps Qs a b c d hX hY rfl h.symm,
    ?_, setOf_spell_isWalk hk hK,
    fun W hW => ⟨(hW.kmers_spell hk hK).1, hW.zip_tail_eq hk hK⟩, card_compactedVertices_le⟩
  · obtain ⟨h1, h2⟩ := kmers_spell_of_isChain k hk p hp.1.ne_nil
      (fun w hw => hK w (hp.1.mem hw)) (hp.1.2.2.2.imp fun _ _ h => h.1.2.2)
    exact ⟨h2, h1⟩
  · obtain ⟨P, hP, hvP⟩ := exists_compactedVertex hv
    exact ⟨P, ⟨hP, hvP⟩, fun Q hQ => compactedVertex_unique hQ.1 hP hQ.2 hvP⟩
  · obtain ⟨P, hP, hpP, -⟩ := exists_compactedVertex_isRotated hp
    obtain ⟨Q, hQ, hqQ, -⟩ := exists_compactedVertex_isRotated hq
    have e := compactedVertex_unique hP hQ (hpP.mem_iff.1 hvp) (hqQ.mem_iff.1 hvq)
    subst e
    exact hpP.trans hqQ.symm
  · ext s
    constructor
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨Ps, a, b, hX, rfl⟩ := exists_offsetWalk W hW
      exact ⟨Ps, a, b, hX, rfl⟩
    · rintro ⟨Ps, a, b, hX, rfl⟩
      exact ⟨_, hX.isWalk, rfl⟩

end Cslib.Bioinformatics.Assembly.CompactedDeBruijn
