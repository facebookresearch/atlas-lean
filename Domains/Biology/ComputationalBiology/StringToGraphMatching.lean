/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.List.Nodup
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Complexity of string-to-graph substitution matching

A labeled graph is a digraph `G` on a vertex type `V` together with a labeling
`σ : V → List α` of its vertices by strings over an alphabet `α`. A path is a list of vertices in
which every two consecutive vertices are joined by an arc; vertices may repeat. It spells the
concatenation `spell σ p` of the labels of its vertices. An edit operation substitutes the symbol
at one position of a string by a different symbol, so it never changes lengths. For an edited
labeling `τ` with the label lengths of `σ` (`IsLabelEdit σ τ`), `labelEditCost σ τ` counts the
positions at which the labels of `σ` and `τ` differ, and `mismatches s s'` does the same for an
edited query `s'`.

Following Dondi, Mauri and Zoppis, a path `p` is an approximate matching of a query `s` requiring
`k` edit operations (`IsApproxMatching`) when edits of the labels and of the query make `p`
spell the edited query, with `k` edits in total, and a restricted approximate matching
(`IsRestrictedApproxMatching`) when only the labels are edited. The optimization problems ask
for matchings with the least number of edits (`IsMinimumApproxMatching`,
`IsMinimumRestrictedApproxMatching`); compatibility (`IsCompatible`, `HasCompatiblePath`) drops
the bound on the number of label edits.

## Main results

* `hasCompatiblePath_iff_of_length_eq`: when all labels and all blocks of the query have one
  positive length, a compatible path is a path that reads equal blocks at equal vertices.
* `hasCompatiblePath_iff_exists_nodup_of_length_one` (Lemma 1): with labels of length one and a
  query of pairwise distinct symbols, compatible paths are simple paths with `|s|` vertices.
* `hasCompatiblePath_binaryQuery_iff` (Lemma 2): the binary reduction from simple paths.
* `isCompatible_iff_exists_isRestrictedApproxMatching`: compatibility is feasibility of
  restricted approximate matching.
* `isDistanceOneFromDAG_coverGraph` (Lemma 3) and
  `exists_isRestrictedApproxMatching_coverGraph_iff`,
  `exists_isApproxMatching_coverGraph_iff` (Lemma 4 and the reduction of Theorem 5): when every
  element of the universe lies in some set, the Set Cover construction has a matching with at
  most `k` edits, with or without query edits, exactly when the universe has a cover by at most
  `k` sets.
* `exists_isMinimumApproxMatching_coverGraph_iff` and
  `exists_isMinimumRestrictedApproxMatching_coverGraph_iff`: under the same condition, the least
  number of edits equals the least size of a cover.

NP-completeness of compatibility, the inapproximability of restricted matching and the
fixed-parameter algorithm are stated in
`WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted`.

## References

* R. Dondi, G. Mauri and I. Zoppis, *Complexity issues of string to graph approximate
  matching*, extended version of a LATA 2020 paper, arXiv:2001.01961 (2020),
  <https://doi.org/10.48550/arXiv.2001.01961>, Sections 2–5.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.StringToGraphMatching

open Finset

variable {V α : Type*}

/-! ### Labeled graphs, paths and edit operations -/

/-- **Paths in a digraph.** A list `p` of vertices of a digraph `G` is a path when every two
consecutive entries of `p` are joined by an arc of `G`. Vertices may repeat, so a path need not
be simple; the empty list and every one-vertex list are paths.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2 (paths, not
necessarily simple). -/
def IsPath (G : Digraph V) (p : List V) : Prop :=
  p.IsChain G.Adj

/-- **String spelled by a path.** For a labeling `σ : V → List α` of the vertices by strings,
the string spelled by a list `p = v₁ ⋯ v_z` of vertices is the concatenation
`σ(v₁) σ(v₂) ⋯ σ(v_z)` of their labels.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2. -/
def spell (σ : V → List α) (p : List V) : List α :=
  (p.map σ).flatten

/-- **Mismatches of two strings.** For strings `u` and `v`, the number of positions `t < |u|`
at which `v` does not carry the symbol `u[t]`; a position past the end of `v` counts. For strings
of equal length this is the number of positions at which they differ, their Hamming distance.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2 (an edit operation
substitutes the symbol at one position by a different symbol). -/
def mismatches [DecidableEq α] (u v : List α) : ℕ :=
  #{t ∈ range u.length | u[t]? ≠ v[t]?}

/-- **Edited labelings.** A labeling `τ` arises from a labeling `σ` by edit operations of labels
when every label keeps its length, since a substitution changes a symbol and never a length.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2 (edit operations of
`G` are edit operations of the labels `σ(v)`). -/
def IsLabelEdit (σ τ : V → List α) : Prop :=
  ∀ v, (τ v).length = (σ v).length

/-- **Number of label edits.** For labelings `σ` and `τ` of a finite vertex set, the total
number of mismatches between the label `σ(v)` and the label `τ(v)`, summed over all vertices `v`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2. -/
def labelEditCost [Fintype V] [DecidableEq α] (σ τ : V → List α) : ℕ :=
  ∑ v, mismatches (σ v) (τ v)

variable [Fintype V] [DecidableEq α]

/-- **Approximate matchings.** A list `p` of vertices of the labeled graph `(G, σ)` is an
approximate matching of the query `s` requiring `k` edit operations when `p` is a path and there
are an edited labeling `τ` of `σ` and a string `s'` of the length of `s` such that `p` spells `s'`
under `τ` and `k` is the number of label edits plus the number of mismatches between `s` and `s'`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, the definition
before Problem 1. -/
def IsApproxMatching (G : Digraph V) (σ : V → List α) (s : List α) (p : List V) (k : ℕ) :
    Prop :=
  IsPath G p ∧ ∃ τ : V → List α, ∃ s' : List α, IsLabelEdit σ τ ∧ s'.length = s.length ∧
    spell τ p = s' ∧ labelEditCost σ τ + mismatches s s' = k

/-- **Restricted approximate matchings.** A list `p` of vertices of the labeled graph `(G, σ)`
is a restricted approximate matching of the query `s` requiring `k` edit operations when `p` is a
path and there is an edited labeling `τ` of `σ` with `k` label edits under which `p` spells `s`:
the query itself is not edited.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, the definition
before Problem 1. -/
def IsRestrictedApproxMatching (G : Digraph V) (σ : V → List α) (s : List α) (p : List V)
    (k : ℕ) : Prop :=
  IsPath G p ∧ ∃ τ : V → List α, IsLabelEdit σ τ ∧ spell τ p = s ∧ labelEditCost σ τ = k

/-- **Minimum approximate matchings.** An approximate matching `p` of `s` requiring `k` edit
operations is a solution of String to Graph Approximate Matching when no approximate matching of
`s` in `(G, σ)` requires fewer than `k` edit operations.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 1. -/
def IsMinimumApproxMatching (G : Digraph V) (σ : V → List α) (s : List α) (p : List V)
    (k : ℕ) : Prop :=
  IsApproxMatching G σ s p k ∧ ∀ q j, IsApproxMatching G σ s q j → k ≤ j

/-- **Minimum restricted approximate matchings.** A restricted approximate matching `p` of `s`
requiring `k` edit operations is a solution of String to Graph Restricted Approximate Matching
when no restricted approximate matching of `s` in `(G, σ)` requires fewer than `k` edit
operations.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 2. -/
def IsMinimumRestrictedApproxMatching (G : Digraph V) (σ : V → List α) (s : List α)
    (p : List V) (k : ℕ) : Prop :=
  IsRestrictedApproxMatching G σ s p k ∧ ∀ q j, IsRestrictedApproxMatching G σ s q j → k ≤ j

omit [Fintype V] [DecidableEq α] in
/-- **Compatible paths.** A list `p` of vertices of the labeled graph `(G, σ)` is compatible with
the query `s` when `p` is a path that spells `s` under some edited labeling `τ` of `σ`, with no
bound on the number of label edits and no edit of `s`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, the definition
before Problem 3. -/
def IsCompatible (G : Digraph V) (σ : V → List α) (s : List α) (p : List V) : Prop :=
  IsPath G p ∧ ∃ τ : V → List α, IsLabelEdit σ τ ∧ spell τ p = s

omit [Fintype V] [DecidableEq α] in
/-- **String to Graph Compatibility Matching.** The labeled graph `(G, σ)` has a path compatible
with the query `s`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3. -/
def HasCompatiblePath (G : Digraph V) (σ : V → List α) (s : List α) : Prop :=
  ∃ p, IsCompatible G σ s p

/-- **Compatibility is feasibility of restricted matching.** A list of vertices is compatible
with `s` exactly when it is a restricted approximate matching of `s` requiring some number of
edit operations.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2 (compatibility puts
no bound on the number of edit operations of graph labels) and the proof of Theorem 3. -/
theorem isCompatible_iff_exists_isRestrictedApproxMatching {G : Digraph V} {σ : V → List α}
    {s : List α} {p : List V} :
    IsCompatible G σ s p ↔ ∃ k, IsRestrictedApproxMatching G σ s p k := by
  constructor
  · rintro ⟨hp, τ, hτ, hs⟩
    exact ⟨_, hp, τ, hτ, hs, rfl⟩
  · rintro ⟨k, hp, τ, hτ, hs, -⟩
    exact ⟨hp, τ, hτ, hs⟩

/-- **Restricted matchings are approximate matchings.** A restricted approximate matching of `s`
requiring `k` edit operations is an approximate matching of `s` requiring `k` edit operations,
with the query left unedited.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2. -/
theorem IsRestrictedApproxMatching.isApproxMatching {G : Digraph V} {σ : V → List α}
    {s : List α} {p : List V} {k : ℕ} (h : IsRestrictedApproxMatching G σ s p k) :
    IsApproxMatching G σ s p k := by
  obtain ⟨hp, τ, hτ, hs, hk⟩ := h
  refine ⟨hp, τ, s, hτ, rfl, hs, ?_⟩
  simp [hk, mismatches]

/-! ### Compatibility with labels of one length -/

omit [Fintype V] [DecidableEq α] in
private theorem eq_of_flatten_eq {L : ℕ} (hL : 0 < L) :
    ∀ {xs ys : List (List α)}, (∀ x ∈ xs, x.length = L) → (∀ y ∈ ys, y.length = L) →
      xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
      have h1 := congrArg List.length h
      have h2 := hy y (by simp)
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at h1
      omega
  | x :: xs, [], hx, _, h => by
      have h1 := congrArg List.length h
      have h2 := hx x (by simp)
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append] at h1
      omega
  | x :: xs, y :: ys, hx, hy, h => by
      simp only [List.flatten_cons] at h
      obtain ⟨rfl, h2⟩ := List.append_inj h (by rw [hx x (by simp), hy y (by simp)])
      rw [eq_of_flatten_eq hL (fun x' hx' => hx x' (by simp [hx']))
        (fun y' hy' => hy y' (by simp [hy'])) h2]

omit [Fintype V] [DecidableEq α] in
/-- **Compatibility for labels of one positive length.** Suppose that every label of `σ` has
length `L > 0` and that the query is the concatenation of blocks `b₀, …, b_{h-1}`, each of length
`L`. Then `(G, σ)` has a path compatible with the query exactly when `G` has a path `p` with `h`
vertices that reads equal blocks at equal vertices: `p[i] = p[j]` implies `bᵢ = bⱼ`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3, proofs of Lemmas 1
and 2 (edits cannot change lengths, and a vertex visited twice reads the same edited label). -/
theorem hasCompatiblePath_iff_of_length_eq {G : Digraph V} {σ : V → List α} {L : ℕ}
    (hL : 0 < L) (hσ : ∀ v, (σ v).length = L) {bs : List (List α)}
    (hbs : ∀ b ∈ bs, b.length = L) :
    HasCompatiblePath G σ bs.flatten ↔
      ∃ p : List V, IsPath G p ∧ p.length = bs.length ∧
        ∀ i j : ℕ, p[i]? = p[j]? → bs[i]? = bs[j]? := by
  classical
  constructor
  · rintro ⟨p, hp, τ, hτ, hs⟩
    have hmap : p.map τ = bs := by
      refine eq_of_flatten_eq hL ?_ hbs hs
      intro x hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      rw [hτ v, hσ v]
    refine ⟨p, hp, by rw [← hmap, List.length_map], fun i j hij => ?_⟩
    rw [← hmap, List.getElem?_map, List.getElem?_map, hij]
  · rintro ⟨p, hp, hlen, hcons⟩
    let τ : V → List α := fun v => (bs[p.idxOf v]?).getD (σ v)
    have hτp : ∀ i (hi : i < p.length), τ p[i] = bs[i]'(hlen ▸ hi) := by
      intro i hi
      have hmem : p[i] ∈ p := List.getElem_mem hi
      have hlt : p.idxOf p[i] < p.length := List.idxOf_lt_length_of_mem hmem
      have hget : p[p.idxOf p[i]] = p[i] := List.getElem_idxOf hlt
      have h1 : p[p.idxOf p[i]]? = p[i]? := by
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hi, hget]
      have h2 := hcons _ _ h1
      simp only [τ, h2, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some]
    have hmap : p.map τ = bs := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      rw [List.getElem_map, hτp i (by simpa using h1)]
    refine ⟨p, hp, τ, fun v => ?_, by rw [spell, hmap]⟩
    simp only [τ]
    cases h : bs[p.idxOf v]? with
    | none => simp
    | some b =>
        simp only [Option.getD_some]
        rw [hbs b (List.mem_of_getElem? h), hσ v]

omit [Fintype V] [DecidableEq α] in
private theorem consistent_iff_nodup {β : Type*} {p : List V} {bs : List β}
    (hlen : p.length = bs.length) (hbs : bs.Nodup) :
    (∀ i j : ℕ, p[i]? = p[j]? → bs[i]? = bs[j]?) ↔ p.Nodup := by
  constructor
  · intro h
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj heq
    have h1 := (List.Nodup.getElem?_inj (by omega) hbs).1 (h i j heq)
    omega
  · intro hp i j hij
    by_cases hi : i < p.length
    · rw [(List.Nodup.getElem?_inj hi hp).1 hij]
    · by_cases hj : j < p.length
      · rw [(List.Nodup.getElem?_inj hj hp).1 hij.symm]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

omit [Fintype V] [DecidableEq α] in
/-- **Compatibility with labels of length one.** If every label of `σ` has length one, then
`(G, σ)` has a path compatible with `s` exactly when `G` has a path `p` with `|s|` vertices that
reads equal symbols of `s` at equal vertices: `p[i] = p[j]` implies `s[i] = s[j]`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 5 (labels of length
one) and the proof of Lemma 1. -/
theorem hasCompatiblePath_iff_of_length_one {G : Digraph V} {σ : V → List α}
    (hσ : ∀ v, (σ v).length = 1) {s : List α} :
    HasCompatiblePath G σ s ↔
      ∃ p : List V, IsPath G p ∧ p.length = s.length ∧
        ∀ i j : ℕ, p[i]? = p[j]? → s[i]? = s[j]? := by
  have hs : (s.map fun a => [a]).flatten = s := by
    induction s with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  have key := hasCompatiblePath_iff_of_length_eq (G := G) Nat.one_pos hσ
    (bs := s.map fun a => [a]) (by simp)
  rw [hs] at key
  rw [key]
  simp only [List.length_map, List.getElem?_map]
  constructor
  · rintro ⟨p, hp, hlen, h⟩
    refine ⟨p, hp, hlen, fun i j hij => ?_⟩
    have := h i j hij
    cases hi : s[i]? <;> cases hj : s[j]? <;> simp_all
  · rintro ⟨p, hp, hlen, h⟩
    exact ⟨p, hp, hlen, fun i j hij => by rw [h i j hij]⟩

omit [Fintype V] [DecidableEq α] in
/-- **Compatible paths of a query with distinct symbols are simple paths.** If every label of
`σ` has length one and the query `s` consists of pairwise distinct symbols, then `(G, σ)` has a
path compatible with `s` exactly when `G` has a simple path with `|s|` vertices. With
`s = y₁ ⋯ y_h` this is the correctness of the reduction from h-Path for labels of length
one.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1, Lemma 1. -/
theorem hasCompatiblePath_iff_exists_nodup_of_length_one {G : Digraph V} {σ : V → List α}
    (hσ : ∀ v, (σ v).length = 1) {s : List α} (hs : s.Nodup) :
    HasCompatiblePath G σ s ↔ ∃ p : List V, IsPath G p ∧ p.Nodup ∧ p.length = s.length := by
  rw [hasCompatiblePath_iff_of_length_one hσ]
  constructor
  · rintro ⟨p, hp, hlen, h⟩
    exact ⟨p, hp, (consistent_iff_nodup hlen hs).1 h, hlen⟩
  · rintro ⟨p, hp, hnd, hlen⟩
    exact ⟨p, hp, hlen, (consistent_iff_nodup hlen hs).2 hnd⟩

/-- **Binary blocks.** For natural numbers `h` and `i`, the binary string of length `h` whose
symbol at position `j < h` is `true` exactly when `j = i`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2 (the strings `sᵢ`,
with `1` written `true` and `0` written `false`). -/
def binaryBlock (h i : ℕ) : List Bool :=
  (List.range h).map fun j => decide (j = i)

/-- **Binary query.** For a natural number `h`, the concatenation of the binary blocks
`binaryBlock h 0, …, binaryBlock h (h - 1)`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2 (the query
`s = s₁ s₂ ⋯ s_h`). -/
def binaryQuery (h : ℕ) : List Bool :=
  ((List.range h).map (binaryBlock h)).flatten

omit [Fintype V] in
/-- **Binary reduction from simple paths.** Label every vertex of a digraph `G` by the string
of `h` symbols `false`. Then the labeled graph has a path compatible with `binaryQuery h`
exactly when `G` has a simple path with `h` vertices: the correctness of the reduction from
h-Path over a binary alphabet.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Lemma 2. -/
theorem hasCompatiblePath_binaryQuery_iff (G : Digraph V) (h : ℕ) :
    HasCompatiblePath G (fun _ => List.replicate h false) (binaryQuery h) ↔
      ∃ p : List V, IsPath G p ∧ p.Nodup ∧ p.length = h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · refine ⟨fun _ => ⟨[], by simp [IsPath], List.nodup_nil, rfl⟩, fun _ => ?_⟩
    exact ⟨[], by simp [IsPath], fun _ => [], fun v => by simp, by simp [spell, binaryQuery]⟩
  · have hnd : ((List.range h).map (binaryBlock h)).Nodup := by
      refine (List.nodup_range).map_on fun i hi j _ hij => ?_
      have h1 := congrArg (fun l => l[i]?) hij
      simp only [binaryBlock, List.getElem?_map, List.getElem?_range (List.mem_range.1 hi),
        Option.map_some, decide_true, Option.some.injEq] at h1
      simpa using h1.symm
    rw [binaryQuery, hasCompatiblePath_iff_of_length_eq hh (by simp)
      (by simp [binaryBlock])]
    constructor
    · rintro ⟨p, hp, hlen, hc⟩
      exact ⟨p, hp, (consistent_iff_nodup hlen hnd).1 hc, by simpa using hlen⟩
    · rintro ⟨p, hp, hp', hlen⟩
      have hlen' : p.length = ((List.range h).map (binaryBlock h)).length := by simpa using hlen
      exact ⟨p, hp, hlen', (consistent_iff_nodup hlen' hnd).2 hp'⟩

/-! ### Encoded instances -/

/-- **Encoded compatibility instances.** An encoded instance is a tuple `(N, E, ℓ, s)` of a
number `N` of vertices, a list `E` of arcs `(a, b)` between vertices `0, …, N - 1`, a list `ℓ` of
vertex labels, the label of vertex `v` being `ℓ[v]`, and a query string `s`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3 (the
input `G = (V, E, σ)` and `s`). -/
abbrev CompatibilityInstance (β : Type) : Type :=
  ℕ × List (ℕ × ℕ) × List (List β) × List β

/-- **Well-formed encoded instances.** An encoded instance `(N, E, ℓ, s)` is well formed when
`ℓ` has exactly `N` entries and every arc `(a, b)` in `E` satisfies `a < N` and `b < N`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3. -/
def WellFormedInstance {β : Type} (i : CompatibilityInstance β) : Prop :=
  i.2.2.1.length = i.1 ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1

/-- **Graph of an encoded instance.** The digraph on the vertices `0, …, N - 1` of an encoded
instance `(N, E, ℓ, s)` with an arc from `a` to `b` exactly when `(a, b)` belongs to `E`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3. -/
def instanceGraph {β : Type} (i : CompatibilityInstance β) : Digraph (Fin i.1) where
  Adj a b := ((a : ℕ), (b : ℕ)) ∈ i.2.1

/-- **Labels of an encoded instance.** In an encoded instance `(N, E, ℓ, s)`, vertex `v` is
labeled by the entry `ℓ[v]`, and by the empty string when `ℓ` has no entry at `v`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3. -/
def instanceLabel {β : Type} (i : CompatibilityInstance β) (v : Fin i.1) : List β :=
  i.2.2.1.getD v []

/-- **Compatible encoded instances.** An encoded instance `(N, E, ℓ, s)` is a yes-instance of
String to Graph Compatibility Matching when it is well formed and its labeled graph has a path
compatible with `s`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3. -/
def IsCompatibleInstance {β : Type} (i : CompatibilityInstance β) : Prop :=
  WellFormedInstance i ∧ HasCompatiblePath (instanceGraph i) (instanceLabel i) i.2.2.2

/-- **Encoded instances with labels of length one.** Every entry of the label list `ℓ` of the
encoded instance `(N, E, ℓ, s)` has length one.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1 (graph labels of
length one). -/
def HasUnitLabels {β : Type} (i : CompatibilityInstance β) : Prop :=
  ∀ l ∈ i.2.2.1, l.length = 1

open Classical in
/-- **The compatibility decision problem.** For an alphabet `β` with the canonical bitstring
encoding, the decision problem that accepts a bitstring exactly when it decodes to a compatible
encoded instance over `β`. Bitstrings that do not decode to an instance are rejected. With
`β = Bool` this is compatibility over a binary alphabet.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2, Problem 3, and
Section 3.2 (binary alphabet). -/
noncomputable def compatibilityDec (β : Type) [MetaMathlibExt.BitstringEncoding β] :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := CompatibilityInstance β) x with
  | some i => decide (IsCompatibleInstance i)
  | none => false

open Classical in
/-- **The compatibility decision problem for labels of length one.** The decision problem that
accepts a bitstring exactly when it decodes to an encoded instance over the alphabet `ℕ` whose
labels all have length one and which is compatible. Other bitstrings are rejected.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1. -/
noncomputable def unitCompatibilityDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := CompatibilityInstance ℕ) x with
    | some i => decide (HasUnitLabels i ∧ IsCompatibleInstance i)
    | none => false

/-! ### Edit counts for labels of length one -/

/-- **Mismatches of one-symbol strings.** The strings `[a]` and `[b]` have no mismatch when
`a = b` and one mismatch otherwise.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2. -/
theorem mismatches_singleton (a b : α) : mismatches [a] [b] = if a = b then 0 else 1 := by
  by_cases h : a = b <;> simp [mismatches, h, Finset.filter_singleton]

/-- **Label edits for labels of length one.** If every label of `σ` has length one and `τ` is an
edited labeling of `σ`, then the number of label edits is the number of vertices whose label
changes.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 2. -/
theorem labelEditCost_eq_card_of_length_one {σ τ : V → List α} (hσ : ∀ v, (σ v).length = 1)
    (hτ : IsLabelEdit σ τ) : labelEditCost σ τ = #{v | σ v ≠ τ v} := by
  rw [labelEditCost, card_filter]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hσ v)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 ((hτ v).trans (hσ v))
  rw [ha, hb, mismatches_singleton]
  by_cases hab : a = b <;> simp [hab]

/-! ### Graphs at distance one from a DAG -/

omit [Fintype V] [DecidableEq α] in
/-- **Acyclic digraphs.** A digraph is acyclic, a DAG, when no vertex reaches itself by a
nonempty sequence of arcs: the transitive closure of the arc relation is irreflexive.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (directed acyclic
graphs). -/
def IsAcyclic (G : Digraph V) : Prop :=
  ∀ v, ¬ Relation.TransGen G.Adj v v

omit [Fintype V] [DecidableEq α] in
/-- **Deleting a vertex.** The digraph `deleteVertex G w` has the arcs of `G` between vertices
other than `w`. The vertex `w` stays, with no arcs.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (removing a vertex
of `G`). -/
def deleteVertex (G : Digraph V) (w : V) : Digraph V where
  Adj a b := a ≠ w ∧ b ≠ w ∧ G.Adj a b

omit [Fintype V] [DecidableEq α] in
/-- **Distance one from a DAG.** A digraph has distance one from a DAG when removing a single
vertex leaves an acyclic digraph.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, before Lemma 3. -/
def IsDistanceOneFromDAG (G : Digraph V) : Prop :=
  ∃ w, IsAcyclic (deleteVertex G w)

/-! ### The Set Cover construction -/

variable {m n : ℕ}

/-- **Set covers.** For subsets `S i` of the universe `{0, …, n - 1}` indexed by `i < m`, a set
`C` of indices is a cover when every element `u` of the universe lies in `S i` for some `i ∈ C`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Problem 5. -/
def IsSetCover (S : Fin m → Finset (Fin n)) (C : Finset (Fin m)) : Prop :=
  ∀ u, ∃ i ∈ C, u ∈ S i

/-- **Minimum set covers.** A cover `C` of the universe by the sets `S i` is a minimum cover when
no cover has fewer indices than `C`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Problem 5
(Minimum Set Cover). -/
def IsMinimumSetCover (S : Fin m → Finset (Fin n)) (C : Finset (Fin m)) : Prop :=
  IsSetCover S C ∧ ∀ C', IsSetCover S C' → C.card ≤ C'.card

/-- **Symbols of the Set Cover construction.** The alphabet of the construction consists of a
symbol `x0` for the hub, a symbol `x i` for each set `S i`, a symbol `y u` for each element `u`
of the universe, and one further symbol `z`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (the alphabet
`{xᵢ : 0 ≤ i ≤ m} ∪ {yᵢ : 1 ≤ i ≤ n} ∪ {z}`). -/
inductive CoverSymbol (m n : ℕ) where
  | x0 : CoverSymbol m n
  | x (i : Fin m) : CoverSymbol m n
  | y (u : Fin n) : CoverSymbol m n
  | z : CoverSymbol m n
  deriving DecidableEq

/-- **Vertices of the Set Cover construction.** One hub vertex, one vertex for each set `S i`,
and one leaf vertex for each pair `(i, u)` with `u ∈ S i`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (the vertices `v₀`,
`vᵢ` and `v_{i,j}`). -/
abbrev CoverVertex (S : Fin m → Finset (Fin n)) : Type :=
  Unit ⊕ (Fin m ⊕ {q : Fin m × Fin n // q.2 ∈ S q.1})

/-- **Graph of the Set Cover construction.** The arcs go from the hub to every set vertex, from
the vertex of `S i` to every leaf `(i, u)`, and from every leaf back to the hub.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (the arc set `E`). -/
def coverGraph (S : Fin m → Finset (Fin n)) : Digraph (CoverVertex S) where
  Adj a b := match a, b with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl i), .inr (.inr q) => q.1.1 = i
    | .inr (.inr _), .inl _ => True
    | _, _ => False

/-- **Labels of the Set Cover construction.** The hub is labeled `x0`, the vertex of `S i` is
labeled `x i`, and the leaf `(i, u)` is labeled `y u`; every label has length one.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (the labeling
`σ`). -/
def coverLabel (S : Fin m → Finset (Fin n)) : CoverVertex S → List (CoverSymbol m n)
  | .inl _ => [.x0]
  | .inr (.inl i) => [.x i]
  | .inr (.inr q) => [.y q.1.2]

/-- **Query of the Set Cover construction.** The string `x0 z y₀ x0 z y₁ ⋯ x0 z y_{n-1}` of
length `3n`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (the query
`s = x₀ z y₁ x₀ z y₂ ⋯ x₀ z y_n`). -/
def coverQuery (m n : ℕ) : List (CoverSymbol m n) :=
  (List.finRange n).flatMap fun u => [.x0, .z, .y u]

omit [Fintype V] [DecidableEq α] in
private theorem spell_append (σ : V → List α) (p q : List V) :
    spell σ (p ++ q) = spell σ p ++ spell σ q := by
  simp [spell]

omit [Fintype V] [DecidableEq α] in
private theorem flatten_map_singleton (c : V → α) :
    ∀ p : List V, (p.map fun v => [c v]).flatten = p.map c
  | [] => rfl
  | v :: p => by
      simp only [List.map_cons, List.flatten_cons, List.singleton_append,
        flatten_map_singleton c p]

private theorem getElem?_flatMap_of_length_three {β γ : Type*} (f : γ → List β)
    (hf : ∀ c, (f c).length = 3) :
    ∀ (l : List γ) (i r : ℕ), r < 3 → (l.flatMap f)[3 * i + r]? = l[i]?.bind fun c => (f c)[r]?
  | [], i, r, _ => by simp
  | c :: l, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
      simp
  | c :: l, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; omega), hf]
      have h3 : 3 * (i + 1) + r - 3 = 3 * i + r := by omega
      rw [h3, getElem?_flatMap_of_length_three f hf l i r hr]
      simp

/-- **Length of the Set Cover query.** The query of the construction has length `3n`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4 (`|s| = 3n`). -/
theorem length_coverQuery (m n : ℕ) : (coverQuery m n).length = 3 * n := by
  simp [coverQuery, List.length_flatMap, mul_comm]

private theorem coverQuery_getElem? (u : Fin n) (r : ℕ) (hr : r < 3) :
    (coverQuery m n)[3 * u.val + r]? = ([.x0, .z, .y u] : List (CoverSymbol m n))[r]? := by
  rw [coverQuery, getElem?_flatMap_of_length_three _ (fun _ => rfl) _ _ _ hr,
    List.getElem?_eq_getElem (by simp)]
  simp

/-- **The Set Cover graph has distance one from a DAG** (Lemma 3). The graph of the Set Cover
construction has distance one from a DAG.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Lemma 3. -/
theorem isDistanceOneFromDAG_coverGraph (S : Fin m → Finset (Fin n)) :
    IsDistanceOneFromDAG (coverGraph S) := by
  let r : CoverVertex S → ℕ := fun w => match w with
    | .inr (.inr _) => 1
    | _ => 0
  have step : ∀ a b, (deleteVertex (coverGraph S) (.inl ())).Adj a b → r a < r b := by
    rintro (a | a | a) (b | b | b) ⟨ha, hb, hab⟩ <;> simp_all [coverGraph, r]
  have key : ∀ a b, Relation.TransGen (deleteVertex (coverGraph S) (.inl ())).Adj a b →
      r a < r b := by
    intro a b h
    induction h with
    | single hab => exact step _ _ hab
    | tail _ hbc ih => exact ih.trans (step _ _ hbc)
  exact ⟨.inl (), fun v hv => lt_irrefl _ (key v v hv)⟩

private def coverEdit (S : Fin m → Finset (Fin n)) (C : Finset (Fin m)) :
    CoverVertex S → List (CoverSymbol m n)
  | .inr (.inl i) => if i ∈ C then [.z] else [.x i]
  | v => coverLabel S v

private theorem isChain_coverBlocks (S : Fin m → Finset (Fin n)) (g : Fin n → Fin m)
    (hg : ∀ u, u ∈ S (g u)) : ∀ l : List (Fin n),
      (l.flatMap fun u => ([.inl (), .inr (.inl (g u)), .inr (.inr ⟨(g u, u), hg u⟩)] :
        List (CoverVertex S))).IsChain (coverGraph S).Adj
  | [] => by simp
  | u :: l => by
      rw [List.flatMap_cons]
      refine List.IsChain.append ?_ (isChain_coverBlocks S g hg l) ?_
      · simp [coverGraph, List.isChain_cons_cons]
      · intro a ha b hb
        cases l with
        | nil => simp at hb
        | cons u' l' =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
              Option.some.injEq] at ha
            simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
              Option.some.injEq] at hb
            subst ha hb
            simp [coverGraph]

/-- **From a cover to a restricted matching** (Lemma 4, first direction). If `C` covers the
universe, then the Set Cover construction has a restricted approximate matching of its query
that requires exactly `|C|` edit operations.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Lemma 4. -/
theorem exists_isRestrictedApproxMatching_of_isSetCover {S : Fin m → Finset (Fin n)}
    {C : Finset (Fin m)} (hC : IsSetCover S C) :
    ∃ p, IsRestrictedApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p C.card := by
  classical
  choose g hgC hg using hC
  refine ⟨(List.finRange n).flatMap fun u =>
    [.inl (), .inr (.inl (g u)), .inr (.inr ⟨(g u, u), hg u⟩)], isChain_coverBlocks S g hg _,
    coverEdit S C, ?_, ?_, ?_⟩
  · rintro (v | v | v)
    · rfl
    · simp only [coverEdit, coverLabel]
      split_ifs <;> rfl
    · rfl
  · have : ∀ l : List (Fin n), spell (coverEdit S C) (l.flatMap fun u =>
        ([.inl (), .inr (.inl (g u)), .inr (.inr ⟨(g u, u), hg u⟩)] : List (CoverVertex S))) =
        l.flatMap fun u => [.x0, .z, .y u] := by
      intro l
      induction l with
      | nil => rfl
      | cons u l ih =>
          rw [List.flatMap_cons, spell_append, ih, List.flatMap_cons]
          simp [spell, coverEdit, coverLabel, hgC u]
    exact this _
  · simp only [labelEditCost, Fintype.sum_sum_type, coverLabel, coverEdit]
    simp [mismatches_singleton, apply_ite]

private theorem card_image_le_card_image_of_factor {ι β γ : Type*} [DecidableEq β]
    [DecidableEq γ] {s : Finset ι} {g : ι → β} {ψ : ι → γ}
    (h : ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b → g a = g b) : (s.image g).card ≤ (s.image ψ).card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty ι := ⟨a₀⟩
  let k : γ → β := fun x => g (Function.invFunOn ψ (s : Set ι) x)
  have hsub : s.image g ⊆ (s.image ψ).image k := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨ψ a, mem_image_of_mem ψ ha, ?_⟩
    have hex : ∃ a' ∈ (s : Set ι), ψ a' = ψ a := ⟨a, ha, rfl⟩
    obtain ⟨hmem, heq⟩ := Function.invFunOn_pos hex
    exact h _ hmem a ha heq
  exact (card_le_card hsub).trans card_image_le

/-- **From an approximate matching to a cover** (Lemma 4 and Theorem 5, second direction).
Suppose that every element of the universe lies in some set `S i`. If the Set Cover construction
has an approximate matching of its query requiring `k` edit operations, on the labels or on the
query, then the universe has a cover by at most `k` sets.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Lemma 4 and the
proof of Theorem 5. -/
theorem exists_isSetCover_of_isApproxMatching {S : Fin m → Finset (Fin n)}
    (hU : ∀ u, ∃ i, u ∈ S i) {p : List (CoverVertex S)} {k : ℕ}
    (h : IsApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p k) :
    ∃ C, IsSetCover S C ∧ C.card ≤ k := by
  classical
  obtain ⟨hp, τ, s', hτ, hlen', hsp, hk⟩ := h
  choose f hf using hU
  have hσ1 : ∀ v, (coverLabel S v).length = 1 := by
    rintro (v | v | v) <;> rfl
  have hτ1 : ∀ v, ∃ a, τ v = [a] := fun v => List.length_eq_one_iff.1 ((hτ v).trans (hσ1 v))
  choose c hc using hτ1
  have hτc : τ = fun v => [c v] := funext hc
  subst hτc
  have hs' : s' = p.map c := by rw [← hsp, spell, flatten_map_singleton]
  have hplen : p.length = 3 * n := by
    rw [← List.length_map (f := c), ← hs', hlen', length_coverQuery]
  have hs't : ∀ t (ht : t < p.length), s'[t]? = some (c p[t]) := by
    intro t ht
    rw [hs', List.getElem?_map, List.getElem?_eq_getElem ht]
    rfl
  set EV : Finset (CoverVertex S) := univ.filter fun v => coverLabel S v ≠ [c v] with hEV
  set EP : Finset ℕ := (range (3 * n)).filter
    fun t => (coverQuery m n)[t]? ≠ s'[t]? with hEP
  have hcost : labelEditCost (coverLabel S) (fun v => [c v]) = EV.card :=
    labelEditCost_eq_card_of_length_one hσ1 hτ
  have hmis : mismatches (coverQuery m n) s' = EP.card := by
    rw [mismatches, length_coverQuery]
  have h1 : ∀ u : Fin n, 3 * u.val + 1 < p.length := fun u => by omega
  have h2 : ∀ u : Fin n, 3 * u.val + 2 < p.length := fun u => by omega
  have hadj : ∀ u : Fin n, (coverGraph S).Adj (p[3 * u.val + 1]'(h1 u)) (p[3 * u.val + 2]'(h2 u)) :=
    fun u => List.isChain_iff_getElem.1 hp (3 * u.val + 1) (h2 u)
  have hz : ∀ u : Fin n, 3 * u.val + 1 ∉ EP → c (p[3 * u.val + 1]'(h1 u)) = .z := by
    intro u hu
    have hq := coverQuery_getElem? (m := m) u 1 (by omega)
    simp only [hEP, mem_filter, mem_range, not_and, not_not] at hu
    have := hu (by omega)
    rw [hq, hs't _ (h1 u)] at this
    simpa using this.symm
  have hy : ∀ u : Fin n, 3 * u.val + 2 ∉ EP → c (p[3 * u.val + 2]'(h2 u)) = .y u := by
    intro u hu
    have hq := coverQuery_getElem? (m := m) u 2 (by omega)
    simp only [hEP, mem_filter, mem_range, not_and, not_not] at hu
    have := hu (by omega)
    rw [hq, hs't _ (h2 u)] at this
    simpa using this.symm
  let own : Fin n → Prop := fun u =>
    ∃ q : {q : Fin m × Fin n // q.2 ∈ S q.1}, p[3 * u.val + 2]'(h2 u) = .inr (.inr q) ∧ q.1.2 = u
  let g : Fin n → Fin m := fun u => if hu : own u then (Classical.choose hu).1.1 else f u
  let ψ : Fin n → CoverVertex S ⊕ ℕ := fun u =>
    if own u then
      (if 3 * u.val + 1 ∈ EP then .inr (3 * u.val + 1) else .inl (p[3 * u.val + 1]'(h1 u)))
    else (if 3 * u.val + 2 ∈ EP then .inr (3 * u.val + 2) else .inl (p[3 * u.val + 2]'(h2 u)))
  have hset : ∀ u (hu : own u),
      p[3 * u.val + 1]'(h1 u) = .inr (.inl (Classical.choose hu).1.1) := by
    intro u hu
    have hspec := Classical.choose_spec hu
    have ha := hadj u
    rw [hspec.1] at ha
    generalize p[3 * u.val + 1]'(h1 u) = w at ha ⊢
    rcases w with w | w | w
    · simp [coverGraph] at ha
    · simp only [coverGraph] at ha
      rw [ha]
    · simp [coverGraph] at ha
  have hg : ∀ u, u ∈ S (g u) := by
    intro u
    by_cases hu : own u
    · have hspec := Classical.choose_spec hu
      simp only [g, hu, ↓reduceDIte]
      have := (Classical.choose hu).2
      rwa [hspec.2] at this
    · simp only [g, hu, ↓reduceDIte]
      exact hf u
  have hψ : ∀ u, ψ u ∈ EV.disjSum EP := by
    intro u
    by_cases hu : own u
    · by_cases hE : 3 * u.val + 1 ∈ EP
      · simp only [ψ, hu, hE, ↓reduceIte]
        exact inr_mem_disjSum.2 hE
      · simp only [ψ, hu, hE, ↓reduceIte]
        refine inl_mem_disjSum.2 ?_
        simp only [hEV, mem_filter, mem_univ, true_and, hz u hE]
        generalize p[3 * u.val + 1]'(h1 u) = w
        rcases w with w | w | w <;> simp [coverLabel]
    · by_cases hE : 3 * u.val + 2 ∈ EP
      · simp only [ψ, hu, hE, ↓reduceIte]
        exact inr_mem_disjSum.2 hE
      · simp only [ψ, hu, hE, ↓reduceIte]
        refine inl_mem_disjSum.2 ?_
        simp only [hEV, mem_filter, mem_univ, true_and, hy u hE]
        intro heq
        apply hu
        generalize hw : p[3 * u.val + 2]'(h2 u) = w at heq
        rcases w with w | w | w
        · simp [coverLabel] at heq
        · simp [coverLabel] at heq
        · exact ⟨w, hw, by simpa [coverLabel] using heq⟩
  have hfac : ∀ a ∈ (univ : Finset (Fin n)), ∀ b ∈ (univ : Finset (Fin n)),
      ψ a = ψ b → g a = g b := by
    intro a _ b _ hab
    by_cases ha : own a <;> by_cases hb : own b
    · by_cases hEa : 3 * a.val + 1 ∈ EP <;> by_cases hEb : 3 * b.val + 1 ∈ EP <;>
        simp only [ψ, ha, hb, hEa, hEb, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq] at hab
      · rw [show a = b from Fin.ext (by omega)]
      · rw [hset a ha, hset b hb, Sum.inr.injEq, Sum.inl.injEq] at hab
        simp only [g, ha, hb, ↓reduceDIte, hab]
    · by_cases hEa : 3 * a.val + 1 ∈ EP <;> by_cases hEb : 3 * b.val + 2 ∈ EP <;>
        simp only [ψ, ha, hb, hEa, hEb, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq] at hab
      · omega
      · have h1' := hz a hEa
        rw [hab, hy b hEb] at h1'
        exact absurd h1' (by simp)
    · by_cases hEa : 3 * a.val + 2 ∈ EP <;> by_cases hEb : 3 * b.val + 1 ∈ EP <;>
        simp only [ψ, ha, hb, hEa, hEb, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq] at hab
      · omega
      · have h1' := hz b hEb
        rw [← hab, hy a hEa] at h1'
        exact absurd h1' (by simp)
    · by_cases hEa : 3 * a.val + 2 ∈ EP <;> by_cases hEb : 3 * b.val + 2 ∈ EP <;>
        simp only [ψ, ha, hb, hEa, hEb, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq] at hab
      · rw [show a = b from Fin.ext (by omega)]
      · have h1' := hy a hEa
        rw [hab, hy b hEb, CoverSymbol.y.injEq] at h1'
        rw [h1']
  refine ⟨univ.image g, fun u => ⟨g u, mem_image_of_mem g (mem_univ u), hg u⟩, ?_⟩
  calc (univ.image g).card ≤ (univ.image ψ).card := card_image_le_card_image_of_factor hfac
    _ ≤ (EV.disjSum EP).card := card_le_card (image_subset_iff.2 fun u _ => hψ u)
    _ = k := by rw [card_disjSum, ← hk, hcost, hmis]

/-- **Restricted matchings and covers** (Lemma 4). Suppose that every element of the universe lies
in some set `S i`. Then, for every `k`, the Set Cover construction has a restricted approximate
matching of its query requiring at most `k` edit operations exactly when the universe has a
cover by at most `k` sets.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Lemma 4 and
Theorem 4. -/
theorem exists_isRestrictedApproxMatching_coverGraph_iff {S : Fin m → Finset (Fin n)}
    (hU : ∀ u, ∃ i, u ∈ S i) (k : ℕ) :
    (∃ p j, j ≤ k ∧
        IsRestrictedApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p j) ↔
      ∃ C, IsSetCover S C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨p, j, hj, h⟩
    obtain ⟨C, hC, hCj⟩ := exists_isSetCover_of_isApproxMatching hU h.isApproxMatching
    exact ⟨C, hC, hCj.trans hj⟩
  · rintro ⟨C, hC, hCk⟩
    obtain ⟨p, hp⟩ := exists_isRestrictedApproxMatching_of_isSetCover hC
    exact ⟨p, C.card, hCk, hp⟩

/-- **Approximate matchings and covers** (Theorem 5). Suppose that every element of the universe
lies in some set `S i`. Then, for every `k`, the Set Cover construction has an approximate
matching of its query requiring at most `k` edit operations, on the labels or on the query,
exactly when the universe has a cover by at most `k` sets.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, proof of
Theorem 5. -/
theorem exists_isApproxMatching_coverGraph_iff {S : Fin m → Finset (Fin n)}
    (hU : ∀ u, ∃ i, u ∈ S i) (k : ℕ) :
    (∃ p j, j ≤ k ∧ IsApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p j) ↔
      ∃ C, IsSetCover S C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨p, j, hj, h⟩
    obtain ⟨C, hC, hCj⟩ := exists_isSetCover_of_isApproxMatching hU h
    exact ⟨C, hC, hCj.trans hj⟩
  · rintro ⟨C, hC, hCk⟩
    obtain ⟨p, hp⟩ := exists_isRestrictedApproxMatching_of_isSetCover hC
    exact ⟨p, C.card, hCk, hp.isApproxMatching⟩

omit [Fintype V] [DecidableEq α] in
private theorem exists_min_iff_of_forall_iff {X Y : Type*} {P : X → ℕ → Prop} {Q : Y → Prop}
    (cost : Y → ℕ) (h : ∀ k, (∃ x j, j ≤ k ∧ P x j) ↔ ∃ y, Q y ∧ cost y ≤ k) (k : ℕ) :
    (∃ x, P x k ∧ ∀ x' j, P x' j → k ≤ j) ↔
      ∃ y, (Q y ∧ ∀ y', Q y' → cost y ≤ cost y') ∧ cost y = k := by
  constructor
  · rintro ⟨x, hx, hmin⟩
    obtain ⟨y, hy, hyk⟩ := (h k).1 ⟨x, k, le_rfl, hx⟩
    have hle : ∀ y', Q y' → k ≤ cost y' := by
      intro y' hy'
      obtain ⟨x', j, hj, hx'⟩ := (h (cost y')).2 ⟨y', hy', le_rfl⟩
      exact (hmin x' j hx').trans hj
    exact ⟨y, ⟨hy, fun y' hy' => hyk.trans (hle y' hy')⟩, le_antisymm hyk (hle y hy)⟩
  · rintro ⟨y, ⟨hy, hymin⟩, rfl⟩
    have hle : ∀ x' j, P x' j → cost y ≤ j := by
      intro x' j hx'
      obtain ⟨y', hy', hy'j⟩ := (h j).1 ⟨x', j, le_rfl, hx'⟩
      exact (hymin y' hy').trans hy'j
    obtain ⟨x, j, hj, hx⟩ := (h (cost y)).2 ⟨y, hy, le_rfl⟩
    obtain rfl : j = cost y := le_antisymm hj (hle x j hx)
    exact ⟨x, hx, hle⟩

/-- **Optimal restricted matchings and minimum covers.** Suppose that every element of the
universe lies in some set `S i`. Then the Set Cover construction has a minimum restricted
approximate matching of its query requiring `k` edit operations exactly when a minimum cover of
the universe has `k` sets.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, Lemma 4 and
Theorem 4. -/
theorem exists_isMinimumRestrictedApproxMatching_coverGraph_iff {S : Fin m → Finset (Fin n)}
    (hU : ∀ u, ∃ i, u ∈ S i) (k : ℕ) :
    (∃ p, IsMinimumRestrictedApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p k) ↔
      ∃ C, IsMinimumSetCover S C ∧ C.card = k :=
  exists_min_iff_of_forall_iff Finset.card
    (exists_isRestrictedApproxMatching_coverGraph_iff hU) k

/-- **Optimal approximate matchings and minimum covers.** Suppose that every element of the
universe lies in some set `S i`. Then the Set Cover construction has a minimum approximate
matching of its query requiring `k` edit operations exactly when a minimum cover of the universe
has `k` sets.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 4, proof of
Theorem 5. -/
theorem exists_isMinimumApproxMatching_coverGraph_iff {S : Fin m → Finset (Fin n)}
    (hU : ∀ u, ∃ i, u ∈ S i) (k : ℕ) :
    (∃ p, IsMinimumApproxMatching (coverGraph S) (coverLabel S) (coverQuery m n) p k) ↔
      ∃ C, IsMinimumSetCover S C ∧ C.card = k :=
  exists_min_iff_of_forall_iff Finset.card (exists_isApproxMatching_coverGraph_iff hU) k

end Domains.Biology.ComputationalBiology.StringToGraphMatching
