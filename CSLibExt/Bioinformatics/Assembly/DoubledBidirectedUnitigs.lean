/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import Mathlib.Data.Sym.Sym2

/-!
# Maximal unitigs of doubled versus bidirected de Bruijn graphs

Assemblers model the two strands of DNA either with the doubled de Bruijn graph, which keeps a
`k`-mer and its reverse complement as two vertices, or with the bidirected de Bruijn graph, which
merges them into one vertex with two sides. Rahman and Medvedev compare the maximal unitigs of the
two graphs. Words are lists over a linearly ordered alphabet `α` with an involutive complement
`c : α → α` that fixes no letter (for DNA, `BidirectedDeBruijn.dnaComplement`), and `rc c x`
(`BidirectedDeBruijn.rc`) is the reverse complement of `x`. `K` is a canonical set of `k`-mers
(`IsCanonical`: `x ≤ rc c x`) with `k` odd, so no `k`-mer is its own reverse complement.

* The doubled de Bruijn graph `G_dbl(K)` is the node-centric de Bruijn graph
  `CompactedDeBruijn.deBruijnAdj` on `doubled c K = K ∪ K̄`. Its unitigs and maximal unitigs are
  `CompactedDeBruijn.IsNonBranching` and `CompactedDeBruijn.IsUnitig`, and `NoCircularUnitig`
  says that it has no circular unitig.
* The bidirected de Bruijn graph `G_bid(K)` has the vertex sides `(u, s)` (`sides K`, encoded as
  `BidirectedDeBruijn.Endpt`) and the edges `{p, q}` (`edges c K`) given by oriented overlaps
  (`IsOverlap`); in the degree `degree c K` an inverted loop counts twice. Its walks, unitigs and
  maximal unitigs are `IsBidWalk`, `IsBidUnitig` and `IsMaximalBidUnitig`, and `FirstLoop` and
  `LastLoop` say that the first or the last endpoint side of a walk carries a lonely inverted
  loop.
* The walk map `F_W` (`walkMap`) replaces each word `x` of a walk by `signed c x`, its canonical
  strand with a strand bit (`BidirectedDeBruijn.signed`). By `bijOn_signed`, `signed c` is the
  source's bijection `F_V` from the vertices of `G_dbl(K)` onto the vertex sides of `G_bid(K)`, and
  `orient(signed c x) = x` (`BidirectedDeBruijn.decode_signed`).

## Main results

* `maximalUnitigs_doubled_bidirected` (Theorem 2): if `G_dbl(K)` has no circular unitig, then
  `F_W` preserves spellings and is a bijection from the nonpalindromic maximal unitigs of
  `G_dbl(K)` onto the maximal unitigs of `G_bid(K)` with no lonely inverted loop at their endpoint
  sides; reversal `rev` is a bijection from those with a lonely inverted loop only at the last
  endpoint side onto those with one only at the first; and `headMap`, the walk map of the first
  half, is a bijection from the palindromic maximal unitigs of `G_dbl(K)` onto those with a lonely
  inverted loop only at the last endpoint side.
* `IsMaximalBidUnitig.not_firstLoop_and_lastLoop` (Lemma B.16): under the same hypothesis no
  maximal unitig of `G_bid(K)` has lonely inverted loops at both endpoint sides, so the three
  classes partition them.
* `bijOn_walkMap_of_forall_tail_ne` (Corollary 2): if moreover no `k`-mer of `K ∪ K̄` has a
  palindromic suffix of length `k - 1`, then `F_W` is a bijection between the maximal unitigs of
  the two graphs.
* `bijOn_signed`, `mk_mem_edges_iff`, `bijOn_walkMap` and `bidSpell_walkMap` (Lemmas B.10–B.12):
  `F_V` is a bijection from the vertices of `G_dbl(K)` onto the vertex sides of `G_bid(K)`, a pair
  of mirror edges gives one bidirected edge, and `F_W` is a spelling-preserving bijection between
  the walks of the two graphs.
* `isMaximalBidUnitig_iff`, `NoCircularUnitig.nodup_of_isChain` and `nodup_of_isBidWalk`: maximal
  unitigs are the unitigs that are not a proper subwalk of another unitig, and if `G_dbl(K)` has
  no circular unitig, no walk of either graph with the degrees of a unitig repeats a vertex or a
  vertex side.

## Implementation notes

* The source excludes periodic cycles from unitigs and admits simple cycles; here the vertices or
  vertex sides of a unitig are pairwise distinct. The two notions agree under the hypotheses of
  `NoCircularUnitig.nodup_of_isChain` and `nodup_of_isBidWalk`, which every result above that
  compares maximal unitigs assumes.
* The source works over the DNA alphabet `{A, C, G, T}`; here any linearly ordered alphabet with
  an involutive complement that fixes no letter will do, and the order serves only to choose the
  canonical strand.
* Maximal unitigs are defined by the absence of extensions by one vertex or vertex side;
  `isMaximalBidUnitig_iff` and `CompactedDeBruijn.isUnitig_iff_maximal` give the source's form.

## References

* A. Rahman and P. Medvedev, *Assembler artifacts include misassembly because of unsafe unitigs
  and underassembly because of bidirected graphs*, Genome Research 32(9) (2022) 1746–1753,
  doi:10.1101/gr.276601.122: Methods (Preliminaries; The relationship between the doubled dBG and
  the bidirected dBG), Theorem 2, Corollary 2 and Supplemental Material, Appendix B.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.DoubledBidirectedUnitigs

open Cslib.Bioinformatics.Assembly.DeBruijn (kmerEdge kmers spell)
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (rc rc_rc rc_ne_of_odd Endpt signed decode
  decode_signed toggle)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (deBruijnAdj outDeg inDeg Forced
  IsNonBranching IsUnitig IsCircular IsWalk eq_of_forced_of_adj eq_of_forced_of_adj'
  kmers_spell_of_isChain)

variable {α : Type*}

/-! ### The doubled de Bruijn graph -/

section Doubled

variable [DecidableEq α]

/-- **Vertices of the doubled de Bruijn graph.** For a letter map `c : α → α`, the complement,
and a finite set `K` of words, the set `K ∪ K̄` of the words of `K` and of their reverse
complements `rc c x` (`BidirectedDeBruijn.rc`: the word reversed, each letter complemented). The
doubled de Bruijn graph `G_dbl(K) = G_basic(K ∪ K̄)` is the node-centric de Bruijn graph
`CompactedDeBruijn.deBruijnAdj (doubled c K)` on this set: an edge `x → y` joins `x, y ∈ K ∪ K̄`
when `suf(x) = pre(y)`, which for `k`-mers is `x.tail = y.dropLast`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings and Directed dBGs). -/
def doubled (c : α → α) (K : Finset (List α)) : Finset (List α) :=
  K ∪ K.image (rc c)

/-- **No circular unitig in the doubled de Bruijn graph.** The doubled de Bruijn graph
`G_dbl(K)` has no circular unitig: no closed walk `x₀ → x₁ → ⋯ → x_m = x₀` with `m ≥ 1` through
`m` distinct vertices each of whose steps leaves a vertex of out-degree `1` and enters a vertex of
in-degree `1`. Such a walk is a non-branching path `[x₀, …, x_{m-1}]` of `G_dbl(K)`
(`CompactedDeBruijn.IsNonBranching`) that is circular (`CompactedDeBruijn.IsCircular`: the step
`x_{m-1} → x₀` also leaves a vertex of out-degree `1` and enters one of in-degree `1`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs; Theorem 2).
-/
def NoCircularUnitig (c : α → α) (K : Finset (List α)) : Prop :=
  ∀ p, IsNonBranching (doubled c K) p → ¬IsCircular (doubled c K) p

end Doubled

/-! ### The bidirected de Bruijn graph -/

section Bidirected

variable [LinearOrder α]

/-- **Canonical set of words.** A finite set `K` of words over a linearly ordered alphabet with a
complement `c` is canonical when each `x ∈ K` is the lexicographically smaller of `x` and its
reverse complement, `x ≤ rc c x`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings and Bidirected dBG). -/
def IsCanonical (c : α → α) (K : Finset (List α)) : Prop :=
  ∀ x ∈ K, x ≤ rc c x

/-- **Vertex sides of the bidirected de Bruijn graph.** For a finite set `K` of words, the
vertices of `G_bid(K)`, each labelled by itself, the vertex sides `(u, s)` with `u ∈ K` and
`s ∈ {0, 1}`, encoded as `BidirectedDeBruijn.Endpt`: a word with a strand bit, `false` for the
side `0` and `true` for the side `1`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Bidirected dBG). -/
def sides (K : Finset (List α)) : Finset (Endpt α) :=
  (K ×ˢ (Finset.univ : Finset Bool)).map toLex.toEmbedding

/-- **Oriented overlap of two vertex sides.** For vertex sides `p = (u₀, s₀)` and
`q = (u₁, s₁)`, the words `u₀` and `u₁` have an `(s₀, s₁)`-oriented overlap,
`suf(orient(u₀, 1 - s₀)) = pre(orient(u₁, s₁))`. Here `orient(x, 0) = x` and
`orient(x, 1) = rc c x` (`BidirectedDeBruijn.decode`), `1 - s` is the other side
(`BidirectedDeBruijn.toggle`), and `suf` and `pre` drop the first and the last letter
(`DeBruijn.kmerEdge`), giving the suffix and the prefix of length `k - 1` of a `k`-mer.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings). -/
def IsOverlap (c : α → α) (p q : Endpt α) : Prop :=
  (kmerEdge (decode c (toggle p))).2 = (kmerEdge (decode c q)).1

instance (c : α → α) : DecidableRel (IsOverlap c) := fun p q => by
  unfold IsOverlap
  infer_instance

/-- **Edges of the bidirected de Bruijn graph.** The node-centric bidirected de Bruijn graph
`G_bid(K)` of a set `K` of canonical `k`-mers is the overlap-closed labelled bidirected graph whose
vertices and labels are the words of `K`: its edges are the unordered pairs `{p, q}` (`Sym2`) of
vertex sides (`sides K`) with the oriented overlap `IsOverlap c p q`, one edge for each choice of
the two sides. An edge `{p, p}` is an inverted loop.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Bidirected dBG; Walks and unitigs in bidirected
graphs). -/
def edges (c : α → α) (K : Finset (List α)) : Finset (Sym2 (Endpt α)) :=
  ((sides K ×ˢ sides K).filter fun pq => IsOverlap c pq.1 pq.2).image fun pq => s(pq.1, pq.2)

/-- **Degree of a vertex side.** The number `d(p)` of edges of `G_bid(K)` incident to the vertex
side `p`, an inverted loop `{p, p}` contributing two.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def degree (c : α → α) (K : Finset (List α)) (p : Endpt α) : ℕ :=
  ((edges c K).filter (p ∈ ·)).card + ((edges c K).filter (· = s(p, p))).card

/-- **Lonely inverted loop.** The inverted loop `{p, p}` at the vertex side `p` is lonely: it is
the only edge of `G_bid(K)` incident to `p`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def IsLonelyLoop (c : α → α) (K : Finset (List α)) (p : Endpt α) : Prop :=
  (edges c K).filter (p ∈ ·) = {s(p, p)}

instance (c : α → α) (K : Finset (List α)) : DecidablePred (IsLonelyLoop c K) := fun p => by
  unfold IsLonelyLoop
  infer_instance

/-- **Walk of the bidirected de Bruijn graph.** A nonempty list
`t = [(u₀, s₀), …, (u_n, s_n)]` of vertex sides of `G_bid(K)` such that
`{(u_{i-1}, 1 - s_{i-1}), (u_i, s_i)}` is an edge for every `1 ≤ i ≤ n`: the walk enters `u_i` at
the side `s_i` and leaves it at the side `1 - s_i`. Its first endpoint side is `(u₀, s₀)` and its
last endpoint side is `(u_n, 1 - s_n)`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def IsBidWalk (c : α → α) (K : Finset (List α)) (t : List (Endpt α)) : Prop :=
  t ≠ [] ∧ (∀ p ∈ t, p ∈ sides K) ∧ t.IsChain fun p q => s(toggle p, q) ∈ edges c K

instance (c : α → α) (K : Finset (List α)) : DecidablePred (IsBidWalk c K) := fun t => by
  unfold IsBidWalk
  infer_instance

/-- **Unitig of the bidirected de Bruijn graph.** A walk `[(u₀, s₀), …, (u_n, s_n)]` of
`G_bid(K)` through pairwise distinct vertex sides with `d(u_i, 1 - s_i) = 1` for `0 ≤ i < n` and
`d(u_i, s_i) = 1` for `0 < i ≤ n`. The source requires instead that the walk is not a periodic
cycle; `nodup_of_isBidWalk` gives hypotheses under which the two notions agree.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def IsBidUnitig (c : α → α) (K : Finset (List α)) (t : List (Endpt α)) : Prop :=
  IsBidWalk c K t ∧ t.Nodup ∧ t.IsChain fun p q => degree c K (toggle p) = 1 ∧ degree c K q = 1

instance (c : α → α) (K : Finset (List α)) : DecidablePred (IsBidUnitig c K) := fun t => by
  unfold IsBidUnitig
  infer_instance

/-- **Maximal unitig of the bidirected de Bruijn graph.** A unitig `t` of `G_bid(K)` that no
vertex side extends: neither `p :: t` nor `t ++ [p]` is a unitig for any vertex side `p`.
Equivalently, `t` is not a proper subwalk of another unitig (`isMaximalBidUnitig_iff`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def IsMaximalBidUnitig (c : α → α) (K : Finset (List α)) (t : List (Endpt α)) : Prop :=
  IsBidUnitig c K t ∧ ∀ p ∈ sides K, ¬IsBidUnitig c K (p :: t) ∧ ¬IsBidUnitig c K (t ++ [p])

instance (c : α → α) (K : Finset (List α)) : DecidablePred (IsMaximalBidUnitig c K) :=
    fun t => by
  unfold IsMaximalBidUnitig
  infer_instance

/-- **Lonely inverted loop at the first endpoint side.** The first endpoint side `(u₀, s₀)` of
the walk `t` carries a lonely inverted loop of `G_bid(K)`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG). -/
def FirstLoop (c : α → α) (K : Finset (List α)) (t : List (Endpt α)) : Prop :=
  ∃ p ∈ t.head?, IsLonelyLoop c K p

instance (c : α → α) (K : Finset (List α)) : DecidablePred (FirstLoop c K) := fun t => by
  unfold FirstLoop
  infer_instance

/-- **Lonely inverted loop at the last endpoint side.** The last endpoint side `(u_n, 1 - s_n)`
of the walk `t` carries a lonely inverted loop of `G_bid(K)`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG). -/
def LastLoop (c : α → α) (K : Finset (List α)) (t : List (Endpt α)) : Prop :=
  ∃ p ∈ t.getLast?, IsLonelyLoop c K (toggle p)

instance (c : α → α) (K : Finset (List α)) : DecidablePred (LastLoop c K) := fun t => by
  unfold LastLoop
  infer_instance

/-- **Reverse of a bidirected walk.** The reverse
`rev(t) = [(u_n, 1 - s_n), …, (u₀, 1 - s₀)]` of `t = [(u₀, s₀), …, (u_n, s_n)]`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def rev (t : List (Endpt α)) : List (Endpt α) :=
  (t.map toggle).reverse

/-- **Spelling of a bidirected walk.** The string
`orient(u₀, s₀) ⊙ ⋯ ⊙ orient(u_n, s_n)` glued from the oriented labels along the walk
`[(u₀, s₀), …, (u_n, s_n)]`: `DeBruijn.spell` of the words `orient(u_i, s_i)`
(`BidirectedDeBruijn.decode`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
def bidSpell (c : α → α) (t : List (Endpt α)) : List α :=
  spell (t.map (decode c))

/-- **Walk map from the doubled to the bidirected graph.** The map `F_W` sending a list
`[x₀, …, x_n]` of words to `[signed c x₀, …, signed c x_n]`, each word replaced by its canonical
strand with a strand bit (`BidirectedDeBruijn.signed`). Under the hypotheses of `bijOn_signed`,
`signed c` is the source's bijection `F_V` from the vertices of `G_dbl(K)` onto the vertex sides
of `G_bid(K)`, sending `x` to the vertex side `(u, s)` with `orient(u, s) = x`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG). -/
def walkMap (c : α → α) (w : List (List α)) : List (Endpt α) :=
  w.map (signed c)

/-- **First half of a palindromic unitig.** The map `head` sending `w = [x₀, …, x_n]` to
`F_W([x₀, …, x_{m-1}])` with `m = ⌊(n + 1) / 2⌋`, the walk map of the first half of `w`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG). -/
def headMap (c : α → α) (w : List (List α)) : List (Endpt α) :=
  walkMap c (w.take (w.length / 2))

end Bidirected

/-! ### Reverse complements and mirror walks -/

section Words

variable {c : α → α}

private theorem rc_injective (hc : Function.Involutive c) : Function.Injective (rc c) :=
  fun x y h => by rw [← rc_rc hc x, h, rc_rc hc]

private theorem length_rc (w : List α) : (rc c w).length = w.length := by
  simp [rc]

private theorem rc_tail (w : List α) : (rc c w).tail = rc c w.dropLast := by
  rw [rc, List.tail_reverse, rc, List.map_dropLast]

private theorem rc_dropLast (w : List α) : (rc c w).dropLast = rc c w.tail := by
  rw [rc, List.dropLast_reverse, rc, List.map_tail]

-- The mirror `[x̄ₙ, …, x̄₀]` of a walk `[x₀, …, xₙ]` of the doubled graph.
private def mirror (c : α → α) (w : List (List α)) : List (List α) :=
  (w.map (rc c)).reverse

private theorem mirror_mirror (hc : Function.Involutive c) (w : List (List α)) :
    mirror c (mirror c w) = w := by
  simp [mirror, List.map_reverse, Function.comp_def, rc_rc hc]

private theorem length_mirror (w : List (List α)) : (mirror c w).length = w.length := by
  simp [mirror]

private theorem mirror_cons (a : List α) (w : List (List α)) :
    mirror c (a :: w) = mirror c w ++ [rc c a] := by
  simp [mirror]

private theorem mirror_append (u v : List (List α)) :
    mirror c (u ++ v) = mirror c v ++ mirror c u := by
  simp [mirror]

private theorem mirror_concat (w : List (List α)) (a : List α) :
    mirror c (w ++ [a]) = rc c a :: mirror c w := by
  simp [mirror]

private theorem mem_mirror (hc : Function.Involutive c) {w : List (List α)} {x : List α} :
    x ∈ mirror c w ↔ rc c x ∈ w := by
  simp only [mirror, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [rc_rc hc]
  · intro h
    exact ⟨_, h, rc_rc hc x⟩

private theorem isChain_mirror {R : List α → List α → Prop} {w : List (List α)} :
    (mirror c w).IsChain R ↔ w.IsChain fun x y => R (rc c y) (rc c x) := by
  rw [mirror, List.isChain_reverse, List.isChain_map]

private theorem getElem_mirror_eq {w : List (List α)} (h : mirror c w = w) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hij : i + j + 1 = w.length) :
    w[i] = rc c w[j] := by
  have e := List.getElem_of_eq h.symm hi
  simp only [mirror, List.getElem_reverse, List.getElem_map, List.length_map] at e
  rw [e]
  congr 2
  omega

-- No step `x → x̄` of a walk is a self-mirror edge.
private def MirrorFree (c : α → α) (w : List (List α)) : Prop :=
  w.IsChain fun x y => y ≠ rc c x

private theorem mirrorFree_mirror (hc : Function.Involutive c) {w : List (List α)} :
    MirrorFree c (mirror c w) ↔ MirrorFree c w := by
  unfold MirrorFree
  rw [isChain_mirror]
  apply List.IsChain.iff
  intro x y
  rw [rc_rc hc, ne_comm]

private theorem mirrorFree_cons {u : List α} {w : List (List α)} :
    MirrorFree c (u :: w) ↔ (∀ x ∈ w.head?, x ≠ rc c u) ∧ MirrorFree c w := by
  unfold MirrorFree
  cases w with
  | nil => simp
  | cons x w => simp [List.isChain_cons_cons]

private theorem mirrorFree_concat {u : List α} {w : List (List α)} :
    MirrorFree c (w ++ [u]) ↔ MirrorFree c w ∧ ∀ x ∈ w.getLast?, u ≠ rc c x := by
  unfold MirrorFree
  rw [List.isChain_append]
  simp

private theorem kmers_rc (k : ℕ) (s : List α) : kmers k (rc c s) = mirror c (kmers k s) := by
  apply List.ext_getElem
  · simp [kmers, mirror, length_rc]
  · intro i h1 h2
    have hi : i + k ≤ s.length := by
      simp only [kmers, length_rc, List.length_map, List.length_range] at h1
      omega
    have e1 : (kmers k (rc c s))[i] = ((rc c s).drop i).take k := by
      simp [kmers]
    have e2 : (mirror c (kmers k s))[i] = rc c ((s.drop (s.length - k - i)).take k) := by
      simp only [mirror, kmers, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      congr 3
      omega
    rw [e1, e2]
    apply List.ext_getElem
    · simp [rc]
      omega
    · intro j hj1 hj2
      have hj : j < k := by
        simp only [List.length_take, List.length_drop, length_rc] at hj1
        omega
      have hlen : (List.take k (List.drop (s.length - k - i) s)).length = k := by
        simp only [List.length_take, List.length_drop]
        omega
      simp only [rc, List.getElem_take, List.getElem_drop, List.getElem_reverse, List.getElem_map,
        List.length_map, hlen]
      congr 2
      omega

private theorem head?_mirror (w : List (List α)) :
    (mirror c w).head? = w.getLast?.map (rc c) := by
  simp [mirror, List.head?_reverse, List.getLast?_map]

private theorem getLast?_mirror (w : List (List α)) :
    (mirror c w).getLast? = w.head?.map (rc c) := by
  simp [mirror, List.getLast?_reverse, List.head?_map]

private theorem isChain_and {β : Type*} {R S : β → β → Prop} {l : List β} :
    l.IsChain (fun a b => R a b ∧ S a b) ↔ l.IsChain R ∧ l.IsChain S := by
  simp only [List.isChain_iff_getElem]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

end Words

/-! ### The doubled graph: mirror symmetry and unitigs -/

section DoubledLemmas

variable [DecidableEq α] {c : α → α} {K : Finset (List α)}

private theorem mem_doubled (hc : Function.Involutive c) {x : List α} :
    x ∈ doubled c K ↔ x ∈ K ∨ rc c x ∈ K := by
  simp only [doubled, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [rc_rc hc])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨rc c x, h, rc_rc hc x⟩

private theorem rc_mem_doubled (hc : Function.Involutive c) {x : List α} :
    rc c x ∈ doubled c K ↔ x ∈ doubled c K := by
  rw [mem_doubled hc, mem_doubled hc, rc_rc hc, or_comm]

private theorem length_of_mem_doubled {k : ℕ} (hK : ∀ x ∈ K, x.length = k) {x : List α}
    (hx : x ∈ doubled c K) : x.length = k := by
  simp only [doubled, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with h | ⟨y, hy, rfl⟩
  · exact hK x h
  · rw [length_rc]
    exact hK y hy

private theorem adj_rc (hc : Function.Involutive c) {u v : List α} :
    deBruijnAdj (doubled c K) (rc c v) (rc c u) ↔ deBruijnAdj (doubled c K) u v := by
  simp only [deBruijnAdj, kmerEdge, rc_mem_doubled hc, rc_tail, rc_dropLast]
  constructor
  · rintro ⟨hv, hu, h⟩
    exact ⟨hu, hv, (rc_injective hc h).symm⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨hv, hu, by rw [h]⟩

private theorem inDeg_rc (hc : Function.Involutive c) (u : List α) :
    inDeg (doubled c K) (rc c u) = outDeg (doubled c K) u := by
  unfold inDeg outDeg
  apply Finset.card_nbij' (rc c) (rc c)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
    refine ⟨(rc_mem_doubled hc).2 hy.1, ?_⟩
    rw [← adj_rc hc, rc_rc hc]
    exact hy.2
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
    refine ⟨(rc_mem_doubled hc).2 hy.1, ?_⟩
    rw [← adj_rc hc] at hy
    exact hy.2
  · intro y _
    exact rc_rc hc y
  · intro y _
    exact rc_rc hc y

private theorem outDeg_rc (hc : Function.Involutive c) (u : List α) :
    outDeg (doubled c K) (rc c u) = inDeg (doubled c K) u := by
  rw [← inDeg_rc hc, rc_rc hc]

private theorem forced_rc (hc : Function.Involutive c) {u v : List α} :
    Forced (doubled c K) (rc c v) (rc c u) ↔ Forced (doubled c K) u v := by
  unfold Forced
  rw [adj_rc hc, outDeg_rc hc, inDeg_rc hc]
  tauto

private theorem isNonBranching_mirror_of (hc : Function.Involutive c) {w : List (List α)}
    (h : IsNonBranching (doubled c K) w) : IsNonBranching (doubled c K) (mirror c w) := by
  refine ⟨?_, fun v hv => ?_, ?_, ?_⟩
  · simpa [mirror] using h.ne_nil
  · exact (rc_mem_doubled hc).1 (h.mem ((mem_mirror hc).1 hv))
  · exact List.nodup_reverse.2 ((List.nodup_map_iff (rc_injective hc)).2 h.nodup)
  · exact isChain_mirror.2 (h.2.2.2.imp fun x y hxy => (forced_rc hc).2 hxy)

private theorem isNonBranching_mirror (hc : Function.Involutive c) {w : List (List α)} :
    IsNonBranching (doubled c K) (mirror c w) ↔ IsNonBranching (doubled c K) w := by
  refine ⟨fun h => ?_, isNonBranching_mirror_of hc⟩
  simpa [mirror_mirror hc] using isNonBranching_mirror_of hc h

private theorem isUnitig_mirror (hc : Function.Involutive c) {w : List (List α)}
    (h : IsUnitig (doubled c K) w) : IsUnitig (doubled c K) (mirror c w) := by
  refine ⟨(isNonBranching_mirror hc).2 h.1, fun u hu => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have e := (isNonBranching_mirror hc).2 h'
    rw [mirror_cons, mirror_mirror hc] at e
    exact (h.2 (rc c u) ((rc_mem_doubled hc).2 hu)).2 e
  · have e := (isNonBranching_mirror hc).2 h'
    rw [mirror_concat, mirror_mirror hc] at e
    exact (h.2 (rc c u) ((rc_mem_doubled hc).2 hu)).1 e

end DoubledLemmas

/-! ### Vertex sides, edges and degrees of the bidirected graph -/

section SideLemmas

variable {c : α → α} {K : Finset (List α)}

/-- **Membership in the vertex sides.** A vertex side `p = (u, s)` is a vertex side of `G_bid(K)`
exactly when its word `u` lies in `K`, whatever its side `s`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Bidirected dBG). -/
theorem mem_sides {p : Endpt α} : p ∈ sides K ↔ (ofLex p).1 ∈ K := by
  constructor
  · intro h
    obtain ⟨⟨u, b⟩, hu, rfl⟩ := Finset.mem_map.1 h
    exact (Finset.mem_product.1 hu).1
  · intro h
    exact Finset.mem_map.2 ⟨ofLex p, Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, by simp⟩

private theorem toggle_toggle (p : Endpt α) : toggle (toggle p) = p := by
  simp [toggle]

private theorem toggle_injective : Function.Injective (toggle : Endpt α → Endpt α) :=
  fun p q h => by rw [← toggle_toggle p, h, toggle_toggle]

private theorem toggle_mem_sides {p : Endpt α} : toggle p ∈ sides K ↔ p ∈ sides K := by
  simp [mem_sides, toggle]

private theorem decode_toggle (hc : Function.Involutive c) (p : Endpt α) :
    decode c (toggle p) = rc c (decode c p) := by
  obtain ⟨⟨u, b⟩, rfl⟩ : ∃ q, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
  cases b <;> simp [decode, toggle, rc_rc hc]

private theorem rc_ne_self {k : ℕ} (hf : ∀ a, c a ≠ a) (hk : Odd k) {x : List α}
    (hx : x.length = k) : rc c x ≠ x := by
  obtain ⟨n, rfl⟩ := hk
  exact rc_ne_of_odd hf hx

end SideLemmas

section BidirectedLemmas

variable [LinearOrder α] {c : α → α} {K : Finset (List α)}

private theorem signed_injective (hc : Function.Involutive c) :
    Function.Injective (signed c : List α → Endpt α) :=
  fun x y h => by simpa [decode_signed hc] using congrArg (decode c) h

-- The standing hypotheses: an involutive complement without fixed letters, and a canonical set
-- of words of odd length `k`.
private structure Setup (c : α → α) (K : Finset (List α)) (k : ℕ) : Prop where
  inv : Function.Involutive c
  ne : ∀ a, c a ≠ a
  odd : Odd k
  len : ∀ x ∈ K, x.length = k
  can : IsCanonical c K

private theorem Setup.rc_ne {k : ℕ} (H : Setup c K k) {x : List α} (hx : x ∈ doubled c K) :
    rc c x ≠ x :=
  rc_ne_self H.ne H.odd (length_of_mem_doubled H.len hx)

private theorem Setup.signed_of_mem {k : ℕ} (H : Setup c K k) {x : List α} (hx : x ∈ K) :
    signed c x = toLex (x, false) := by
  rw [signed, ite_eq_left (H.can x hx)]

private theorem Setup.signed_rc_of_mem {k : ℕ} (H : Setup c K k) {x : List α} (hx : x ∈ K) :
    signed c (rc c x) = toLex (x, true) := by
  have hne : rc c x ≠ x := rc_ne_self H.ne H.odd (H.len x hx)
  have hlt : x < rc c x := lt_of_le_of_ne (H.can x hx) hne.symm
  rw [signed, rc_rc H.inv, ite_eq_right (not_le.mpr hlt)]

private theorem Setup.signed_mem_sides {k : ℕ} (H : Setup c K k) {x : List α} :
    signed c x ∈ sides K ↔ x ∈ doubled c K := by
  constructor
  · intro h
    rw [mem_sides] at h
    unfold signed at h
    split_ifs at h
    · exact (mem_doubled H.inv).2 (Or.inl (by simpa using h))
    · exact (mem_doubled H.inv).2 (Or.inr (by simpa using h))
  · intro h
    rcases (mem_doubled H.inv).1 h with h | h
    · rw [H.signed_of_mem h, mem_sides]
      simpa using h
    · have e := H.signed_rc_of_mem h
      rw [rc_rc H.inv] at e
      rw [e, mem_sides]
      simpa using h

private theorem Setup.decode_mem {k : ℕ} (H : Setup c K k) {p : Endpt α} (hp : p ∈ sides K) :
    decode c p ∈ doubled c K := by
  obtain ⟨⟨u, b⟩, rfl⟩ : ∃ q, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
  rw [mem_sides] at hp
  simp only [ofLex_toLex] at hp
  cases b
  · simpa [decode] using (mem_doubled H.inv).2 (Or.inl hp)
  · simpa [decode] using (mem_doubled H.inv).2 (Or.inr (by rwa [rc_rc H.inv]))

private theorem Setup.signed_decode {k : ℕ} (H : Setup c K k) {p : Endpt α} (hp : p ∈ sides K) :
    signed c (decode c p) = p := by
  obtain ⟨⟨u, b⟩, rfl⟩ : ∃ q, toLex q = p := ⟨ofLex p, toLex_ofLex p⟩
  rw [mem_sides] at hp
  simp only [ofLex_toLex] at hp
  cases b
  · simpa [decode] using H.signed_of_mem hp
  · simpa [decode] using H.signed_rc_of_mem hp

private theorem Setup.toggle_signed {k : ℕ} (H : Setup c K k) {x : List α}
    (hx : x ∈ doubled c K) : toggle (signed c x) = signed c (rc c x) := by
  rcases (mem_doubled H.inv).1 hx with h | h
  · rw [H.signed_of_mem h, H.signed_rc_of_mem h]
    simp [toggle]
  · have e := H.signed_rc_of_mem h
    rw [rc_rc H.inv] at e
    rw [e, H.signed_of_mem h]
    simp [toggle]

omit [LinearOrder α] in
private theorem isOverlap_comm (hc : Function.Involutive c) {p q : Endpt α} :
    IsOverlap c p q ↔ IsOverlap c q p := by
  unfold IsOverlap kmerEdge
  simp only [decode_toggle hc, rc_tail]
  constructor <;> intro h <;> rw [← h, rc_rc hc]

private theorem mk_mem_edges (hc : Function.Involutive c) {p q : Endpt α} :
    s(p, q) ∈ edges c K ↔ p ∈ sides K ∧ q ∈ sides K ∧ IsOverlap c p q := by
  simp only [edges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
    Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, (isOverlap_comm hc).1 hab⟩
  · rintro ⟨hp, hq, h⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, h⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem Setup.mk_edges {k : ℕ} (H : Setup c K k) (x y : List α) :
    s(toggle (signed c x), signed c y) ∈ edges c K ↔ deBruijnAdj (doubled c K) x y := by
  rw [mk_mem_edges H.inv, toggle_mem_sides, H.signed_mem_sides, H.signed_mem_sides]
  unfold IsOverlap deBruijnAdj
  rw [toggle_toggle, decode_signed H.inv, decode_signed H.inv]

private theorem Setup.loop_mem_edges {k : ℕ} (H : Setup c K k) {x : List α}
    (hx : x ∈ doubled c K) :
    s(signed c x, signed c x) ∈ edges c K ↔ deBruijnAdj (doubled c K) (rc c x) x := by
  have e : s(signed c x, signed c x) = s(toggle (signed c (rc c x)), signed c x) := by
    rw [H.toggle_signed ((rc_mem_doubled H.inv).2 hx), rc_rc H.inv]
  rw [e, H.mk_edges]

private theorem Setup.card_filter_mem {k : ℕ} (H : Setup c K k) (x : List α) :
    ((edges c K).filter (signed c x ∈ ·)).card = inDeg (doubled c K) x := by
  symm
  unfold inDeg
  apply Finset.card_bij (fun y _ => s(toggle (signed c y), signed c x))
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨(H.mk_edges y x).2 hy.2, Sym2.mem_mk_right _ _⟩
  · intro y₁ _ y₂ _ h
    exact signed_injective H.inv (toggle_injective (Sym2.congr_left.1 h))
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he, hxe⟩ := he
    obtain ⟨r, rfl⟩ : ∃ r, e = s(signed c x, r) := ⟨_, (Sym2.other_spec hxe).symm⟩
    have hr : toggle r ∈ sides K := toggle_mem_sides.2 ((mk_mem_edges H.inv).1 he).2.1
    have e1 : toggle (signed c (decode c (toggle r))) = r := by
      rw [H.signed_decode hr, toggle_toggle]
    refine ⟨decode c (toggle r), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨H.decode_mem hr, ?_⟩
      rw [← H.mk_edges, e1, Sym2.eq_swap]
      exact he
    · rw [e1, Sym2.eq_swap]

private theorem Setup.degree_signed {k : ℕ} (H : Setup c K k) {x : List α}
    (hx : x ∈ doubled c K) :
    degree c K (signed c x) =
      inDeg (doubled c K) x + if deBruijnAdj (doubled c K) (rc c x) x then 1 else 0 := by
  unfold degree
  rw [H.card_filter_mem x, Finset.filter_eq']
  simp only [H.loop_mem_edges hx]
  split_ifs <;> simp

private theorem Setup.degree_signed_eq_one {k : ℕ} (H : Setup c K k) {x : List α}
    (hx : x ∈ doubled c K) :
    degree c K (signed c x) = 1 ↔
      inDeg (doubled c K) x = 1 ∧ ¬deBruijnAdj (doubled c K) (rc c x) x := by
  rw [H.degree_signed hx]
  split_ifs with h
  · have : 0 < inDeg (doubled c K) x := Finset.card_pos.2 ⟨rc c x, Finset.mem_filter.2 ⟨h.1, h⟩⟩
    simp only [h, not_true_eq_false, and_false, iff_false]
    omega
  · simp [h]

private theorem Setup.isLonelyLoop_signed {k : ℕ} (H : Setup c K k) {x : List α}
    (hx : x ∈ doubled c K) :
    IsLonelyLoop c K (signed c x) ↔ Forced (doubled c K) (rc c x) x := by
  unfold IsLonelyLoop Forced
  rw [outDeg_rc H.inv]
  constructor
  · intro h
    have hmem : s(signed c x, signed c x) ∈ edges c K := by
      have h1 := Finset.mem_singleton_self (s(signed c x, signed c x))
      rw [← h] at h1
      exact (Finset.mem_filter.1 h1).1
    have hcard := congrArg Finset.card h
    rw [Finset.card_singleton, H.card_filter_mem x] at hcard
    exact ⟨(H.loop_mem_edges hx).1 hmem, hcard, hcard⟩
  · rintro ⟨hadj, -, hin⟩
    have hmem : s(signed c x, signed c x) ∈ (edges c K).filter (signed c x ∈ ·) :=
      Finset.mem_filter.2 ⟨(H.loop_mem_edges hx).2 hadj, Sym2.mem_mk_left _ _⟩
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 ((H.card_filter_mem x).trans hin)
    rw [he] at hmem ⊢
    rw [Finset.mem_singleton.1 hmem]

end BidirectedLemmas

/-! ### Unitigs of the doubled graph without circular unitigs -/

section NoCircular

variable [DecidableEq α] {c : α → α} {K : Finset (List α)}

/-- **Walks with unitig degrees repeat no vertex.** If the doubled de Bruijn graph `G_dbl(K)` has
no circular unitig, then every walk `[x₀, …, x_n]` of `G_dbl(K)` each of whose steps leaves a
vertex of out-degree `1` and enters a vertex of in-degree `1` has pairwise distinct vertices. So
no such walk is a periodic cycle: the unitigs of `G_dbl(K)` are its non-branching paths
(`CompactedDeBruijn.IsNonBranching`), and its maximal unitigs, those that are not a proper subwalk
of another unitig, are `CompactedDeBruijn.IsUnitig` (`CompactedDeBruijn.isUnitig_iff_maximal`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Supplemental Material, Lemma B.2. -/
theorem NoCircularUnitig.nodup_of_isChain (hnc : NoCircularUnitig c K) :
    ∀ W : List (List α), (∀ x ∈ W, x ∈ doubled c K) → W.IsChain (Forced (doubled c K)) →
      W.Nodup
  | [], _, _ => List.nodup_nil
  | a :: W, hmem, hch => by
    have hW := NoCircularUnitig.nodup_of_isChain hnc W
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hch.tail
    refine List.nodup_cons.2 ⟨fun ha => ?_, hW⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have ha₁ : a ∉ l₁ := fun h => (List.nodup_cons.1 (List.nodup_middle.1 hW)).1
      (List.mem_append_left _ h)
    have hch' : ((a :: l₁) ++ (a :: l₂)).IsChain (Forced (doubled c K)) := by
      simpa using hch
    have hp : IsNonBranching (doubled c K) (a :: l₁) :=
      ⟨List.cons_ne_nil _ _, fun x hx => hmem x (by simp at hx ⊢; tauto),
        List.nodup_cons.2 ⟨ha₁, hW.sublist (List.sublist_append_left _ _)⟩, hch'.left_of_append⟩
    refine hnc _ hp ⟨a, rfl, (a :: l₁).getLast (List.cons_ne_nil _ _), ?_, ?_⟩
    · exact List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
    · exact (List.isChain_append.1 hch').2.2 _
        (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) a rfl

private theorem NoCircularUnitig.isNonBranching (hnc : NoCircularUnitig c K)
    {W : List (List α)} (hne : W ≠ []) (hmem : ∀ x ∈ W, x ∈ doubled c K)
    (hch : W.IsChain (Forced (doubled c K))) : IsNonBranching (doubled c K) W :=
  ⟨hne, hmem, hnc.nodup_of_isChain W hmem hch, hch⟩

private theorem NoCircularUnitig.cons (hnc : NoCircularUnitig c K) {u : List α}
    {w : List (List α)} (hw : IsNonBranching (doubled c K) w)
    (h : ∀ x ∈ w.head?, Forced (doubled c K) u x) : IsNonBranching (doubled c K) (u :: w) := by
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hw.ne_nil
  have hx := h x rfl
  refine hnc.isNonBranching (List.cons_ne_nil _ _) ?_ (List.isChain_cons_cons.2 ⟨hx, hw.2.2.2⟩)
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx.1.1
  · exact hw.mem hy

private theorem NoCircularUnitig.concat (hnc : NoCircularUnitig c K) {u : List α}
    {w : List (List α)} (hw : IsNonBranching (doubled c K) w)
    (h : ∀ x ∈ w.getLast?, Forced (doubled c K) x u) :
    IsNonBranching (doubled c K) (w ++ [u]) := by
  have hl := List.getLast?_eq_some_getLast hw.ne_nil
  refine hnc.isNonBranching (by simp) ?_ (hw.2.2.2.append (List.isChain_singleton u) ?_)
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hw.mem hy
    · rw [List.mem_singleton.1 hy]
      exact (h _ hl).1.2.1
  · intro x hx y hy
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]
    exact h x hx

private theorem forced_of_cons {u : List α} {w : List (List α)}
    (h : IsNonBranching K (u :: w)) : ∀ x ∈ w.head?, Forced K u x := by
  intro x hx
  cases w with
  | nil => simp at hx
  | cons y w =>
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    rw [← hx]
    exact (List.isChain_cons_cons.1 h.2.2.2).1

private theorem forced_of_concat {u : List α} {w : List (List α)}
    (h : IsNonBranching K (w ++ [u])) : ∀ x ∈ w.getLast?, Forced K x u :=
  fun x hx => (List.isChain_append.1 h.2.2.2).2.2 x hx u rfl

private theorem NoCircularUnitig.eq_of_mem (hnc : NoCircularUnitig c K) {p q : List (List α)}
    (hp : IsUnitig (doubled c K) p) (hq : IsUnitig (doubled c K) q) {v : List α} (hvp : v ∈ p)
    (hvq : v ∈ q) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvp
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hvq
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd (hp.isCircular_of_lt hq hi hj hji.symm h) (hnc p hp.1)
  · have h0 := hp.1.getElem_sub hq.1 hi hj hji.symm i le_rfl le_rfl
    simp only [Nat.sub_self] at h0
    exact hp.eq_of_head hq (by omega) (by omega) h0
  · exact absurd (hq.isCircular_of_lt hp hj hi hji h) (hnc q hq.1)

private theorem NoCircularUnitig.append_mirror (hc : Function.Involutive c)
    (hnc : NoCircularUnitig c K) {w : List (List α)} (hw : IsNonBranching (doubled c K) w)
    (h : ∀ x ∈ w.getLast?, Forced (doubled c K) x (rc c x)) :
    IsNonBranching (doubled c K) (w ++ mirror c w) := by
  refine hnc.isNonBranching (by simp [hw.ne_nil]) ?_ ?_
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hw.mem hy
    · exact (rc_mem_doubled hc).1 (hw.mem ((mem_mirror hc).1 hy))
  · refine hw.2.2.2.append ((isNonBranching_mirror hc).2 hw).2.2.2 ?_
    intro a ha b hb
    rw [head?_mirror, ha, Option.map_some, Option.mem_def, Option.some.injEq] at hb
    rw [← hb]
    exact h a ha

end NoCircular

/-! ### Transport between the doubled and the bidirected graph -/

section Transport

variable [LinearOrder α] {c : α → α} {K : Finset (List α)} {k : ℕ}

private theorem Setup.isBidWalk_walkMap (H : Setup c K k) {w : List (List α)} :
    IsBidWalk c K (walkMap c w) ↔ IsWalk (doubled c K) w := by
  unfold IsBidWalk IsWalk walkMap
  simp only [ne_eq, List.map_eq_nil_iff, List.forall_mem_map, H.signed_mem_sides,
    List.isChain_map, H.mk_edges]

private theorem Setup.walkMap_map_decode (H : Setup c K k) {t : List (Endpt α)}
    (ht : ∀ p ∈ t, p ∈ sides K) : walkMap c (t.map (decode c)) = t := by
  unfold walkMap
  rw [List.map_map]
  conv_rhs => rw [← List.map_id t]
  exact List.map_congr_left fun p hp => H.signed_decode (ht p hp)

private theorem Setup.mem_map_decode (H : Setup c K k) {t : List (Endpt α)}
    (ht : ∀ p ∈ t, p ∈ sides K) : ∀ x ∈ t.map (decode c), x ∈ doubled c K := by
  simp only [List.forall_mem_map]
  exact fun p hp => H.decode_mem (ht p hp)

private theorem walkMap_injective (hc : Function.Involutive c) :
    Function.Injective (walkMap c : List (List α) → List (Endpt α)) :=
  List.map_injective_iff.2 (signed_injective hc)

private theorem Setup.step_iff (H : Setup c K k) {x y : List α} (hx : x ∈ doubled c K)
    (hy : y ∈ doubled c K) :
    (deBruijnAdj (doubled c K) x y ∧
        (degree c K (toggle (signed c x)) = 1 ∧ degree c K (signed c y) = 1)) ↔
      (Forced (doubled c K) x y ∧ y ≠ rc c x) := by
  rw [H.toggle_signed hx, H.degree_signed_eq_one ((rc_mem_doubled H.inv).2 hx),
    H.degree_signed_eq_one hy, inDeg_rc H.inv, rc_rc H.inv]
  constructor
  · rintro ⟨hadj, ⟨hout, hn1⟩, hin, -⟩
    exact ⟨⟨hadj, hout, hin⟩, fun h => hn1 (by rw [← h]; exact hadj)⟩
  · rintro ⟨hF, hne⟩
    refine ⟨hF.1, ⟨hF.2.1, fun h => hne (eq_of_forced_of_adj hF h).symm⟩, hF.2.2,
      fun h => hne ?_⟩
    rw [← eq_of_forced_of_adj' hF h, rc_rc H.inv]

private theorem Setup.isBidUnitig_walkMap (H : Setup c K k) {w : List (List α)} :
    IsBidUnitig c K (walkMap c w) ↔ IsNonBranching (doubled c K) w ∧ MirrorFree c w := by
  unfold IsBidUnitig
  rw [H.isBidWalk_walkMap]
  unfold IsWalk IsNonBranching MirrorFree walkMap
  rw [List.nodup_map_iff (signed_injective H.inv), List.isChain_map]
  constructor
  · rintro ⟨⟨hne, hmem, hadj⟩, hnd, hdeg⟩
    have h2 : w.IsChain fun a b => Forced (doubled c K) a b ∧ b ≠ rc c a :=
      (isChain_and.2 ⟨hadj, hdeg⟩).imp_of_mem_imp fun a b ha hb h =>
        (H.step_iff (hmem a ha) (hmem b hb)).1 h
    exact ⟨⟨hne, hmem, hnd, (isChain_and.1 h2).1⟩, (isChain_and.1 h2).2⟩
  · rintro ⟨⟨hne, hmem, hnd, hF⟩, hmf⟩
    have h2 : w.IsChain fun a b => deBruijnAdj (doubled c K) a b ∧
        (degree c K (toggle (signed c a)) = 1 ∧ degree c K (signed c b) = 1) :=
      (isChain_and.2 ⟨hF, hmf⟩).imp_of_mem_imp fun a b ha hb h =>
        (H.step_iff (hmem a ha) (hmem b hb)).2 h
    exact ⟨⟨hne, hmem, (isChain_and.1 h2).1⟩, hnd, (isChain_and.1 h2).2⟩

private theorem Setup.isMaximalBidUnitig_walkMap (H : Setup c K k) {w : List (List α)} :
    IsMaximalBidUnitig c K (walkMap c w) ↔
      (IsNonBranching (doubled c K) w ∧ MirrorFree c w) ∧ ∀ u ∈ doubled c K,
        ¬(IsNonBranching (doubled c K) (u :: w) ∧ MirrorFree c (u :: w)) ∧
        ¬(IsNonBranching (doubled c K) (w ++ [u]) ∧ MirrorFree c (w ++ [u])) := by
  unfold IsMaximalBidUnitig
  rw [H.isBidUnitig_walkMap]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h p hp => ?_⟩
  · have e := h (signed c u) (H.signed_mem_sides.2 hu)
    rwa [show signed c u :: walkMap c w = walkMap c (u :: w) from rfl,
      show walkMap c w ++ [signed c u] = walkMap c (w ++ [u]) by simp [walkMap],
      H.isBidUnitig_walkMap, H.isBidUnitig_walkMap] at e
  · have e := h (decode c p) (H.decode_mem hp)
    rw [← H.isBidUnitig_walkMap, ← H.isBidUnitig_walkMap] at e
    simpa [walkMap, H.signed_decode hp] using e

private theorem Setup.firstLoop_walkMap (H : Setup c K k) {w : List (List α)}
    (hw : ∀ x ∈ w, x ∈ doubled c K) :
    FirstLoop c K (walkMap c w) ↔ ∃ x ∈ w.head?, Forced (doubled c K) (rc c x) x := by
  cases w with
  | nil => simp [FirstLoop, walkMap]
  | cons x w =>
    simp only [FirstLoop, walkMap, List.map_cons, List.head?_cons, Option.mem_def,
      Option.some.injEq, exists_eq_left']
    exact H.isLonelyLoop_signed (hw x (by simp))

private theorem Setup.lastLoop_walkMap (H : Setup c K k) {w : List (List α)}
    (hw : ∀ x ∈ w, x ∈ doubled c K) :
    LastLoop c K (walkMap c w) ↔ ∃ x ∈ w.getLast?, Forced (doubled c K) x (rc c x) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨l, x, rfl⟩
  · simp [LastLoop, walkMap]
  · have hx : x ∈ doubled c K := hw x (by simp)
    rw [List.concat_eq_append]
    simp only [LastLoop, walkMap, List.map_append, List.map_cons, List.map_nil,
      List.getLast?_concat, Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [H.toggle_signed hx, H.isLonelyLoop_signed ((rc_mem_doubled H.inv).2 hx), rc_rc H.inv]

private theorem Setup.spell_eq_rc_iff (H : Setup c K k) {w : List (List α)}
    (hw : IsNonBranching (doubled c K) w) : spell w = rc c (spell w) ↔ mirror c w = w := by
  have hk1 : 1 ≤ k := H.odd.pos
  have hlen : ∀ x ∈ w, x.length = k := fun x hx => length_of_mem_doubled H.len (hw.mem hx)
  obtain ⟨hks, hls⟩ := kmers_spell_of_isChain k hk1 w hw.ne_nil hlen
    (hw.2.2.2.imp fun _ _ h => h.1.2.2)
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.ne_nil
  constructor
  · intro h
    calc mirror c w = mirror c (kmers k (spell w)) := by rw [hks]
      _ = kmers k (rc c (spell w)) := (kmers_rc k _).symm
      _ = kmers k (spell w) := by rw [← h]
      _ = w := hks
  · intro h
    have e2 := Cslib.Bioinformatics.Assembly.DeBruijn.spell_kmers (k + 1) (by omega)
      (rc c (spell w)) (by rw [length_rc]; omega)
    simp only [Nat.add_sub_cancel] at e2
    rw [kmers_rc, hks, h] at e2
    exact e2

private theorem Setup.mirror_eq_of_not_mirrorFree (H : Setup c K k) (hnc : NoCircularUnitig c K)
    {w : List (List α)} (hw : IsUnitig (doubled c K) w) (h : ¬MirrorFree c w) :
    mirror c w = w := by
  unfold MirrorFree at h
  rw [List.isChain_iff_getElem] at h
  simp only [not_forall, not_not] at h
  obtain ⟨i, hi, he⟩ := h
  refine hnc.eq_of_mem (isUnitig_mirror H.inv hw) hw (v := w[i]) ((mem_mirror H.inv).2 ?_)
    (List.getElem_mem _)
  rw [← he]
  exact List.getElem_mem _

private theorem Setup.even_length (H : Setup c K k) {w : List (List α)}
    (hw : ∀ x ∈ w, x ∈ doubled c K) (h : mirror c w = w) : ∃ m, w.length = m + m := by
  rcases Nat.even_or_odd w.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m, hm⟩
  · exfalso
    have e := getElem_mirror_eq h (i := m) (j := m) (by omega) (by omega) (by omega)
    exact H.rc_ne (hw _ (List.getElem_mem _)) e.symm

private theorem Setup.not_mirrorFree_of_mirror_eq (H : Setup c K k) {w : List (List α)}
    (hw : ∀ x ∈ w, x ∈ doubled c K) (hne : w ≠ []) (h : mirror c w = w) : ¬MirrorFree c w := by
  intro hmf
  obtain ⟨m, hm⟩ := H.even_length hw h
  have hpos := List.length_pos_of_ne_nil hne
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e := getElem_mirror_eq h (i := m' + 1) (j := m') (by omega) (by omega) (by omega)
  exact (List.isChain_iff_getElem.1 hmf) m' (by omega) e

private theorem Setup.half (H : Setup c K k) {w : List (List α)}
    (hw : IsNonBranching (doubled c K) w) (h : mirror c w = w) :
    ∃ m, w.length = 2 * m ∧ 0 < m ∧ w = w.take m ++ mirror c (w.take m) ∧
      MirrorFree c (w.take m) ∧ ∀ x ∈ (w.take m).getLast?, Forced (doubled c K) x (rc c x) := by
  have hmem : ∀ x ∈ w, x ∈ doubled c K := fun x hx => hw.mem hx
  obtain ⟨m, hm⟩ := H.even_length hmem h
  have hpos := List.length_pos_of_ne_nil hw.ne_nil
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨m' + 1, by omega, by omega, ?_, ?_, ?_⟩
  · have e := List.take_append_drop (m' + 1) w
    have e2 : mirror c (w.drop (m' + 1)) ++ mirror c (w.take (m' + 1)) =
        w.take (m' + 1) ++ w.drop (m' + 1) := by
      rw [← mirror_append, e, h]
    have hl : (mirror c (w.drop (m' + 1))).length = (w.take (m' + 1)).length := by
      simp [length_mirror]
      omega
    obtain ⟨-, e3⟩ := List.append_inj e2 hl
    rw [e3, e]
  · unfold MirrorFree
    rw [List.isChain_iff_getElem]
    intro i hi he
    simp only [List.length_take] at hi
    simp only [List.getElem_take] at he
    have e := getElem_mirror_eq h (i := w.length - 1 - i) (j := i) (by omega) (by omega)
      (by omega)
    have hinj := (List.Nodup.getElem_inj_iff hw.nodup).1 (he.trans e.symm)
    omega
  · intro x hx
    have hx' : x = w[m'] := by
      rw [List.getLast?_eq_getElem?] at hx
      simp only [List.length_take, List.getElem?_take] at hx
      rw [show min (m' + 1) w.length - 1 = m' by omega, ite_eq_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.mem_def, Option.some.injEq] at hx
      exact hx.symm
    have e := getElem_mirror_eq h (i := m' + 1) (j := m') (by omega) (by omega) (by omega)
    rw [hx', ← e]
    exact hw.forced m' (by omega)

end Transport

/-! ### Reversal, maximality and the walk correspondence -/

section Results

variable [LinearOrder α] {c : α → α} {K : Finset (List α)}

omit [LinearOrder α] in
private theorem rev_rev (t : List (Endpt α)) : rev (rev t) = t := by
  simp [rev, List.map_reverse, Function.comp_def, toggle_toggle]

omit [LinearOrder α] in
private theorem rev_cons (p : Endpt α) (t : List (Endpt α)) :
    rev (p :: t) = rev t ++ [toggle p] := by
  simp [rev]

omit [LinearOrder α] in
private theorem rev_concat (t : List (Endpt α)) (p : Endpt α) :
    rev (t ++ [p]) = toggle p :: rev t := by
  simp [rev]

omit [LinearOrder α] in
private theorem isChain_rev {R : Endpt α → Endpt α → Prop} {t : List (Endpt α)} :
    (rev t).IsChain R ↔ t.IsChain fun p q => R (toggle q) (toggle p) := by
  rw [rev, List.isChain_reverse, List.isChain_map]

private theorem isBidUnitig_rev_of {t : List (Endpt α)} (h : IsBidUnitig c K t) :
    IsBidUnitig c K (rev t) := by
  obtain ⟨⟨hne, hs, hch⟩, hnd, hdeg⟩ := h
  refine ⟨⟨by simpa [rev] using hne, fun p hp => ?_, ?_⟩, ?_, ?_⟩
  · simp only [rev, List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact toggle_mem_sides.2 (hs q hq)
  · rw [isChain_rev]
    exact hch.imp fun p q h => by rw [toggle_toggle, Sym2.eq_swap]; exact h
  · exact List.nodup_reverse.2 ((List.nodup_map_iff toggle_injective).2 hnd)
  · rw [isChain_rev]
    exact hdeg.imp fun p q h => by rw [toggle_toggle]; exact ⟨h.2, h.1⟩

private theorem isBidUnitig_rev {t : List (Endpt α)} :
    IsBidUnitig c K (rev t) ↔ IsBidUnitig c K t :=
  ⟨fun h => by simpa [rev_rev] using isBidUnitig_rev_of h, isBidUnitig_rev_of⟩

private theorem isMaximalBidUnitig_rev_of {t : List (Endpt α)} (h : IsMaximalBidUnitig c K t) :
    IsMaximalBidUnitig c K (rev t) := by
  refine ⟨isBidUnitig_rev.2 h.1, fun p hp => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · rw [← toggle_toggle p, ← rev_concat, isBidUnitig_rev] at h'
    exact (h.2 (toggle p) (toggle_mem_sides.2 hp)).2 h'
  · rw [← toggle_toggle p, ← rev_cons, isBidUnitig_rev] at h'
    exact (h.2 (toggle p) (toggle_mem_sides.2 hp)).1 h'

private theorem isMaximalBidUnitig_rev {t : List (Endpt α)} :
    IsMaximalBidUnitig c K (rev t) ↔ IsMaximalBidUnitig c K t :=
  ⟨fun h => by simpa [rev_rev] using isMaximalBidUnitig_rev_of h, isMaximalBidUnitig_rev_of⟩

private theorem firstLoop_rev {t : List (Endpt α)} : FirstLoop c K (rev t) ↔ LastLoop c K t := by
  unfold FirstLoop LastLoop
  rw [rev, List.head?_reverse, List.getLast?_map]
  cases t.getLast? with
  | none => constructor <;> rintro ⟨p, hp, -⟩ <;> simp at hp
  | some q => simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']

private theorem lastLoop_rev {t : List (Endpt α)} : LastLoop c K (rev t) ↔ FirstLoop c K t := by
  unfold FirstLoop LastLoop
  rw [rev, List.getLast?_reverse, List.head?_map]
  cases t.head? with
  | none => constructor <;> rintro ⟨p, hp, -⟩ <;> simp at hp
  | some q =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [toggle_toggle]

private theorem exists_extend {β : Type*} {t t' : List β} (h : t <:+: t') (hne : t' ≠ t) :
    (∃ a, a :: t <:+: t') ∨ ∃ a, t ++ [a] <:+: t' := by
  obtain ⟨s, r, rfl⟩ := h
  rcases List.eq_nil_or_concat s with rfl | ⟨s', a, rfl⟩
  · cases r with
    | nil => simp at hne
    | cons a r => exact Or.inr ⟨a, [], r, by simp⟩
  · exact Or.inl ⟨a, s', r, by simp⟩

private theorem IsBidUnitig.infix {t t' : List (Endpt α)} (h : IsBidUnitig c K t')
    (hi : t <:+: t') (hne : t ≠ []) : IsBidUnitig c K t :=
  ⟨⟨hne, fun p hp => h.1.2.1 p (hi.subset hp), h.1.2.2.infix hi⟩, h.2.1.sublist hi.sublist,
    h.2.2.infix hi⟩

/-- **Maximal bidirected unitigs are not proper subwalks of unitigs.** A unitig of the
bidirected de Bruijn graph `G_bid(K)` admits no extension by one vertex side at either end
(`IsMaximalBidUnitig`) if and only if it is not a proper subwalk of another unitig: every unitig
of which it is a contiguous subwalk is equal to it.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs). -/
theorem isMaximalBidUnitig_iff {t : List (Endpt α)} :
    IsMaximalBidUnitig c K t ↔
      IsBidUnitig c K t ∧ ∀ t', IsBidUnitig c K t' → t <:+: t' → t' = t := by
  refine ⟨fun h => ⟨h.1, fun t' ht' hi => ?_⟩,
    fun h => ⟨h.1, fun p _ => ⟨fun h' => ?_, fun h' => ?_⟩⟩⟩
  · by_contra hne
    rcases exists_extend hi hne with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (h.2 a (ht'.1.2.1 a (ha.subset (by simp)))).1 (ht'.infix ha (by simp))
    · exact (h.2 a (ht'.1.2.1 a (ha.subset (by simp)))).2 (ht'.infix ha (by simp))
  · have e := h.2 _ h' (List.suffix_cons p t).isInfix
    exact absurd (congrArg List.length e) (by simp)
  · have e := h.2 _ h' (List.prefix_append t [p]).isInfix
    exact absurd (congrArg List.length e) (by simp)

/-- **Doubled vertices and bidirected vertex sides correspond.** For a canonical set `K` of
`k`-mers with `k` odd over an alphabet with an involutive complement `c` that fixes no letter, the
map `F_V = signed c`, sending a `k`-mer `x` to the vertex side `(u, s)` with `orient(u, s) = x`,
is a bijection from the vertices `K ∪ K̄` of the doubled de Bruijn graph `G_dbl(K)` onto the
vertex sides of the bidirected de Bruijn graph `G_bid(K)`; its inverse is `orient`
(`BidirectedDeBruijn.decode`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG)
and Supplemental Material, Lemma B.10. -/
theorem bijOn_signed (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {k : ℕ} (hk : Odd k)
    (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K) :
    Set.BijOn (signed c) (doubled c K : Set (List α)) (sides K : Set (Endpt α)) := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  exact ⟨fun x hx => H.signed_mem_sides.2 hx, (signed_injective hc).injOn,
    fun p hp => ⟨decode c p, H.decode_mem hp, H.signed_decode hp⟩⟩

/-- **Doubled edges and bidirected edges correspond.** For a canonical set `K` of `k`-mers with
`k` odd over an alphabet with an involutive complement that fixes no letter, `x → y` is an edge
of the doubled de Bruijn graph `G_dbl(K)` if and only if
`F_E(x, y) = {(u, 1 - s), (u', s')}` is an edge of the bidirected de Bruijn graph `G_bid(K)`,
where `(u, s) = F_V(x)` and `(u', s') = F_V(y)`. The mirror edge `ȳ → x̄` gives the same
bidirected edge.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG)
and Supplemental Material, Lemma B.11. -/
theorem mk_mem_edges_iff (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {k : ℕ} (hk : Odd k)
    (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K) (x y : List α) :
    (s(toggle (signed c x), signed c y) ∈ edges c K ↔ deBruijnAdj (doubled c K) x y) ∧
      (x ∈ doubled c K → y ∈ doubled c K →
        s(toggle (signed c (rc c y)), signed c (rc c x)) = s(toggle (signed c x), signed c y)) := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  refine ⟨H.mk_edges x y, fun hx hy => ?_⟩
  rw [H.toggle_signed ((rc_mem_doubled hc).2 hy), rc_rc hc, ← H.toggle_signed hx, Sym2.eq_swap]

/-- **Spelling of the walk map.** For an involutive complement `c`, the bidirected walk `F_W(w)`
spells the same string as the list of words `w`, since `orient(signed c x) = x` for every word `x`
(`BidirectedDeBruijn.decode_signed`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG)
and Supplemental Material, Lemma B.12. -/
theorem bidSpell_walkMap (hc : Function.Involutive c) (w : List (List α)) :
    bidSpell c (walkMap c w) = spell w := by
  simp [bidSpell, walkMap, List.map_map, Function.comp_def, decode_signed hc]

/-- **Doubled walks and bidirected walks correspond.** For a canonical set `K` of `k`-mers with
`k` odd over an alphabet with an involutive complement that fixes no letter, the walk map `F_W` is
a bijection from the walks of the doubled de Bruijn graph `G_dbl(K)` onto the walks of the
bidirected de Bruijn graph `G_bid(K)`, and it preserves spellings (`bidSpell_walkMap`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG)
and Supplemental Material, Lemma B.12. -/
theorem bijOn_walkMap (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {k : ℕ} (hk : Odd k)
    (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K) :
    Set.BijOn (walkMap c) {w | IsWalk (doubled c K) w} {t | IsBidWalk c K t} := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  refine ⟨fun w hw => H.isBidWalk_walkMap.2 hw, (walkMap_injective hc).injOn, fun t ht => ?_⟩
  have hs : ∀ p ∈ t, p ∈ sides K := ht.2.1
  refine ⟨t.map (decode c), ?_, H.walkMap_map_decode hs⟩
  rw [Set.mem_ofPred_eq, ← H.isBidWalk_walkMap, H.walkMap_map_decode hs]
  exact ht

/-- **Bidirected walks with unitig degrees repeat no vertex side.** For a canonical set `K` of
`k`-mers with `k` odd over an alphabet with an involutive complement that fixes no letter, if the
doubled de Bruijn graph `G_dbl(K)` has no circular unitig, then every walk
`[(u₀, s₀), …, (u_n, s_n)]` of the bidirected de Bruijn graph `G_bid(K)` with
`d(u_i, 1 - s_i) = 1` for `i < n` and `d(u_i, s_i) = 1` for `0 < i` has pairwise distinct vertex
sides. So no such walk is a periodic cycle, and the unitigs of `G_bid(K)` are `IsBidUnitig`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs; The
relationship between the doubled dBG and the bidirected dBG) and Supplemental Material, Lemmas B.2
and B.14. -/
theorem nodup_of_isBidWalk (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a) {k : ℕ}
    (hk : Odd k) (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K)
    (hnc : NoCircularUnitig c K) {t : List (Endpt α)} (ht : IsBidWalk c K t)
    (hdeg : t.IsChain fun p q => degree c K (toggle p) = 1 ∧ degree c K q = 1) : t.Nodup := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  have hs : ∀ p ∈ t, p ∈ sides K := ht.2.1
  have hmem := H.mem_map_decode hs
  rw [← H.walkMap_map_decode hs] at ht hdeg ⊢
  rw [H.isBidWalk_walkMap] at ht
  unfold walkMap at hdeg ⊢
  rw [List.isChain_map] at hdeg
  have hF : (t.map (decode c)).IsChain (Forced (doubled c K)) :=
    (isChain_and.2 ⟨ht.2.2, hdeg⟩).imp_of_mem_imp fun a b ha hb h =>
      ((H.step_iff (hmem a ha) (hmem b hb)).1 h).1
  exact (List.nodup_map_iff (signed_injective hc)).2 (hnc.nodup_of_isChain _ hmem hF)

end Results

/-! ### Maximal unitigs of the doubled and the bidirected graph -/

section Main

variable [LinearOrder α] {c : α → α} {K : Finset (List α)} {k : ℕ}

private theorem Setup.not_first_and_last (H : Setup c K k) (hnc : NoCircularUnitig c K)
    {t : List (Endpt α)} (ht : IsMaximalBidUnitig c K t) :
    ¬(FirstLoop c K t ∧ LastLoop c K t) := by
  have hs : ∀ p ∈ t, p ∈ sides K := ht.1.1.2.1
  have hmem := H.mem_map_decode hs
  rw [← H.walkMap_map_decode hs] at ht ⊢
  rintro ⟨h1, h2⟩
  rw [H.firstLoop_walkMap hmem] at h1
  rw [H.lastLoop_walkMap hmem] at h2
  obtain ⟨⟨hnb, -⟩, -⟩ := H.isMaximalBidUnitig_walkMap.1 ht
  obtain ⟨x, hx, hFx⟩ := h1
  have hnbp := hnc.append_mirror H.inv hnb fun y hy => by
    obtain ⟨z, hz, hFz⟩ := h2
    rw [Option.mem_unique hy hz]
    exact hFz
  refine hnc _ hnbp ⟨x, ?_, rc c x, ?_, hFx⟩
  · rw [List.head?_append_of_ne_nil _ hnb.ne_nil]
    exact hx
  · rw [List.getLast?_append_of_ne_nil _ (by simpa [mirror] using hnb.ne_nil), getLast?_mirror,
      Option.mem_def.1 hx, Option.map_some]
    rfl

private theorem Setup.mapsTo_nonPal (H : Setup c K k) (hnc : NoCircularUnitig c K)
    {w : List (List α)} (hw : IsUnitig (doubled c K) w) (hpal : spell w ≠ rc c (spell w)) :
    IsMaximalBidUnitig c K (walkMap c w) ∧ ¬FirstLoop c K (walkMap c w) ∧
      ¬LastLoop c K (walkMap c w) := by
  have hmem : ∀ x ∈ w, x ∈ doubled c K := fun x hx => hw.1.mem hx
  have hmf : MirrorFree c w := by
    by_contra h
    exact hpal ((H.spell_eq_rc_iff hw.1).2 (H.mirror_eq_of_not_mirrorFree hnc hw h))
  refine ⟨H.isMaximalBidUnitig_walkMap.2 ⟨⟨hw.1, hmf⟩, fun u hu =>
    ⟨fun h => (hw.2 u hu).1 h.1, fun h => (hw.2 u hu).2 h.1⟩⟩, ?_, ?_⟩
  · rw [H.firstLoop_walkMap hmem]
    rintro ⟨x, hx, hF⟩
    exact (hw.2 (rc c x) hF.1.1).1 (hnc.cons hw.1 fun y hy => by
      rw [Option.mem_unique hy hx]
      exact hF)
  · rw [H.lastLoop_walkMap hmem]
    rintro ⟨x, hx, hF⟩
    exact (hw.2 (rc c x) hF.1.2.1).2 (hnc.concat hw.1 fun y hy => by
      rw [Option.mem_unique hy hx]
      exact hF)

private theorem Setup.surj_nonPal (H : Setup c K k)
    {w : List (List α)} (hmem : ∀ x ∈ w, x ∈ doubled c K)
    (hmax : IsMaximalBidUnitig c K (walkMap c w)) (h1 : ¬FirstLoop c K (walkMap c w))
    (h2 : ¬LastLoop c K (walkMap c w)) :
    IsUnitig (doubled c K) w ∧ spell w ≠ rc c (spell w) := by
  obtain ⟨⟨hnb, hmf⟩, hext⟩ := H.isMaximalBidUnitig_walkMap.1 hmax
  rw [H.firstLoop_walkMap hmem] at h1
  rw [H.lastLoop_walkMap hmem] at h2
  refine ⟨⟨hnb, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩, fun hp => ?_⟩
  · obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hnb.ne_nil
    have hFx := forced_of_cons h x rfl
    by_cases hux : u = rc c x
    · exact h1 ⟨x, rfl, hux ▸ hFx⟩
    · refine (hext u hu).1 ⟨h, mirrorFree_cons.2 ⟨fun y hy => ?_, hmf⟩⟩
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]
      intro hxu
      exact hux (by rw [hxu, rc_rc H.inv])
  · obtain ⟨x, hx⟩ : ∃ x, w.getLast? = some x :=
      ⟨_, List.getLast?_eq_some_getLast hnb.ne_nil⟩
    have hFx := forced_of_concat h x hx
    by_cases hux : u = rc c x
    · exact h2 ⟨x, hx, hux ▸ hFx⟩
    · refine (hext u hu).2 ⟨h, mirrorFree_concat.2 ⟨hmf, fun y hy => ?_⟩⟩
      rw [Option.mem_unique hy hx]
      exact hux
  · exact H.not_mirrorFree_of_mirror_eq hmem hnb.ne_nil ((H.spell_eq_rc_iff hnb).1 hp) hmf

private theorem headMap_eq {c : α → α} {w : List (List α)} {m : ℕ} (h : w.length = 2 * m) :
    headMap c w = walkMap c (w.take m) := by
  rw [headMap, h]
  congr 2
  omega

private theorem Setup.mapsTo_pal (H : Setup c K k) (hnc : NoCircularUnitig c K)
    {w : List (List α)} (hw : IsUnitig (doubled c K) w) (hpal : spell w = rc c (spell w)) :
    IsMaximalBidUnitig c K (headMap c w) ∧ ¬FirstLoop c K (headMap c w) ∧
      LastLoop c K (headMap c w) := by
  obtain ⟨m, hL, hm0, -, hmf, hlast⟩ := H.half hw.1 ((H.spell_eq_rc_iff hw.1).1 hpal)
  rw [headMap_eq hL]
  have hnbh : IsNonBranching (doubled c K) (w.take m) := hw.1.take hm0
  have hmemh : ∀ x ∈ w.take m, x ∈ doubled c K := fun x hx => hnbh.mem hx
  have hhead : (w.take m).head? = w.head? := by
    rw [List.head?_take, ite_eq_right (by omega)]
  obtain ⟨x, hx⟩ : ∃ x, (w.take m).getLast? = some x :=
    ⟨_, List.getLast?_eq_some_getLast hnbh.ne_nil⟩
  refine ⟨H.isMaximalBidUnitig_walkMap.2 ⟨⟨hnbh, hmf⟩, fun u hu => ⟨?_, ?_⟩⟩, ?_,
    (H.lastLoop_walkMap hmemh).2 ⟨x, hx, hlast x hx⟩⟩
  · rintro ⟨hnb', -⟩
    refine (hw.2 u hu).1 (hnc.cons hw.1 fun y hy => forced_of_cons hnb' y ?_)
    rwa [hhead]
  · rintro ⟨hnb', hmf'⟩
    have hu : u = rc c x := eq_of_forced_of_adj (hlast x hx) (forced_of_concat hnb' x hx).1
    exact (mirrorFree_concat.1 hmf').2 x hx hu
  · rw [H.firstLoop_walkMap hmemh, hhead]
    rintro ⟨y, hy, hF⟩
    exact (hw.2 (rc c y) hF.1.1).1 (hnc.cons hw.1 fun z hz => by
      rw [Option.mem_unique hz hy]
      exact hF)

private theorem Setup.eq_of_headMap_eq (H : Setup c K k) {w₁ w₂ : List (List α)}
    (hw₁ : IsUnitig (doubled c K) w₁) (hp₁ : spell w₁ = rc c (spell w₁))
    (hw₂ : IsUnitig (doubled c K) w₂) (hp₂ : spell w₂ = rc c (spell w₂))
    (h : headMap c w₁ = headMap c w₂) : w₁ = w₂ := by
  obtain ⟨m₁, hL₁, -, hs₁, -⟩ := H.half hw₁.1 ((H.spell_eq_rc_iff hw₁.1).1 hp₁)
  obtain ⟨m₂, hL₂, -, hs₂, -⟩ := H.half hw₂.1 ((H.spell_eq_rc_iff hw₂.1).1 hp₂)
  rw [headMap_eq hL₁, headMap_eq hL₂] at h
  have e := walkMap_injective H.inv h
  rw [hs₁, hs₂, e]

private theorem Setup.surj_pal (H : Setup c K k) (hnc : NoCircularUnitig c K)
    {h : List (List α)} (hmem : ∀ x ∈ h, x ∈ doubled c K)
    (hmax : IsMaximalBidUnitig c K (walkMap c h)) (h1 : ¬FirstLoop c K (walkMap c h))
    (h2 : LastLoop c K (walkMap c h)) :
    IsUnitig (doubled c K) (h ++ mirror c h) ∧
      spell (h ++ mirror c h) = rc c (spell (h ++ mirror c h)) ∧
      headMap c (h ++ mirror c h) = walkMap c h := by
  obtain ⟨⟨hnb, hmf⟩, hext⟩ := H.isMaximalBidUnitig_walkMap.1 hmax
  rw [H.firstLoop_walkMap hmem] at h1
  have hlast := (H.lastLoop_walkMap hmem).1 h2
  have hmw : mirror c (h ++ mirror c h) = h ++ mirror c h := by
    rw [mirror_append, mirror_mirror H.inv]
  have hnbw : IsNonBranching (doubled c K) (h ++ mirror c h) :=
    hnc.append_mirror H.inv hnb fun y hy => by
      obtain ⟨z, hz, hFz⟩ := hlast
      rw [Option.mem_unique hy hz]
      exact hFz
  have front : ∀ u ∈ doubled c K, ¬IsNonBranching (doubled c K) (u :: (h ++ mirror c h)) := by
    intro u hu hc
    obtain ⟨x, h', rfl⟩ := List.exists_cons_of_ne_nil hnb.ne_nil
    have hFx := forced_of_cons hc x (by simp)
    by_cases hux : u = rc c x
    · exact h1 ⟨x, rfl, hux ▸ hFx⟩
    · refine (hext u hu).1 ⟨hnc.cons hnb fun y hy => ?_, mirrorFree_cons.2 ⟨fun y hy => ?_, hmf⟩⟩
      · rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]
        exact hFx
      · rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]
        intro hxu
        exact hux (by rw [hxu, rc_rc H.inv])
  refine ⟨⟨hnbw, fun u hu => ⟨front u hu, fun hc => ?_⟩⟩, (H.spell_eq_rc_iff hnbw).2 hmw, ?_⟩
  · have e := (isNonBranching_mirror H.inv).2 hc
    rw [mirror_concat, hmw] at e
    exact front (rc c u) ((rc_mem_doubled H.inv).2 hu) e
  · rw [headMap_eq (m := h.length) (by simp [length_mirror]; omega), List.take_left]

/-- **No maximal bidirected unitig has lonely inverted loops at both ends.** For a canonical set
`K` of `k`-mers with `k` odd over an alphabet with an involutive complement that fixes no letter,
if the doubled de Bruijn graph `G_dbl(K)` has no circular unitig, then no maximal unitig of the
bidirected de Bruijn graph `G_bid(K)` carries a lonely inverted loop at both endpoint sides. So
`B_no-loop`, `B_first-loop` and `B_last-loop` partition its maximal unitigs.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG)
and Supplemental Material, Lemma B.16. -/
theorem IsMaximalBidUnitig.not_firstLoop_and_lastLoop (hc : Function.Involutive c)
    (hf : ∀ a, c a ≠ a) {k : ℕ} (hk : Odd k) (hK : ∀ x ∈ K, x.length = k)
    (hcan : IsCanonical c K) (hnc : NoCircularUnitig c K) {t : List (Endpt α)}
    (ht : IsMaximalBidUnitig c K t) : ¬(FirstLoop c K t ∧ LastLoop c K t) :=
  Setup.not_first_and_last ⟨hc, hf, hk, hK, hcan⟩ hnc ht

/-- **Correspondence of doubled and bidirected maximal unitigs.** Let `K` be a canonical set
of `k`-mers with `k` odd over a linearly ordered alphabet with an involutive complement `c` that
fixes no letter, and suppose that the doubled de Bruijn graph `G_dbl(K)` has no circular unitig.
Split the maximal unitigs `w` of `G_dbl(K)` (`CompactedDeBruijn.IsUnitig`) into the
nonpalindromic ones `D_non-pal`, with `spell w ≠ rc c (spell w)`, and the palindromic ones
`D_pal`, and the maximal unitigs of the bidirected de Bruijn graph `G_bid(K)`
(`IsMaximalBidUnitig`) into `B_no-loop`, with no lonely inverted loop at either endpoint side,
`B_first-loop`, with one only at the first endpoint side, and `B_last-loop`, with one only at the
last endpoint side. Then

1. the walk map `F_W` (`walkMap`) preserves spellings and is a bijection from `D_non-pal` onto
   `B_no-loop`;
2. reversal `rev` is a bijection from `B_last-loop` onto `B_first-loop`;
3. `head` (`headMap`), the walk map of the first half, is a bijection from `D_pal` onto
   `B_last-loop`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG), Theorem 2, and Supplemental Material, Section B.4. -/
theorem maximalUnitigs_doubled_bidirected (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {k : ℕ} (hk : Odd k) (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K)
    (hnc : NoCircularUnitig c K) :
    (∀ w, bidSpell c (walkMap c w) = spell w) ∧
    Set.BijOn (walkMap c) {w | IsUnitig (doubled c K) w ∧ spell w ≠ rc c (spell w)}
      {t | IsMaximalBidUnitig c K t ∧ ¬FirstLoop c K t ∧ ¬LastLoop c K t} ∧
    Set.BijOn rev {t | IsMaximalBidUnitig c K t ∧ ¬FirstLoop c K t ∧ LastLoop c K t}
      {t | IsMaximalBidUnitig c K t ∧ FirstLoop c K t ∧ ¬LastLoop c K t} ∧
    Set.BijOn (headMap c) {w | IsUnitig (doubled c K) w ∧ spell w = rc c (spell w)}
      {t | IsMaximalBidUnitig c K t ∧ ¬FirstLoop c K t ∧ LastLoop c K t} := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  refine ⟨bidSpell_walkMap hc, ⟨fun w hw => H.mapsTo_nonPal hnc hw.1 hw.2,
    (walkMap_injective hc).injOn, fun t ht => ?_⟩, ⟨fun t ht => ?_,
    fun a _ b _ hab => by rw [← rev_rev a, hab, rev_rev], fun t ht => ?_⟩,
    ⟨fun w hw => H.mapsTo_pal hnc hw.1 hw.2,
    fun a ha b hb hab => H.eq_of_headMap_eq ha.1 ha.2 hb.1 hb.2 hab, fun t ht => ?_⟩⟩
  · have hs : ∀ p ∈ t, p ∈ sides K := ht.1.1.1.2.1
    have hmem := H.mem_map_decode hs
    have e := H.walkMap_map_decode hs
    refine ⟨t.map (decode c), H.surj_nonPal hmem (by rw [e]; exact ht.1)
      (by rw [e]; exact ht.2.1) (by rw [e]; exact ht.2.2), e⟩
  · exact ⟨isMaximalBidUnitig_rev.2 ht.1, firstLoop_rev.2 ht.2.2,
      fun h => ht.2.1 (lastLoop_rev.1 h)⟩
  · exact ⟨rev t, ⟨isMaximalBidUnitig_rev.2 ht.1, fun h => ht.2.2 (firstLoop_rev.1 h),
      lastLoop_rev.2 ht.2.1⟩, rev_rev t⟩
  · have hs : ∀ p ∈ t, p ∈ sides K := ht.1.1.1.2.1
    have hmem := H.mem_map_decode hs
    have e := H.walkMap_map_decode hs
    obtain ⟨hU, hP, hH⟩ := H.surj_pal hnc hmem (by rw [e]; exact ht.1)
      (by rw [e]; exact ht.2.1) (by rw [e]; exact ht.2.2)
    exact ⟨_, ⟨hU, hP⟩, hH.trans e⟩

/-- **Without palindromic suffixes both graphs have the same maximal unitigs.** For a canonical
set `K` of `k`-mers with `k` odd over an alphabet with an involutive complement that fixes no
letter, suppose that the doubled de Bruijn graph `G_dbl(K)` has no circular unitig and that no
`k`-mer `x` of `K ∪ K̄` has a palindromic suffix, `suf(x) ≠ rc c (suf(x))`. Then the walk map
`F_W` is a bijection from the maximal unitigs of `G_dbl(K)` onto the maximal unitigs of
`G_bid(K)`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected
dBG), Corollary 2. -/
theorem bijOn_walkMap_of_forall_tail_ne (hc : Function.Involutive c) (hf : ∀ a, c a ≠ a)
    {k : ℕ} (hk : Odd k) (hK : ∀ x ∈ K, x.length = k) (hcan : IsCanonical c K)
    (hnc : NoCircularUnitig c K) (hpal : ∀ x ∈ doubled c K, x.tail ≠ rc c x.tail) :
    Set.BijOn (walkMap c) {w | IsUnitig (doubled c K) w} {t | IsMaximalBidUnitig c K t} := by
  have H : Setup c K k := ⟨hc, hf, hk, hK, hcan⟩
  have hno : ∀ x, ¬deBruijnAdj (doubled c K) x (rc c x) := fun x h => by
    have e := h.2.2
    simp only [kmerEdge, rc_dropLast] at e
    exact hpal x h.1 e
  have e1 : {w | IsUnitig (doubled c K) w} =
      {w | IsUnitig (doubled c K) w ∧ spell w ≠ rc c (spell w)} := by
    ext w
    refine ⟨fun hw => ⟨hw, fun hp => ?_⟩, fun h => h.1⟩
    obtain ⟨m, -, hm0, -, -, hlast⟩ := H.half hw.1 ((H.spell_eq_rc_iff hw.1).1 hp)
    have hne : w.take m ≠ [] := (hw.1.take hm0).ne_nil
    exact hno _ (hlast _ (List.getLast?_eq_some_getLast hne)).1
  have e2 : {t | IsMaximalBidUnitig c K t} =
      {t | IsMaximalBidUnitig c K t ∧ ¬FirstLoop c K t ∧ ¬LastLoop c K t} := by
    ext t
    refine ⟨fun ht => ⟨ht, fun h1 => ?_, fun h2 => ?_⟩, fun h => h.1⟩
    · have hs : ∀ p ∈ t, p ∈ sides K := ht.1.1.2.1
      rw [← H.walkMap_map_decode hs, H.firstLoop_walkMap (H.mem_map_decode hs)] at h1
      obtain ⟨x, -, hF⟩ := h1
      exact hno (rc c x) (by rw [rc_rc hc]; exact hF.1)
    · have hs : ∀ p ∈ t, p ∈ sides K := ht.1.1.2.1
      rw [← H.walkMap_map_decode hs, H.lastLoop_walkMap (H.mem_map_decode hs)] at h2
      obtain ⟨x, -, hF⟩ := h2
      exact hno x hF.1
  rw [e1, e2]
  exact (maximalUnitigs_doubled_bidirected hc hf hk hK hcan hnc).2.1

end Main

end Cslib.Bioinformatics.Assembly.DoubledBidirectedUnitigs
