/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Input.Number
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# The input format of undirected s-t connectivity at the level of positions

The instance $(n, E, s, t)$ is encoded by
`bitEncode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ)`: a self-delimiting block holding the numeral of $n$,
a self-delimiting block holding one self-delimiting block per edge (itself a self-delimiting
block holding the numeral of the first endpoint followed by the numeral of the second), a
self-delimiting block holding the numeral of $s$, and the numeral of $t$. Since the numbers can
be exponentially large in the input length, a log-space decider must not decode them. This file
gives every part of the instance as a `Span` of the input, computed by scans with a constant
number of counters, and proves that these position-level functions agree with `bitDecode`.

* Layout: `vertexCountSpan`, `edgesSpan`, `sourceSpan`, `targetSpan`, `edgeCount`, `edgeBlock`,
  `endpointSpan`, and the test `wellFormed`. Their strides are the constants $2, 2, 2, 1$, $4$
  and $8$ or $4$.
* `wellFormed_iff`: `wellFormed x = true ↔ ∃ i, bitDecode x = some i`.
* `of_bitDecode_eq_some`, `fieldVal_slotSpan`, `fieldEq_slotSpan_iff`, `fieldLt_slotSpan_iff`:
  on a decodable input, the edge count is the number of edges and the bitwise comparisons of
  the spans of $n$, $s$, $t$ and the edge endpoints agree with `=` and `<` on the decoded
  numbers.
* Bounds, for every input: every span fits the input (`fits_slotSpan`), so its start, length and
  bit positions are at most the input length, and `edgeCount_le`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.BitstringEncoding

/-! ### The layout of an instance -/

/-- **The rest after the vertex count.** The span of $x$ after the self-delimiting block of the
vertex count $n$. -/
def afterVertexCount (x : List Bool) : Span := rest x (Span.whole x)

/-- **The rest after the edge list.** The span of $x$ after the self-delimiting blocks of $n$ and
of the edge list. -/
def afterEdges (x : List Bool) : Span := rest x (afterVertexCount x)

/-- **The vertex count span.** The payload of the first self-delimiting block of $x$ (stride
$2$): the numeral of the vertex count $n$. -/
def vertexCountSpan (x : List Bool) : Span := payload x (Span.whole x)

/-- **The edge list span.** The payload of the second self-delimiting block of $x$ (stride $2$):
the concatenation of one self-delimiting block per edge. -/
def edgesSpan (x : List Bool) : Span := payload x (afterVertexCount x)

/-- **The source span.** The payload of the third self-delimiting block of $x$ (stride $2$): the
numeral of the source $s$. -/
def sourceSpan (x : List Bool) : Span := payload x (afterEdges x)

/-- **The target span.** Everything of $x$ after its third self-delimiting block (stride $1$):
the numeral of the target $t$. -/
def targetSpan (x : List Bool) : Span := rest x (afterEdges x)

/-- **Iterated block remainders.** The span $g$, then the rest of $g$ after its first
self-delimiting block, then the rest of that, and so on: `blocksFrom x g j` is what is left of
$g$ after $j$ blocks. -/
def blocksFrom (x : List Bool) (g : Span) : ℕ → Span
  | 0 => g
  | j + 1 => rest x (blocksFrom x g j)

/-- **The block count search from an index.** With `fuel` steps left, returns the least
$i$ with $j \le i < j + \mathit{fuel}$ whose block remainder is empty, and $j + \mathit{fuel}$ if
there is none. -/
def blockCountAux (x : List Bool) (g : Span) : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j => if (blocksFrom x g j).len = 0 then j else blockCountAux x g fuel (j + 1)

/-- **Number of blocks of a span.** The least $j \le |g|$ such that the remainder of $g$ after
$j$ self-delimiting blocks is empty (and $|g|$ if there is none). -/
def blockCount (x : List Bool) (g : Span) : ℕ := blockCountAux x g g.len 0

/-- **The edge remainder before edge $j$.** What is left of the edge list span of $x$ after the
blocks of the first $j$ edges. -/
def edgeRest (x : List Bool) (j : ℕ) : Span := blocksFrom x (edgesSpan x) j

/-- **The number of edges.** The number of self-delimiting blocks of the edge list span of
$x$. -/
def edgeCount (x : List Bool) : ℕ := blockCount x (edgesSpan x)

/-- **The block of edge $j$.** The payload of the self-delimiting block of edge $j$ (stride
$4$): the self-delimiting numeral of its first endpoint followed by the numeral of its second
endpoint. -/
def edgeBlock (x : List Bool) (j : ℕ) : Span := payload x (edgeRest x j)

/-- **The endpoint spans of edge $j$.** For side `false`, the numeral of the first endpoint of
edge $j$ (stride $8$); for side `true`, the numeral of its second endpoint (stride $4$). -/
def endpointSpan (x : List Bool) (j : ℕ) (side : Bool) : Span :=
  if side then rest x (edgeBlock x j) else payload x (edgeBlock x j)

/-- **Well-formed instances.** A bitstring $x$ is well formed when its first three
self-delimiting blocks parse and, for each edge $j$ below the number of edges, both the block of
edge $j$ and the self-delimiting block at the front of that block parse. It is equivalent to
the success of `bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ)` on $x$ (`wellFormed_iff`). -/
def wellFormed (x : List Bool) : Bool :=
  (blockLen? x (Span.whole x)).isSome && (blockLen? x (afterVertexCount x)).isSome &&
    (blockLen? x (afterEdges x)).isSome &&
    (List.range (edgeCount x)).all fun j =>
      (blockLen? x (edgeRest x j)).isSome && (blockLen? x (edgeBlock x j)).isSome

/-! ### Strides and bounds -/

theorem stride_blocksFrom (x : List Bool) (g : Span) (j : ℕ) :
    (blocksFrom x g j).stride = g.stride := by
  induction j with
  | zero => rfl
  | succ j ih => rw [blocksFrom, stride_rest, ih]

/-- **Stride of the vertex count span.** It is $2$. -/
theorem stride_vertexCountSpan (x : List Bool) : (vertexCountSpan x).stride = 2 := by
  simp [vertexCountSpan, stride_payload, Span.whole]

/-- **Stride of the edge list span.** It is $2$. -/
theorem stride_edgesSpan (x : List Bool) : (edgesSpan x).stride = 2 := by
  simp [edgesSpan, afterVertexCount, stride_payload, stride_rest, Span.whole]

/-- **Stride of the source span.** It is $2$. -/
theorem stride_sourceSpan (x : List Bool) : (sourceSpan x).stride = 2 := by
  simp [sourceSpan, afterEdges, afterVertexCount, stride_payload, stride_rest, Span.whole]

/-- **Stride of the target span.** It is $1$. -/
theorem stride_targetSpan (x : List Bool) : (targetSpan x).stride = 1 := by
  simp [targetSpan, afterEdges, afterVertexCount, stride_rest, Span.whole]

/-- **Stride of an edge block.** It is $4$. -/
theorem stride_edgeBlock (x : List Bool) (j : ℕ) : (edgeBlock x j).stride = 4 := by
  simp [edgeBlock, edgeRest, stride_payload, stride_blocksFrom, stride_edgesSpan]

/-- **Stride of an endpoint span.** It is $4$ for side `true` and $8$ for side `false`. -/
theorem stride_endpointSpan (x : List Bool) (j : ℕ) (side : Bool) :
    (endpointSpan x j side).stride = if side then 4 else 8 := by
  cases side <;> simp [endpointSpan, stride_payload, stride_rest, stride_edgeBlock]

/-- **Block remainders fit.** If $g$ fits $x$, so does every remainder of $g$ after $j$ blocks. -/
theorem Span.Fits.fits_blocksFrom {x : List Bool} {g : Span} (h : g.Fits x) (j : ℕ) :
    (blocksFrom x g j).Fits x := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.rest

/-- **The vertex count span fits the input.** -/
theorem fits_vertexCountSpan (x : List Bool) : (vertexCountSpan x).Fits x :=
  (Span.fits_whole x).payload

/-- **The span after the vertex count fits the input.** -/
theorem fits_afterVertexCount (x : List Bool) : (afterVertexCount x).Fits x :=
  (Span.fits_whole x).rest

/-- **The edge list span fits the input.** -/
theorem fits_edgesSpan (x : List Bool) : (edgesSpan x).Fits x :=
  (fits_afterVertexCount x).payload

/-- **The span after the edge list fits the input.** -/
theorem fits_afterEdges (x : List Bool) : (afterEdges x).Fits x :=
  (fits_afterVertexCount x).rest

/-- **The source span fits the input.** -/
theorem fits_sourceSpan (x : List Bool) : (sourceSpan x).Fits x :=
  (fits_afterEdges x).payload

/-- **The target span fits the input.** -/
theorem fits_targetSpan (x : List Bool) : (targetSpan x).Fits x :=
  (fits_afterEdges x).rest

/-- **Edge remainders fit the input.** -/
theorem fits_edgeRest (x : List Bool) (j : ℕ) : (edgeRest x j).Fits x :=
  (fits_edgesSpan x).fits_blocksFrom j

/-- **Edge blocks fit the input.** -/
theorem fits_edgeBlock (x : List Bool) (j : ℕ) : (edgeBlock x j).Fits x :=
  (fits_edgeRest x j).payload

/-- **Endpoint spans fit the input.** -/
theorem fits_endpointSpan (x : List Bool) (j : ℕ) (side : Bool) :
    (endpointSpan x j side).Fits x := by
  cases side
  · exact (fits_edgeBlock x j).payload
  · exact (fits_edgeBlock x j).rest

/-- **Block remainders shrink.** If the remainder of $g$ after $j$ blocks is nonempty, its length
plus $j$ is at most $|g|$. -/
theorem len_blocksFrom_add_le (x : List Bool) (g : Span) (j : ℕ)
    (h : (blocksFrom x g j).len ≠ 0) : (blocksFrom x g j).len + j ≤ g.len := by
  induction j with
  | zero => simp [blocksFrom]
  | succ j ih =>
    have h1 := len_rest_lt h
    have h2 : (blocksFrom x g j).len ≠ 0 := by omega
    have := ih h2
    simp only [blocksFrom] at h1 ⊢
    omega

/-- **The block count search.** If $|g| \le \mathit{fuel} + j$, the search from $j$ returns some $m$
with $j \le m \le \mathit{fuel} + j$ such that the remainder after $m$ blocks is empty and the
remainders after $j, \dots, m - 1$ blocks are not. -/
theorem blockCountAux_spec (x : List Bool) (g : Span) :
    ∀ fuel j, g.len ≤ fuel + j →
      j ≤ blockCountAux x g fuel j ∧ blockCountAux x g fuel j ≤ fuel + j ∧
        (blocksFrom x g (blockCountAux x g fuel j)).len = 0 ∧
        ∀ i, j ≤ i → i < blockCountAux x g fuel j → (blocksFrom x g i).len ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hj
    refine ⟨le_rfl, by simp [blockCountAux], ?_,
      fun i h1 h2 => by simp [blockCountAux] at h2; omega⟩
    by_contra h
    have := len_blocksFrom_add_le x g j h
    simp only [blockCountAux] at h ⊢
    omega
  | succ fuel ih =>
    intro j hj
    by_cases h0 : (blocksFrom x g j).len = 0
    · have e : blockCountAux x g (fuel + 1) j = j := by simp [blockCountAux, h0]
      rw [e]
      exact ⟨le_rfl, by omega, h0, fun i h1 h2 => by omega⟩
    · have e : blockCountAux x g (fuel + 1) j = blockCountAux x g fuel (j + 1) := by
        simp [blockCountAux, h0]
      rw [e]
      obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega)
      refine ⟨by omega, by omega, h3, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact h0
      · exact h4 i hi1 hi2

/-- **The block count.** The remainder after `blockCount x g` blocks is empty, every earlier
remainder is not, and `blockCount x g ≤ |g|`. -/
theorem blockCount_spec (x : List Bool) (g : Span) :
    (blocksFrom x g (blockCount x g)).len = 0 ∧
      (∀ i < blockCount x g, (blocksFrom x g i).len ≠ 0) ∧ blockCount x g ≤ g.len := by
  obtain ⟨-, h2, h3, h4⟩ := blockCountAux_spec x g g.len 0 (by omega)
  exact ⟨h3, fun i hi => h4 i (Nat.zero_le _) hi, by unfold blockCount; omega⟩

/-- **Bound on the number of edges.** The number of edges of any bitstring $x$ is at most
$|x|$. -/
theorem edgeCount_le (x : List Bool) : edgeCount x ≤ x.length :=
  (blockCount_spec x _).2.2.trans (fits_edgesSpan x).len_le

/-! ### Represented block lists -/

theorem Represents.represents_blocksFrom {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) :
    ∀ j ≤ Ps.length, Represents x (blocksFrom x g j) ((Ps.drop j).map delimit).flatten := by
  intro j
  induction j with
  | zero => intro _; simpa [blocksFrom] using h
  | succ j ih =>
    intro hj
    have h' := ih (by omega)
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons, List.flatten_cons] at h'
    exact h'.delimit_append.2.2

/-- **Blocks of a block list.** If $g$ represents the concatenation of $\mathrm{delimit}(P_0),
\dots, \mathrm{delimit}(P_{m-1})$ and $j < m$, the block scan of the remainder after $j$ blocks
returns $|P_j|$ and its payload span represents $P_j$. -/
theorem Represents.block_blocksFrom {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) (j : ℕ) (hj : j < Ps.length) :
    blockLen? x (blocksFrom x g j) = some Ps[j].length ∧
      Represents x (payload x (blocksFrom x g j)) Ps[j] := by
  have h' := h.represents_blocksFrom j hj.le
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.flatten_cons] at h'
  exact ⟨h'.delimit_append.1, h'.delimit_append.2.1⟩

/-- **Counting the blocks of a block list.** If $g$ represents the concatenation of $m$
self-delimiting blocks, the block count of $g$ is $m$. -/
theorem Represents.blockCount_eq {x : List Bool} {g : Span} {Ps : List (List Bool)}
    (h : Represents x g (Ps.map delimit).flatten) : blockCount x g = Ps.length := by
  obtain ⟨h1, h2, -⟩ := blockCount_spec x g
  have hlen : ∀ j ≤ Ps.length, ((blocksFrom x g j).len = 0 ↔ j = Ps.length) := by
    intro j hj
    rw [(h.represents_blocksFrom j hj).len_eq]
    constructor
    · intro h0
      by_contra hne
      have : 0 < ((Ps.drop j).map delimit).flatten.length := by
        rw [List.drop_eq_getElem_cons (l := Ps) (i := j) (by omega)]
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        omega
      omega
    · rintro rfl; simp
  rcases lt_trichotomy (blockCount x g) Ps.length with hlt | heq | hgt
  · exact absurd ((hlen _ hlt.le).mp h1) hlt.ne
  · exact heq
  · exact absurd ((hlen _ le_rfl).mpr rfl) (h2 _ hgt)

/-- **Parsing successful block scans.** If $g$ represents $L$ and, for every $i < m$, the block scan
of the remainder after $i$ blocks and that of its payload succeed, then $L$ starts with the
concatenation of $m$ self-delimiting blocks $\mathrm{delimit}(P_i)$, each $P_i$ starting with a
self-delimiting block, and the remainder after $m$ blocks represents the rest of $L$. -/
theorem Represents.exists_blocks {x : List Bool} {g : Span} {L : List Bool}
    (h : Represents x g L) (m : ℕ)
    (hok : ∀ i < m, (blockLen? x (blocksFrom x g i)).isSome ∧
      (blockLen? x (payload x (blocksFrom x g i))).isSome) :
    ∃ Ps : List (List Bool), (∀ P ∈ Ps, (undelimit P).isSome) ∧
      ∃ Lm, L = (Ps.map delimit).flatten ++ Lm ∧ Represents x (blocksFrom x g m) Lm := by
  induction m with
  | zero => exact ⟨[], by simp, L, by simp, h⟩
  | succ m ih =>
    obtain ⟨Ps, hPs, Lm, hL, hm⟩ := ih fun i hi => hok i (by omega)
    obtain ⟨P, R, rfl⟩ := hm.exists_of_isSome (hok m (by omega)).1
    obtain ⟨-, hP, hR⟩ := hm.delimit_append
    obtain ⟨P1, R1, hP1⟩ := hP.exists_of_isSome (hok m (by omega)).2
    refine ⟨Ps ++ [P], ?_, R, by simp [hL], hR⟩
    intro Q hQ
    rcases List.mem_append.mp hQ with hQ | hQ
    · exact hPs Q hQ
    · rw [List.mem_singleton.mp hQ, hP1, undelimit_delimit]; rfl

/-! ### Decoding -/

theorem bitDecode_prod {α β : Type*} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (l : List Bool) :
    bitDecode (α := α × β) l = (undelimit l).bind fun p =>
      (bitDecode (α := α) p.1).bind fun a => (bitDecode (α := β) p.2).map fun b => (a, b) := by
  change (match undelimit l with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rcases undelimit l with _ | ⟨b, r⟩
  · rfl
  · simp only [Option.bind_some]
    cases bitDecode (α := α) b <;> cases bitDecode (α := β) r <;> rfl

end Cslib.Complexity.USTCON

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.BitstringEncoding

/-- **Decoding a natural number.** Bitstring decoding of $\mathbb{N}$ always succeeds, with
Mathlib's `Computability.decodeNat`. -/
theorem bitDecode_nat (l : List Bool) :
    bitDecode (α := ℕ) l = some (Computability.decodeNat l) := rfl

/-- **Decoding a list.** Bitstring decoding of a list parses the input into self-delimiting blocks
and decodes each block. -/
theorem bitDecode_list {α : Type*} [MetaMathlibExt.BitstringEncoding α] (l : List Bool) :
    bitDecode (α := List α) l = (undelimitBlocks l).bind (·.mapM bitDecode) := rfl

/-- **Decoding a pair of natural numbers.** It parses one self-delimiting block and decodes it and
the rest with `Computability.decodeNat`. -/
theorem bitDecode_pair_nat (l : List Bool) :
    bitDecode (α := ℕ × ℕ) l = (undelimit l).map fun p =>
      (Computability.decodeNat p.1, Computability.decodeNat p.2) := by
  rw [bitDecode_prod]
  cases undelimit l <;> rfl

/-- **Successful block parses.** If the bounded block parse of $L$ returns $P_0, \dots, P_{m-1}$,
then $L$ is the concatenation of $\mathrm{delimit}(P_0), \dots, \mathrm{delimit}(P_{m-1})$. -/
theorem undelimitBlocksAux_eq_some {fuel : ℕ} {L : List Bool} {Ps : List (List Bool)}
    (h : undelimitBlocksAux fuel L = some Ps) : L = (Ps.map delimit).flatten := by
  induction fuel generalizing L Ps with
  | zero =>
    cases L with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    cases L with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons b L =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨P, R⟩, h1, Ps', h2, rfl⟩ := h
      dsimp only at h2 ⊢
      rw [undelimit_eq_some_iff.mp h1, ih h2]
      simp

/-- **Successful `mapM` in `Option`.** If `l.mapM f = some E`, then $|E| = |l|$ and $f(l_j) =
\mathrm{some}\,E_j$ for every $j$. -/
theorem mapM_eq_some {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {E : List β}, l.mapM f = some E →
      E.length = l.length ∧ ∀ j (h₁ : j < l.length) (h₂ : j < E.length), f l[j] = some E[j]
  | [], E, h => by simp at h; simp [← h]
  | a :: l, E, h => by
    rw [List.mapM_cons] at h
    cases hb : f a with
    | none => simp [hb] at h
    | some b =>
      cases hE' : l.mapM f with
      | none => simp [hb, hE'] at h
      | some E' =>
        simp only [hb, hE', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ := mapM_eq_some hE'
        refine ⟨by simp [hlen], fun j h₁ h₂ => ?_⟩
        cases j with
        | zero => simpa using hb
        | succ j => simpa using hall j (by simpa using h₁) (by simpa using h₂)

/-- **`mapM` in `Option` succeeds.** If $f(a)$ succeeds for every $a \in l$, then `l.mapM f`
succeeds. -/
theorem mapM_isSome {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ E, l.mapM f = some E
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨E, hE⟩ := mapM_isSome (l := l) fun c hc => h c (by simp [hc])
    exact ⟨b :: E, by simp [List.mapM_cons, hb, hE]⟩

/-- **Correctness on decodable inputs.** If $x$ decodes to $(n, E, s, t)$, then $x$ is well
formed, the number of edges is $|E|$, and the vertex count, source, target and endpoint spans
have values $n$, $s$, $t$ and the endpoints of the edges of $E$. -/
theorem of_bitDecode_eq_some {x : List Bool} {n s t : ℕ} {E : List (ℕ × ℕ)}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t)) :
    wellFormed x = true ∧ edgeCount x = E.length ∧ fieldVal x (vertexCountSpan x) = n ∧
      fieldVal x (sourceSpan x) = s ∧ fieldVal x (targetSpan x) = t ∧
      ∀ j (hj : j < E.length), fieldVal x (endpointSpan x j false) = E[j].1 ∧
        fieldVal x (endpointSpan x j true) = E[j].2 := by
  simp only [bitDecode_prod, bitDecode_nat, bitDecode_list, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨N, R1⟩, h1, _, rfl, _, ⟨⟨Eb, R2⟩, h2, E', ⟨Ps, h3, h4⟩, _,
    ⟨⟨S, T⟩, h5, _, rfl, _, rfl, rfl⟩, rfl⟩, h6⟩ := h
  simp only [Prod.mk.injEq] at h6
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h6
  dsimp only at h2 h3 h5 ⊢
  have h0 := (represents_whole x).of_eq (undelimit_eq_some_iff.mp h1)
  obtain ⟨hbN, hN, hR1⟩ := h0.delimit_append
  obtain ⟨hbE, hE, hR2⟩ := (hR1.of_eq (undelimit_eq_some_iff.mp h2)).delimit_append
  obtain ⟨hbS, hS, hT⟩ := (hR2.of_eq (undelimit_eq_some_iff.mp h5)).delimit_append
  have hE' : Represents x (edgesSpan x) (Ps.map delimit).flatten :=
    hE.of_eq (undelimitBlocksAux_eq_some h3)
  obtain ⟨hlen, hPs⟩ := mapM_eq_some h4
  have hcount : edgeCount x = Ps.length := hE'.blockCount_eq
  have hedge : ∀ j (hj : j < Ps.length), ∃ A B, Ps[j] = delimit A ++ B ∧
      (E'[j]'(by omega)) = (Computability.decodeNat A, Computability.decodeNat B) := by
    intro j hj
    have := hPs j hj (by omega)
    rw [bitDecode_pair_nat, Option.map_eq_some_iff] at this
    obtain ⟨⟨A, B⟩, hAB, hE⟩ := this
    exact ⟨A, B, undelimit_eq_some_iff.mp hAB, hE.symm⟩
  refine ⟨?_, by omega, hN.fieldVal_eq, hS.fieldVal_eq, hT.fieldVal_eq, fun j hj => ?_⟩
  · unfold wellFormed
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
    · rw [show blockLen? x (Span.whole x) = _ from hbN]; rfl
    · rw [show blockLen? x (afterVertexCount x) = _ from hbE]; rfl
    · rw [show blockLen? x (afterEdges x) = _ from hbS]; rfl
    · rw [show blockLen? x (edgeRest x j) = _ from
        (hE'.block_blocksFrom j (by omega)).1]; rfl
    · obtain ⟨A, B, hAB, -⟩ := hedge j (by omega)
      have hb := (((hE'.block_blocksFrom j (by omega)).2).of_eq hAB).delimit_append.1
      rw [show blockLen? x (edgeBlock x j) = _ from hb]; rfl
  · obtain ⟨A, B, hAB, hEj⟩ := hedge j (by omega)
    obtain ⟨-, hA, hB⟩ := (((hE'.block_blocksFrom j (by omega)).2).of_eq hAB).delimit_append
    rw [hEj]
    exact ⟨hA.fieldVal_eq, hB.fieldVal_eq⟩

/-- **Decoding succeeds on well-formed inputs.** If `wellFormed x` is true, `bitDecode (α := ℕ ×
List (ℕ × ℕ) × ℕ × ℕ) x` succeeds. -/
theorem exists_of_wellFormed {x : List Bool} (h : wellFormed x = true) :
    ∃ i, bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i := by
  unfold wellFormed at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hN, hE⟩, hS⟩, hedges⟩ := h
  obtain ⟨N, R1, hx⟩ := (represents_whole x).exists_of_isSome hN
  obtain ⟨-, -, hR1⟩ := ((represents_whole x).of_eq hx).delimit_append
  obtain ⟨Eb, R2, hR1eq⟩ := hR1.exists_of_isSome hE
  obtain ⟨-, hEb, hR2⟩ := (hR1.of_eq hR1eq).delimit_append
  obtain ⟨S, T, hR2eq⟩ := hR2.exists_of_isSome hS
  obtain ⟨Ps, hPs, Lm, hEbeq, hm⟩ := hEb.exists_blocks (edgeCount x) hedges
  have hLm : Lm = [] := by
    have h2 : (blocksFrom x (edgesSpan x) (edgeCount x)).len = 0 := (blockCount_spec x _).1
    have h3 : Lm.length = 0 := by rw [← hm.len_eq]; exact h2
    exact List.length_eq_zero_iff.mp h3
  obtain ⟨E, hE⟩ := mapM_isSome (f := bitDecode (α := ℕ × ℕ)) (l := Ps) fun P hP => by
    rw [bitDecode_pair_nat, Option.isSome_map]
    exact hPs P hP
  refine ⟨(Computability.decodeNat N, E, Computability.decodeNat S, Computability.decodeNat T),
    ?_⟩
  rw [hx, hR1eq, hR2eq, hEbeq, hLm, List.append_nil]
  simp [bitDecode_prod, bitDecode_nat, bitDecode_list, undelimitBlocks_flatten_delimit, hE]

/-- **Well-formedness decides decodability.** The position-level test `wellFormed x` returns
true exactly when `bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x` succeeds. -/
theorem wellFormed_iff {x : List Bool} :
    wellFormed x = true ↔ ∃ i, bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i := by
  refine ⟨exists_of_wellFormed, ?_⟩
  rintro ⟨⟨n, E, s, t⟩, h⟩
  exact (of_bitDecode_eq_some h).1

/-- **Decoding fails exactly on malformed inputs.** `bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x =
none` exactly when `wellFormed x` is false. -/
theorem bitDecode_eq_none_iff {x : List Bool} :
    bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = none ↔ wellFormed x = false := by
  rw [← Bool.not_eq_true, wellFormed_iff, not_exists, Option.eq_none_iff_forall_ne_some]

/-! ### Number slots -/

/-- **Number slots of an instance.** The numbers of an instance $(n, E, s, t)$: the vertex count
$n$, the source $s$, the target $t$, and, for an edge index $j$ and a side, an endpoint of edge
$j$ (side `false` for the first endpoint, `true` for the second). -/
inductive Slot where
  /-- The vertex count `n`. -/
  | vertexCount
  /-- The source `s`. -/
  | source
  /-- The target `t`. -/
  | target
  /-- The first (`side = false`) or second (`side = true`) endpoint of edge `j`. -/
  | endpoint (j : ℕ) (side : Bool)
deriving DecidableEq, Repr

/-- **The span of a number slot.** The span of $x$ holding the numeral of a slot. -/
def slotSpan (x : List Bool) : Slot → Span
  | .vertexCount => vertexCountSpan x
  | .source => sourceSpan x
  | .target => targetSpan x
  | .endpoint j side => endpointSpan x j side

/-- **The value of a number slot.** The number a slot names in an instance $(n, E, s, t)$; an
endpoint of an edge index $j \ge |E|$ reads as $0$. -/
def Slot.val (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Slot → ℕ
  | .vertexCount => i.1
  | .source => i.2.2.1
  | .target => i.2.2.2
  | .endpoint j side => if side then (i.2.1.getD j (0, 0)).2 else (i.2.1.getD j (0, 0)).1

/-- **Valid number slots.** A slot is valid for an instance $(n, E, s, t)$ unless it is an
endpoint of an edge index $j \ge |E|$. -/
def Slot.Valid (i : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : Slot → Prop
  | .endpoint j _ => j < i.2.1.length
  | _ => True

/-- **Slot spans fit the input.** The span of every slot fits $x$, for every bitstring $x$. -/
theorem fits_slotSpan (x : List Bool) (r : Slot) : (slotSpan x r).Fits x := by
  cases r
  · exact fits_vertexCountSpan x
  · exact fits_sourceSpan x
  · exact fits_targetSpan x
  · exact fits_endpointSpan x _ _

/-- **Slot values on decodable inputs.** If $x$ decodes to the instance $i$, the value of the
span of every valid slot is the number that slot names in $i$. -/
theorem fieldVal_slotSpan {x : List Bool} {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) {r : Slot} (hr : r.Valid i) :
    fieldVal x (slotSpan x r) = r.val i := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨-, -, hn, hs, ht, he⟩ := of_bitDecode_eq_some h
  cases r with
  | vertexCount => exact hn
  | source => exact hs
  | target => exact ht
  | endpoint j side =>
    simp only [Slot.Valid] at hr
    simp only [slotSpan, Slot.val, List.getD_eq_getElem _ _ hr]
    cases side
    · exact (he j hr).1
    · exact (he j hr).2

/-- **Equality tests agree with decoding.** If $x$ decodes to $i$, the bitwise equality test of
the spans of two valid slots returns true exactly when the numbers they name in $i$ are equal. -/
theorem fieldEq_slotSpan_iff {x : List Bool} {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) {r₁ r₂ : Slot}
    (h₁ : r₁.Valid i) (h₂ : r₂.Valid i) :
    fieldEq x (slotSpan x r₁) (slotSpan x r₂) = true ↔ r₁.val i = r₂.val i := by
  rw [fieldEq_iff, fieldVal_slotSpan h h₁, fieldVal_slotSpan h h₂]

/-- **Order tests agree with decoding.** If $x$ decodes to $i$, the bitwise order test of the
spans of two valid slots returns true exactly when the number named by the first is less than
the number named by the second. -/
theorem fieldLt_slotSpan_iff {x : List Bool} {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) {r₁ r₂ : Slot}
    (h₁ : r₁.Valid i) (h₂ : r₂.Valid i) :
    fieldLt x (slotSpan x r₁) (slotSpan x r₂) = true ↔ r₁.val i < r₂.val i := by
  rw [fieldLt_iff, fieldVal_slotSpan h h₁, fieldVal_slotSpan h h₂]

/-- **The number of edges on decodable inputs.** If $x$ decodes to $(n, E, s, t)$, the
position-level edge count of $x$ is $|E|$. -/
theorem edgeCount_eq_of_bitDecode {x : List Bool} {n s t : ℕ} {E : List (ℕ × ℕ)}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, t)) :
    edgeCount x = E.length :=
  (of_bitDecode_eq_some h).2.1

end Cslib.Complexity.USTCON
