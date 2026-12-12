/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BitstringSpan.Number
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# The input format of undirected s-t connectivity at the level of positions

The instance $(n, E, s, t)$ is encoded by
`bitEncode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ)`: a self-delimiting block holding the numeral of $n$,
a self-delimiting block holding one self-delimiting block per edge (itself a self-delimiting
block holding the numeral of the first endpoint followed by the numeral of the second), a
self-delimiting block holding the numeral of $s$, and the numeral of $t$. Since the numbers can
be exponentially large in the input length, a log-space decider must not decode them. This file
gives every part of the instance as a `Cslib.Complexity.BitstringSpan.Span` of the input,
computed by scans with a constant number of counters, and proves that these position-level
functions agree with `bitDecode`.

* Layout spans and their strides: `vertexCountSpan` ($2$), `edgesSpan` ($2$), `sourceSpan`
  ($2$), `targetSpan` ($1$), `edgeBlock` ($4$), and `endpointSpan` ($8$ for the first endpoint,
  $4$ for the second). Also the edge count `edgeCount` and the test `wellFormed`.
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

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan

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

/-- **The edge remainder before edge $j$.** What is left of the edge list span of $x$ after the
blocks of the first $j$ edges. -/
def edgeRest (x : List Bool) (j : ℕ) : Span := blocksFrom x (edgesSpan x) j

/-- **The number of edges.** The block count of the edge list span $g$ of $x$: the least
$j \le |g|$ such that the remainder of $g$ after $j$ self-delimiting blocks is empty, and $|g|$ if
there is none. A failed block parse leaves an empty remainder, so on malformed input it ends the
count; on well-formed input this is the number of edges (`edgeCount_eq_of_bitDecode`). -/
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

/-- **Stride of an edge remainder.** The remainder of the edge list span after $j$ blocks has
stride $2$. -/
theorem stride_edgeRest (x : List Bool) (j : ℕ) : (edgeRest x j).stride = 2 := by
  induction j with
  | zero => exact stride_edgesSpan x
  | succ j ih => rw [edgeRest, blocksFrom, stride_rest]; exact ih

/-- **Stride of an edge block.** It is $4$. -/
theorem stride_edgeBlock (x : List Bool) (j : ℕ) : (edgeBlock x j).stride = 4 := by
  simp [edgeBlock, stride_payload, stride_edgeRest]

/-- **Stride of an endpoint span.** It is $4$ for side `true` and $8$ for side `false`. -/
theorem stride_endpointSpan (x : List Bool) (j : ℕ) (side : Bool) :
    (endpointSpan x j side).stride = if side then 4 else 8 := by
  cases side <;> simp [endpointSpan, stride_payload, stride_rest, stride_edgeBlock]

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

/-- **Bound on the number of edges.** The number of edges of any bitstring $x$ is at most
$|x|$. -/
theorem edgeCount_le (x : List Bool) : edgeCount x ≤ x.length :=
  (blockCount_spec x _).2.2.trans (fits_edgesSpan x).len_le

/-! ### Decoding -/

private theorem bitDecode_prod {α β : Type*} [MetaMathlibExt.BitstringEncoding α]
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

private theorem bitDecode_nat (l : List Bool) :
    bitDecode (α := ℕ) l = some (Computability.decodeNat l) := rfl

private theorem bitDecode_list {α : Type*} [MetaMathlibExt.BitstringEncoding α] (l : List Bool) :
    bitDecode (α := List α) l = (undelimitBlocks l).bind (·.mapM bitDecode) := rfl

private theorem bitDecode_pair_nat (l : List Bool) :
    bitDecode (α := ℕ × ℕ) l = (undelimit l).map fun p =>
      (Computability.decodeNat p.1, Computability.decodeNat p.2) := by
  rw [bitDecode_prod]
  cases undelimit l <;> rfl

private theorem mapM_isSome {α β : Type*} {f : α → Option β} :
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
  have h0 := (represents_whole x).of_eq ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h1)
  obtain ⟨hbN, hN, hR1⟩ := h0.delimit_append
  obtain ⟨hbE, hE, hR2⟩ :=
    (hR1.of_eq ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h2)).delimit_append
  obtain ⟨hbS, hS, hT⟩ :=
    (hR2.of_eq ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h5)).delimit_append
  have hE' : Represents x (edgesSpan x) (Ps.map delimit).flatten :=
    hE.of_eq (Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h3)
  obtain ⟨hlen, hPs⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp h4)
  simp only [List.get_eq_getElem] at hPs
  have hcount : edgeCount x = Ps.length := hE'.blockCount_eq
  have hedge : ∀ j (hj : j < Ps.length), ∃ A B, Ps[j] = delimit A ++ B ∧
      (E'[j]'(by omega)) = (Computability.decodeNat A, Computability.decodeNat B) := by
    intro j hj
    have := hPs j hj (by omega)
    rw [bitDecode_pair_nat, Option.map_eq_some_iff] at this
    obtain ⟨⟨A, B⟩, hAB, hE⟩ := this
    exact ⟨A, B, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hAB, hE.symm⟩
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

/-- **Decoding succeeds on well-formed inputs.** -/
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
