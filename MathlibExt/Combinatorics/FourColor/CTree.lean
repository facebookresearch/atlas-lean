/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/ctree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Color

/-!
# Colour trees

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`ctree.v`).

Sets of ring colouring traces are represented by a ternary tree structure indexed by edge traces,
with "leaf" nodes indicating full subtrees. These trees represent sets of unreachable traces, or
the subset of such traces that has just become reachable; in either case all the leaves of a tree
are at the same depth (the ring size minus one). Trees representing sets of unreachable traces
store, at their leaves, the number of matching unreachable chromograms in unary, as a stack of
"subleaves".

## Main definitions

* `MetaMathlibExt.FourColor.Ctree`, `MetaMathlibExt.FourColor.CtreePair`.
* `MetaMathlibExt.FourColor.ctreeProper h t`: `t` is a proper tree of height `h`.
* `MetaMathlibExt.FourColor.ctreeSub t et`, `MetaMathlibExt.FourColor.ctreeMem t et`: the
  multiplicity of `et` in `t`, and whether it is positive.
* `MetaMathlibExt.FourColor.ctreeCons`, `MetaMathlibExt.FourColor.ctreeOfTtail`,
  `MetaMathlibExt.FourColor.ctreeUnion`, `MetaMathlibExt.FourColor.ctreeRotl`,
  `MetaMathlibExt.FourColor.ctreeRotr`, `MetaMathlibExt.FourColor.ctreeConsRot`,
  `MetaMathlibExt.FourColor.ctreeRotlr`, `MetaMathlibExt.FourColor.ctreeDisjoint`.

## Main statements

* `MetaMathlibExt.FourColor.ctree_of_ttail_mem`: `ctreeOfTtail et` contains exactly `et`.
* `MetaMathlibExt.FourColor.ctree_mem_union`, `MetaMathlibExt.FourColor.ctree_mem_rotl`,
  `MetaMathlibExt.FourColor.ctree_mem_rotr`, `MetaMathlibExt.FourColor.ctree_mem_cons_rot`,
  `MetaMathlibExt.FourColor.ctree_mem_rotlr`: membership in the derived trees.
* `MetaMathlibExt.FourColor.ctree_mem_disjoint_spec`, `MetaMathlibExt.FourColor.ctree_mem_disjoint`:
  the disjointness test is exact.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `ctree` (`CtreeNode`, `CtreeLeaf`, `CtreeEmpty`) | `Ctree` (`node`, `leaf`, `empty`) |
| `ctree_pair` (`CtreePair`) | `CtreePair` (`mk`) |
| `ctree_empty`, `ctree_leaf` | `ctreeEmpty`, `ctreeLeaf` |
| `ctree_empty_node`, `ctree_sel` | `ctreeEmptyNode`, `ctreeSel` |
| `ctree_proper`, `ctree_sub`, `ctree_mem` | `ctreeProper`, `ctreeSub`, `ctreeMem` |
| `ctree_empty_pair`, `ctree_pair_sub` | `ctreeEmptyPair`, `ctreePairSub` |
| `ctree_leaf_of`, `ctree_cons` | `ctreeLeafOf`, `ctreeCons` |
| `ctree_cons0` … `ctree_cons3`, `ctree_cons_e` | `ctreeCons0` … `ctreeCons3`, `ctreeConsE` |
| `ctree_simple_leaf`, `ctree_of_ttail` | `ctreeSimpleLeaf`, `ctreeOfTtail` |
| `ctree_union`, `ctree_rotl`, `ctree_rotr` | `ctreeUnion`, `ctreeRotl`, `ctreeRotr` |
| `ctree_cons_rot`, `ctree_union_rotlr` | `ctreeConsRot`, `ctreeUnionRotlr` |
| `ctree_rotlr`, `ctree_disjoint` | `ctreeRotlr`, `ctreeDisjoint` |
| each lemma `ctree_X` | the theorem `ctree_X` |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-- **Colour trees** (Gonthier's `ctree`): ternary trees indexed by the nonzero colours, with
constructors `node t₁ t₂ t₃` (subtrees for `c1`, `c2`, `c3`), `leaf t` (a full subtree; a stack
of `n` leaves records multiplicity `n`) and `empty`. -/
inductive Ctree where
  /-- An inner node with the subtrees for `c1`, `c2` and `c3`. -/
  | node (t₁ t₂ t₃ : Ctree)
  /-- A leaf, on top of a further stack of leaves (or `empty`). -/
  | leaf (t : Ctree)
  /-- The empty tree. -/
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- **Pairs of colour trees** (Gonthier's `ctree_pair`): a monomorphic type equivalent to
`Ctree × Ctree`, `⟨t₀, t₁⟩`. -/
structure CtreePair where
  /-- The component selected by `false`. -/
  fst : Ctree
  /-- The component selected by `true`. -/
  snd : Ctree
  deriving DecidableEq, Repr, Inhabited

/-! ### Classifiers and accessors -/

/-- **Empty test** (Gonthier's `ctree_empty`): `ctreeEmpty t = true` if and only if
`t = empty`. -/
def ctreeEmpty : Ctree → Bool
  | .empty => true
  | _ => false

/-- **Leaf test** (Gonthier's `ctree_leaf`): `ctreeLeaf t = true` if and only if `t = leaf lf`
for some `lf`. -/
def ctreeLeaf : Ctree → Bool
  | .leaf _ => true
  | _ => false

/-- **Empty node test** (Gonthier's `ctree_empty_node`): `ctreeEmptyNode t = true` if and only if
`t = node empty empty empty`; the case analysis is strict in all three subtrees. -/
def ctreeEmptyNode : Ctree → Bool
  | .node .empty .empty .empty => true
  | .node _ .empty .empty => false
  | .node _ _ .empty => false
  | _ => false

/-- **Subtree selection** (Gonthier's `ctree_sel`): `ctreeSel (node t₁ t₂ t₃) cᵢ = tᵢ` for
`i = 1, 2, 3`, and `ctreeSel t e = empty` when `t` is not a node or `e = c0`. -/
def ctreeSel : Ctree → Color → Ctree
  | .node t₁ _ _, c1 => t₁
  | .node _ t₂ _, c2 => t₂
  | .node _ _ t₃, c3 => t₃
  | _, _ => .empty

/-- **Proper trees** (Gonthier's `ctree_proper`): `ctreeProper h t` holds if `t` has no empty
nodes and no nodes under leaves, and all its leaves are at depth `h`; recursively `empty` is proper
at every height, `node t₁ t₂ t₃` is proper at height `h + 1` if it is not an empty node and
the `tᵢ` are proper at height `h`, and `leaf lf` is proper at height `0` if `lf` is. -/
def ctreeProper : ℕ → Ctree → Prop
  | _, .empty => True
  | h + 1, .node t₁ t₂ t₃ =>
    ctreeEmptyNode (.node t₁ t₂ t₃) = false ∧ ctreeProper h t₁ ∧ ctreeProper h t₂ ∧
      ctreeProper h t₃
  | 0, .leaf lf => ctreeProper 0 lf
  | _, _ => False
termination_by structural _ t => t

/-- **Trace multiplicity** (Gonthier's `ctree_sub`): `ctreeSub t et` is the multiplicity of the
trace `et` in `t`, viewed as a multiset: following `et` down the nodes (through the `cᵢ`
subtree for a colour `cᵢ ≠ c0`, giving `0` for `c0`), the count is the height of the stack of
leaves reached when `et` is exhausted, and `0` otherwise. -/
def ctreeSub : Ctree → Colseq → ℕ
  | .node t₁ _ _, c1 :: et => ctreeSub t₁ et
  | .node _ t₂ _, c2 :: et => ctreeSub t₂ et
  | .node _ _ t₃, c3 :: et => ctreeSub t₃ et
  | .leaf lf, [] => ctreeSub lf [] + 1
  | _, _ => 0

/-- **Trace membership** (Gonthier's `ctree_mem`): `ctreeMem t et = (ctreeSub t et ≠ 0)`. -/
def ctreeMem (t : Ctree) (et : Colseq) : Bool := ctreeSub t et != 0

/-- **The empty pair** (Gonthier's `ctree_empty_pair`): `⟨empty, empty⟩`. -/
def ctreeEmptyPair : CtreePair := ⟨.empty, .empty⟩

/-- **Pair components** (Gonthier's `ctree_pair_sub`): `ctreePairSub ⟨t₀, t₁⟩ b` is `t₁` if `b`
and `t₀` otherwise. -/
def ctreePairSub : CtreePair → Bool → Ctree
  | ⟨t₀, _⟩, false => t₀
  | ⟨_, t₁⟩, true => t₁

/-- **Canonical leaves** (Gonthier's `ctree_leaf_of`): `ctreeLeafOf n = leafⁿ empty`. -/
def ctreeLeafOf : ℕ → Ctree
  | 0 => .empty
  | n + 1 => .leaf (ctreeLeafOf n)

/-- **Interlocking node constructor** (Gonthier's `ctree_cons`): `ctreeCons t₁ t₂ t₃` is `empty`
if `t₁ = t₂ = t₃ = empty`, and `node t₁ t₂ t₃` otherwise. -/
def ctreeCons (t₁ t₂ t₃ : Ctree) : Ctree :=
  match t₁, t₂, t₃ with
  | .empty, .empty, .empty => .empty
  | _, _, _ => .node t₁ t₂ t₃

/-- Gonthier's `ctree_cons0`: `ctreeCons0 t = empty`. -/
def ctreeCons0 (_ : Ctree) : Ctree := .empty

/-- Gonthier's `ctree_cons1`: `ctreeCons1 t = ctreeCons t empty empty`. -/
def ctreeCons1 (t : Ctree) : Ctree := ctreeCons t .empty .empty

/-- Gonthier's `ctree_cons2`: `ctreeCons2 t = ctreeCons empty t empty`. -/
def ctreeCons2 (t : Ctree) : Ctree := ctreeCons .empty t .empty

/-- Gonthier's `ctree_cons3`: `ctreeCons3 t = ctreeCons empty empty t`. -/
def ctreeCons3 (t : Ctree) : Ctree := ctreeCons .empty .empty t

/-- **The shared leaf** (Gonthier's `ctree_simple_leaf`): `leaf empty`. -/
def ctreeSimpleLeaf : Ctree := .leaf .empty

/-- **Single-branch nodes** (Gonthier's `ctree_cons_e`): `ctreeConsE e t` is the node that is
empty except for the subtree `t` at colour `e`, that is `ctreeConsᵢ t` for `e = cᵢ`, `i = 0, …, 3`
(so it is `empty` if `e = c0` or `t = empty`). -/
def ctreeConsE : Color → Ctree → Ctree
  | c0 => ctreeCons0
  | c1 => ctreeCons1
  | c2 => ctreeCons2
  | c3 => ctreeCons3

/-- **The tree of one trace** (Gonthier's `ctree_of_ttail`):
`ctreeOfTtail [e₁, …, eₙ] = ctreeConsE e₁ (… (ctreeConsE eₙ ctreeSimpleLeaf))`, the tree containing
exactly `[e₁, …, eₙ]`, with multiplicity `1`, when no `eᵢ` is `c0`. -/
def ctreeOfTtail (et : Colseq) : Ctree := et.foldr ctreeConsE ctreeSimpleLeaf

/-- **Union** (Gonthier's `ctree_union`): `ctreeUnion tl tr` merges two nodes subtree by subtree
with `ctreeCons`, returns the other tree when one is `empty`, and `ctreeSimpleLeaf` for two
leaves (or mismatched shapes). -/
def ctreeUnion : Ctree → Ctree → Ctree
  | .node tl₁ tl₂ tl₃, .node tr₁ tr₂ tr₃ =>
    ctreeCons (ctreeUnion tl₁ tr₁) (ctreeUnion tl₂ tr₂) (ctreeUnion tl₃ tr₃)
  | .empty, tr => tr
  | tl, .empty => tl
  | _, _ => ctreeSimpleLeaf

/-- **Left rotation** (Gonthier's `ctree_rotl`): the image of a tree under `e231`, rebuilding
`node t₁ t₂ t₃` as `ctreeCons (rotl t₃) (rotl t₁) (rotl t₂)` and leaving leaves and `empty`
unchanged. -/
def ctreeRotl : Ctree → Ctree
  | .node t₁ t₂ t₃ => ctreeCons (ctreeRotl t₃) (ctreeRotl t₁) (ctreeRotl t₂)
  | t => t

/-- **Right rotation** (Gonthier's `ctree_rotr`): the image of a tree under `e312`, rebuilding
`node t₁ t₂ t₃` as `ctreeCons (rotr t₂) (rotr t₃) (rotr t₁)` and leaving leaves and `empty`
unchanged. -/
def ctreeRotr : Ctree → Ctree
  | .node t₁ t₂ t₃ => ctreeCons (ctreeRotr t₂) (ctreeRotr t₃) (ctreeRotr t₁)
  | t => t

/-- **The three rotations** (Gonthier's `ctree_cons_rot`):
`ctreeConsRot t = ctreeCons t (ctreeRotl t) (ctreeRotr t)`. -/
def ctreeConsRot (t : Ctree) : Ctree := ctreeCons t (ctreeRotl t) (ctreeRotr t)

/-- **Union of rotations, interlocked** (Gonthier's `ctree_union_rotlr`): an optimised
`ctreeUnion (ctreeRotl tl) (ctreeRotr tr)`, computed node by node as
`ctreeCons (u tl₃ tr₂) (u tl₁ tr₃) (u tl₂ tr₁)` on two nodes, `ctreeSimpleLeaf` on two leaves,
and the plain union of rotations otherwise. -/
def ctreeUnionRotlr : Ctree → Ctree → Ctree
  | .node tl₁ tl₂ tl₃, .node tr₁ tr₂ tr₃ =>
    ctreeCons (ctreeUnionRotlr tl₃ tr₂) (ctreeUnionRotlr tl₁ tr₃) (ctreeUnionRotlr tl₂ tr₁)
  | .leaf _, .leaf _ => ctreeSimpleLeaf
  | tl, tr => ctreeUnion (ctreeRotl tl) (ctreeRotr tr)

/-- **Union of the two rotations** (Gonthier's `ctree_rotlr`): `ctreeUnionRotlr t t`. -/
def ctreeRotlr (t : Ctree) : Ctree := ctreeUnionRotlr t t

/-- **Disjointness test** (Gonthier's `ctree_disjoint`): `ctreeDisjoint tl tr` is `false` on two
leaves, the conjunction of the tests on the three pairs of subtrees on two nodes, and `true`
otherwise. -/
def ctreeDisjoint : Ctree → Ctree → Bool
  | .leaf _, .leaf _ => false
  | .node tl₁ tl₂ tl₃, .node tr₁ tr₂ tr₃ =>
    ctreeDisjoint tl₁ tr₁ && (ctreeDisjoint tl₂ tr₂ && ctreeDisjoint tl₃ tr₃)
  | _, _ => true

/-! ### Classifiers -/

theorem ctree_empty_eq {t : Ctree} (h : ctreeEmpty t = true) : t = .empty := by
  cases t <;> simp_all [ctreeEmpty]

theorem ctree_empty_node_eq {t₁ t₂ t₃ : Ctree} (h : ctreeEmptyNode (.node t₁ t₂ t₃) = true) :
    t₁ = .empty ∧ t₂ = .empty ∧ t₃ = .empty := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> simp_all [ctreeEmptyNode]

theorem ctree_empty_nodeP (t : Ctree) :
    ctreeEmptyNode t = true ↔ t = .node .empty .empty .empty := by
  constructor
  · intro h
    cases t with
    | node t₁ t₂ t₃ => obtain ⟨rfl, rfl, rfl⟩ := ctree_empty_node_eq h; rfl
    | leaf => simp [ctreeEmptyNode] at h
    | empty => simp [ctreeEmptyNode] at h
  · rintro rfl; rfl

/-! ### Selection, membership and properness -/

@[simp] theorem ctreeSub_empty (et : Colseq) : ctreeSub .empty et = 0 := by
  cases et <;> rfl

@[simp] theorem ctreeSub_node_nil (t₁ t₂ t₃ : Ctree) : ctreeSub (.node t₁ t₂ t₃) [] = 0 := rfl

@[simp] theorem ctreeSub_node_c0 (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (.node t₁ t₂ t₃) (0 :: et) = 0 := rfl

theorem ctreeSub_node_c0' (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (.node t₁ t₂ t₃) (c0 :: et) = 0 := rfl

@[simp] theorem ctreeSub_node_c1 (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (.node t₁ t₂ t₃) (c1 :: et) = ctreeSub t₁ et := rfl

@[simp] theorem ctreeSub_node_c2 (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (.node t₁ t₂ t₃) (c2 :: et) = ctreeSub t₂ et := rfl

@[simp] theorem ctreeSub_node_c3 (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (.node t₁ t₂ t₃) (c3 :: et) = ctreeSub t₃ et := rfl

@[simp] theorem ctreeSub_leaf_nil (lf : Ctree) : ctreeSub (.leaf lf) [] = ctreeSub lf [] + 1 :=
  rfl

@[simp] theorem ctreeSub_leaf_cons (lf : Ctree) (e : Color) (et : Colseq) :
    ctreeSub (.leaf lf) (e :: et) = 0 := rfl

theorem ctreeMem_eq_true {t : Ctree} {et : Colseq} :
    ctreeMem t et = true ↔ ctreeSub t et ≠ 0 := by
  simp [ctreeMem]

theorem ctreeMem_eq_false {t : Ctree} {et : Colseq} :
    ctreeMem t et = false ↔ ctreeSub t et = 0 := by
  simp [ctreeMem]

@[simp] theorem ctreeMem_empty (et : Colseq) : ctreeMem .empty et = false := by
  simp [ctreeMem]

theorem ctree_sel_0 (t : Ctree) : ctreeSel t c0 = .empty := by
  cases t <;> rfl

theorem ctree_proper_sel {h : ℕ} {t : Ctree} (e : Color) (ht : ctreeProper h t) :
    ctreeProper (h - 1) (ctreeSel t e) := by
  cases h with
  | zero =>
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf lf => cases e <;> trivial
    | empty => cases e <;> trivial
  | succ h =>
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      cases e
      exacts [trivial, h₁, h₂, h₃]
    | leaf => simp [ctreeProper] at ht
    | empty => cases e <;> trivial

theorem ctree_sub_0 (t : Ctree) {et : Colseq} (h : c0 ∈ et) : ctreeSub t et = 0 := by
  induction et generalizing t with
  | nil => simp at h
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      cases e with
      | c0 => rfl
      | c1 => exact ih _ (by simpa using h)
      | c2 => exact ih _ (by simpa using h)
      | c3 => exact ih _ (by simpa using h)
    | leaf => rfl
    | empty => rfl

theorem ctree_mem_0 (t : Ctree) {et : Colseq} (h : c0 ∈ et) : ctreeMem t et = false := by
  simp [ctreeMem, ctree_sub_0 t h]

theorem ctree_mem_seq0 (t : Ctree) : ctreeMem t [] = ctreeLeaf t := by
  cases t <;> simp [ctreeMem, ctreeLeaf]

theorem ctree_sub_sel (t : Ctree) (e : Color) (et : Colseq) :
    ctreeSub t (e :: et) = ctreeSub (ctreeSel t e) et := by
  cases t <;> cases e <;> simp [ctreeSel]

theorem ctree_mem_sel (t : Ctree) (e : Color) (et : Colseq) :
    ctreeMem t (e :: et) = ctreeMem (ctreeSel t e) et := by
  simp [ctreeMem, ctree_sub_sel]

theorem ctree_mem_leaf (lf : Ctree) (et : Colseq) : ctreeMem (.leaf lf) et = et.isEmpty := by
  cases et <;> simp [ctreeMem]

/-! ### Canonical leaves -/

theorem ctree_leaf_of_proper (n : ℕ) : ctreeProper 0 (ctreeLeafOf n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem ctree_sub_leaf_of (n : ℕ) (et : Colseq) :
    ctreeSub (ctreeLeafOf n) et = if et = [] then n else 0 := by
  induction n with
  | zero => simp [ctreeLeafOf]
  | succ n ih =>
    cases et with
    | nil => simpa [ctreeLeafOf] using ih
    | cons => simp [ctreeLeafOf]

/-! ### The interlocking constructor -/

theorem ctree_cons_spec (t₁ t₂ t₃ : Ctree) :
    ctreeCons t₁ t₂ t₃ = if ctreeEmptyNode (.node t₁ t₂ t₃) then .empty else .node t₁ t₂ t₃ := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> rfl

theorem ctree_leaf_cons (t₁ t₂ t₃ : Ctree) : ctreeLeaf (ctreeCons t₁ t₂ t₃) = false := by
  rw [ctree_cons_spec]; split <;> rfl

theorem ctree_sel_cons (t₁ t₂ t₃ : Ctree) (e : Color) :
    ctreeSel (ctreeCons t₁ t₂ t₃) e = ctreeSel (.node t₁ t₂ t₃) e := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> cases e <;> rfl

theorem ctree_cons_proper {h : ℕ} {t₁ t₂ t₃ : Ctree} (h₁ : ctreeProper h t₁)
    (h₂ : ctreeProper h t₂) (h₃ : ctreeProper h t₃) :
    ctreeProper (h + 1) (ctreeCons t₁ t₂ t₃) := by
  rw [ctree_cons_spec]
  split
  · trivial
  · rename_i hne
    exact ⟨by simpa using hne, h₁, h₂, h₃⟩

theorem ctree_sub_cons (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeSub (ctreeCons t₁ t₂ t₃) et = ctreeSub (.node t₁ t₂ t₃) et := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> try rfl
  rcases et with _ | ⟨e, et⟩
  · rfl
  · cases e <;> simp [ctreeCons]

theorem ctree_mem_cons (t₁ t₂ t₃ : Ctree) (et : Colseq) :
    ctreeMem (ctreeCons t₁ t₂ t₃) et = ctreeMem (.node t₁ t₂ t₃) et := by
  simp [ctreeMem, ctree_sub_cons]

/-! ### Single-branch trees -/

theorem ctree_cons_e_spec (e : Color) (t : Ctree) :
    ctreeConsE e t = ctreeCons (if c1 = e then t else .empty) (if c2 = e then t else .empty)
      (if c3 = e then t else .empty) := by
  cases e <;> cases t <;> rfl

theorem ctree_cons_e_proper {h : ℕ} (e : Color) {t : Ctree} (ht : ctreeProper h t) :
    ctreeProper (h + 1) (ctreeConsE e t) := by
  rw [ctree_cons_e_spec]
  apply ctree_cons_proper <;> split <;> first | exact ht | trivial

theorem ctree_of_ttail_proper {h : ℕ} {et : Colseq} (h_et : et.length = h) :
    ctreeProper h (ctreeOfTtail et) := by
  subst h_et
  induction et with
  | nil => trivial
  | cons e et ih => exact ctree_cons_e_proper e ih

theorem ctree_of_ttail_mem {et : Colseq} (h : c0 ∉ et) (et' : Colseq) :
    ctreeMem (ctreeOfTtail et) et' = true ↔ et' = et := by
  induction et generalizing et' with
  | nil => cases et' <;> simp [ctreeOfTtail, ctreeSimpleLeaf, ctreeMem]
  | cons e et ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨he, h⟩ := h
    have ih := ih h
    simp only [ctreeOfTtail, List.foldr_cons] at ih ⊢
    rw [ctree_cons_e_spec, ctree_mem_cons]
    rcases et' with _ | ⟨e', et'⟩
    · simp [ctreeMem]
    · rw [ctree_mem_sel]
      cases e <;> cases e' <;> simp_all [ctreeSel, ctreeMem]

/-! ### Union -/

theorem ctree_union_Nl (t : Ctree) : ctreeUnion .empty t = t := by
  cases t <;> rfl

theorem ctree_union_Nr (t : Ctree) : ctreeUnion t .empty = t := by
  cases t <;> rfl

theorem ctree_union_sym (t₁ t₂ : Ctree) : ctreeUnion t₁ t₂ = ctreeUnion t₂ t₁ := by
  induction t₁ generalizing t₂ with
  | node a b c iha ihb ihc =>
    cases t₂ with
    | node => simp only [ctreeUnion, iha, ihb, ihc]
    | leaf => rfl
    | empty => rfl
  | leaf => cases t₂ <;> rfl
  | empty => cases t₂ <;> rfl

theorem ctreeUnion_cons_cons (a₁ a₂ a₃ b₁ b₂ b₃ : Ctree) :
    ctreeUnion (ctreeCons a₁ a₂ a₃) (ctreeCons b₁ b₂ b₃) =
      ctreeCons (ctreeUnion a₁ b₁) (ctreeUnion a₂ b₂) (ctreeUnion a₃ b₃) := by
  rw [ctree_cons_spec a₁, ctree_cons_spec b₁]
  split
  · rename_i ha
    obtain ⟨rfl, rfl, rfl⟩ := ctree_empty_node_eq ha
    simp only [ctree_union_Nl, ← ctree_cons_spec]
  · split
    · rename_i hb
      obtain ⟨rfl, rfl, rfl⟩ := ctree_empty_node_eq hb
      simp only [ctree_union_Nr]
      rename_i ha
      rw [ctree_cons_spec]
      simp [ha]
    · rfl

theorem ctree_union_proper {h : ℕ} {tl tr : Ctree} (hl : ctreeProper h tl)
    (hr : ctreeProper h tr) : ctreeProper h (ctreeUnion tl tr) := by
  induction h generalizing tl tr with
  | zero =>
    cases tl with
    | node => simp [ctreeProper] at hl
    | empty => rwa [ctree_union_Nl]
    | leaf =>
      cases tr with
      | node => simp [ctreeProper] at hr
      | empty => exact hl
      | leaf => trivial
  | succ h ih =>
    cases tl with
    | leaf => simp [ctreeProper] at hl
    | empty => rwa [ctree_union_Nl]
    | node tl₁ tl₂ tl₃ =>
      cases tr with
      | leaf => simp [ctreeProper] at hr
      | empty => exact hl
      | node tr₁ tr₂ tr₃ =>
        obtain ⟨-, hl₁, hl₂, hl₃⟩ := hl
        obtain ⟨-, hr₁, hr₂, hr₃⟩ := hr
        exact ctree_cons_proper (ih hl₁ hr₁) (ih hl₂ hr₂) (ih hl₃ hr₃)

theorem ctree_mem_union {h : ℕ} {tl tr : Ctree} (hl : ctreeProper h tl) (hr : ctreeProper h tr)
    (et : Colseq) : ctreeMem (ctreeUnion tl tr) et = (ctreeMem tl et || ctreeMem tr et) := by
  induction h generalizing tl tr et with
  | zero =>
    cases tl with
    | node => simp [ctreeProper] at hl
    | empty => simp [ctree_union_Nl]
    | leaf =>
      cases tr with
      | node => simp [ctreeProper] at hr
      | empty => simp [ctree_union_Nr]
      | leaf => simp [ctreeUnion, ctreeSimpleLeaf, ctree_mem_leaf]
  | succ h ih =>
    cases tl with
    | leaf => simp [ctreeProper] at hl
    | empty => simp [ctree_union_Nl]
    | node tl₁ tl₂ tl₃ =>
      cases tr with
      | leaf => simp [ctreeProper] at hr
      | empty => simp [ctree_union_Nr]
      | node tr₁ tr₂ tr₃ =>
        obtain ⟨-, hl₁, hl₂, hl₃⟩ := hl
        obtain ⟨-, hr₁, hr₂, hr₃⟩ := hr
        simp only [ctreeUnion, ctree_mem_cons]
        rcases et with _ | ⟨e, et⟩
        · simp [ctreeMem]
        · simp only [ctree_mem_sel, ctreeSel]
          cases e
          · simp
          · exact ih hl₁ hr₁ et
          · exact ih hl₂ hr₂ et
          · exact ih hl₃ hr₃ et

/-! ### Rotations -/

theorem ctree_rotl_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) :
    ctreeProper h (ctreeRotl t) := by
  induction h generalizing t with
  | zero =>
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => exact ht
    | empty => trivial
  | succ h ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      exact ctree_cons_proper (ih h₃) (ih h₁) (ih h₂)
    | leaf => simp [ctreeProper] at ht
    | empty => trivial

theorem ctree_rotr_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) :
    ctreeProper h (ctreeRotr t) := by
  induction h generalizing t with
  | zero =>
    cases t with
    | node => simp [ctreeProper] at ht
    | leaf => exact ht
    | empty => trivial
  | succ h ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨-, h₁, h₂, h₃⟩ := ht
      exact ctree_cons_proper (ih h₂) (ih h₃) (ih h₁)
    | leaf => simp [ctreeProper] at ht
    | empty => trivial

theorem ctree_sub_rotl (t : Ctree) (et : Colseq) :
    ctreeSub (ctreeRotl t) et = ctreeSub t (permt e312 et) := by
  induction et generalizing t with
  | nil => cases t <;> simp [ctreeRotl, ctree_sub_cons]
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      simp only [ctreeRotl, ctree_sub_cons, permt_cons]
      cases e <;> simp [ih, permc]
    | leaf => simp [ctreeRotl]
    | empty => simp [ctreeRotl]

theorem ctree_sub_rotr (t : Ctree) (et : Colseq) :
    ctreeSub (ctreeRotr t) et = ctreeSub t (permt e231 et) := by
  induction et generalizing t with
  | nil => cases t <;> simp [ctreeRotr, ctree_sub_cons]
  | cons e et ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      simp only [ctreeRotr, ctree_sub_cons, permt_cons]
      cases e <;> simp [ih, permc]
    | leaf => simp [ctreeRotr]
    | empty => simp [ctreeRotr]

theorem ctree_mem_rotl (t : Ctree) (et : Colseq) :
    ctreeMem (ctreeRotl t) et = ctreeMem t (permt e312 et) := by
  simp [ctreeMem, ctree_sub_rotl]

theorem ctree_mem_rotr (t : Ctree) (et : Colseq) :
    ctreeMem (ctreeRotr t) et = ctreeMem t (permt e231 et) := by
  simp [ctreeMem, ctree_sub_rotr]

/-! ### The initial reachable set constructor -/

theorem ctree_cons_rot_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) :
    ctreeProper (h + 1) (ctreeConsRot t) :=
  ctree_cons_proper ht (ctree_rotl_proper ht) (ctree_rotr_proper ht)

theorem ctree_mem_cons_rot (t : Ctree) (et : Colseq) :
    ctreeMem (ctreeConsRot t) et = ctreeMem t (ttail et) := by
  unfold ctreeConsRot
  rw [ctree_mem_cons]
  rcases et with _ | ⟨e, et⟩
  · simp [ctreeMem, ttail, properTrace, headColor, ctree_sub_0]
  · cases e with
    | c0 => simp [ctreeMem, ttail, properTrace, headColor, ctree_sub_0]
    | c1 => simp [ctreeMem, ttail, properTrace, headColor, edgeRot]
    | c2 => simp [ctreeMem, ttail, properTrace, headColor, edgeRot, ctree_sub_rotl]
    | c3 => simp [ctreeMem, ttail, properTrace, headColor, edgeRot, ctree_sub_rotr]

/-! ### The union of rotations -/

theorem ctree_union_rotlr_spec (t u : Ctree) :
    ctreeUnionRotlr t u = ctreeUnion (ctreeRotl t) (ctreeRotr u) := by
  induction t generalizing u with
  | node t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    cases u with
    | node u₁ u₂ u₃ =>
      simp only [ctreeUnionRotlr, ctreeRotl, ctreeRotr, ih₁, ih₂, ih₃, ctreeUnion_cons_cons]
    | leaf => rfl
    | empty => rfl
  | leaf => cases u <;> rfl
  | empty => cases u <;> rfl

theorem ctree_rotlr_spec (t : Ctree) :
    ctreeRotlr t = ctreeUnion (ctreeRotl t) (ctreeRotr t) :=
  ctree_union_rotlr_spec t t

theorem ctree_rotlr_proper {h : ℕ} {t : Ctree} (ht : ctreeProper h t) :
    ctreeProper h (ctreeRotlr t) := by
  rw [ctree_rotlr_spec]
  exact ctree_union_proper (ctree_rotl_proper ht) (ctree_rotr_proper ht)

theorem ctree_mem_rotlr {h : ℕ} {t : Ctree} (ht : ctreeProper h t) (et : Colseq) :
    ctreeMem (ctreeRotlr t) et = (ctreeMem t (permt e312 et) || ctreeMem t (permt e231 et)) := by
  rw [ctree_rotlr_spec, ctree_mem_union (ctree_rotl_proper ht) (ctree_rotr_proper ht),
    ctree_mem_rotl, ctree_mem_rotr]

/-! ### Disjointness -/

theorem ctree_mem_disjoint_spec (tl tr : Ctree) :
    ctreeDisjoint tl tr = false ↔ ∃ et, ctreeMem tl et = true ∧ ctreeMem tr et = true := by
  induction tl generalizing tr with
  | node tl₁ tl₂ tl₃ ih₁ ih₂ ih₃ =>
    cases tr with
    | node tr₁ tr₂ tr₃ =>
      simp only [ctreeDisjoint, Bool.and_eq_false_iff, ih₁, ih₂, ih₃]
      constructor
      · rintro (⟨et, h⟩ | ⟨et, h⟩ | ⟨et, h⟩)
        exacts [⟨c1 :: et, h⟩, ⟨c2 :: et, h⟩, ⟨c3 :: et, h⟩]
      · rintro ⟨_ | ⟨e, et⟩, h⟩
        · simp [ctreeMem] at h
        · cases e
          · simp [ctreeMem] at h
          · exact Or.inl ⟨et, h⟩
          · exact Or.inr (Or.inl ⟨et, h⟩)
          · exact Or.inr (Or.inr ⟨et, h⟩)
    | leaf =>
      simp only [ctreeDisjoint, Bool.true_eq_false, false_iff, not_exists, not_and]
      rintro (_ | ⟨e, et⟩) h <;> simp_all [ctreeMem]
    | empty => simp [ctreeDisjoint]
  | leaf lf ih =>
    cases tr with
    | node =>
      simp only [ctreeDisjoint, Bool.true_eq_false, false_iff, not_exists, not_and]
      rintro (_ | ⟨e, et⟩) h <;> simp_all [ctreeMem]
    | leaf => simp only [ctreeDisjoint, true_iff]; exact ⟨[], by simp [ctreeMem]⟩
    | empty => simp [ctreeDisjoint]
  | empty => simp [ctreeDisjoint]

theorem ctree_mem_disjoint {tl tr : Ctree} {et : Colseq} (hd : ctreeDisjoint tl tr = true)
    (hr : ctreeMem tr et = true) : ctreeMem tl et = false := by
  by_contra hl
  have := (ctree_mem_disjoint_spec tl tr).2 ⟨et, by simpa using hl, hr⟩
  simp [hd] at this

end MetaMathlibExt.FourColor
