/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/gtreerestrict.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CTree
public import MathlibExt.Combinatorics.FourColor.GTree

/-!
# Restricting chromogram trees by colour trees

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`gtreerestrict.v`).

This is the first phase of a D-reducibility step: removing from a set of partial chromograms those
that match a set of admissible colourings. The result is a partition of the chromogram tree into
the matched chromograms (first component) and the remaining ones (second component). A single
pass over the chromogram tree carries a list of matching colour trees.

## Main definitions

* `MetaMathlibExt.FourColor.GtreeRestriction`: a set of trace matches, a list of pairs `(bs, ct)`
  of a bit stack and a colour tree.
* `MetaMathlibExt.FourColor.gtrMem r w`: some match of `r` has chromogram `w`.
* `MetaMathlibExt.FourColor.gtrSplit`: continuation-passing splitting of a restriction along the
  first symbol.
* `MetaMathlibExt.FourColor.gtreeRestrict gt r`: the partition of `gt` into the chromograms that
  match `r` and the others.

## Main statements

* `MetaMathlibExt.FourColor.gtree_restrict_partition`: `gtreeRestrict` returns a partition.
* `MetaMathlibExt.FourColor.gtree_mem0_restrict`: its first component holds the chromograms of
  `gt` that match `r`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `gtree_restriction` (`GtrNil`, `GtrCons`) | `GtreeRestriction` (`nil`, `cons`) |
| `gtr_mem`, `gtr_cons`, `gtr_split` | `gtrMem`, `gtrCons`, `gtrSplit` |
| `gsplit` (section-local) | `gsplit` |
| `gtr_match0` … `gtr_match3` | `gtrMatch0` … `gtrMatch3` |
| `gtp_0_e`, `gtp_e_01`, … (24 constants) | `gtp_0_e`, `gtp_e_01`, … |
| `gtree_restrict` | `gtreeRestrict` |
| each lemma `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm GramSymbol BitStack

/-- **Chromogram tree restrictions** (Gonthier's `gtree_restriction`): lists `(bs₁, ct₁), …` of
bit stacks and colour trees, each pair standing for the matches `(bs, et, w)` with
`matchpg bs et w` and `ctreeMem ct et`. -/
inductive GtreeRestriction where
  /-- The empty restriction. -/
  | nil
  /-- Add the matches of `(bs, t)`. -/
  | cons (bs : BitStack) (t : Ctree) (r : GtreeRestriction)
  deriving DecidableEq, Repr, Inhabited

/-- **Restriction membership** (Gonthier's `gtr_mem`): `gtrMem r w = true` if and only if
`hasMatch bs (ctreeMem t) w` for some pair `(bs, t)` of `r`. -/
def gtrMem : GtreeRestriction → Chromogram → Bool
  | .cons bs t r, w => hasMatch bs (ctreeMem t) w || gtrMem r w
  | .nil, _ => false

/-- **Adding a pair** (Gonthier's `gtr_cons`): `gtrCons bs t r` is `r` if `t = empty`, and
`cons bs t r` otherwise. -/
def gtrCons (bs : BitStack) (t : Ctree) (r : GtreeRestriction) : GtreeRestriction :=
  if ctreeEmpty t then r else .cons bs t r

theorem gtr_mem_cons (bs : BitStack) (t : Ctree) (r : GtreeRestriction) (w : Chromogram) :
    gtrMem (gtrCons bs t r) w = (hasMatch bs (ctreeMem t) w || gtrMem r w) := by
  unfold gtrCons
  split
  · rename_i h
    rw [ctree_empty_eq h]
    have : hasMatch bs (ctreeMem .empty) w = false := by
      cases hm : hasMatch bs (ctreeMem .empty) w
      · rfl
      · obtain ⟨et, h1, -⟩ := (has_matchP _ _ _).1 hm; simp at h1
    simp [this]
  · rfl

/-- **Splitting a restriction** (Gonthier's `gtr_split`): `gtrSplit k r₀ r₁ r₂ r₃ r` adds to each
`rᵢ` the pairs `(bs', t')` representing the matches `(bs', et, w)` that correspond one-to-one to
the matches `(bs, e :: et, sᵢ :: w)` of `r`, where `s₀, s₁, s₂, s₃` are `gpush`, `gskip`, `gpop0`,
`gpop1` (from the node entries of `r`; other entries match no trace of positive length), then calls
`k` on the resulting four restrictions. -/
def gtrSplit {A : Sort*}
    (k : GtreeRestriction → GtreeRestriction → GtreeRestriction → GtreeRestriction → A) :
    GtreeRestriction → GtreeRestriction → GtreeRestriction → GtreeRestriction →
      GtreeRestriction → A
  | r₀, r₁, r₂, r₃, .nil => k r₀ r₁ r₂ r₃
  | r₀, r₁, r₂, r₃, .cons bs (.node t₁ t₂ t₃) r' =>
    let r₀₂ := GtreeRestriction.cons (bpush0 bs) t₂ r₀
    let r₀₃ := GtreeRestriction.cons (bpush1 bs) t₃ r₀
    let r₀₂₃ := GtreeRestriction.cons (bpush0 bs) t₂ r₀₃
    let r₁' := match t₁ with
      | .empty => r₁
      | _ => .cons bs t₁ r₁
    match t₂, t₃, bs with
    | .empty, .empty, _ => gtrSplit k r₀ r₁' r₂ r₃ r'
    | .empty, _, bstack0 => gtrSplit k r₀₃ r₁' r₂ r₃ r'
    | .empty, _, bpush0 bs' => gtrSplit k r₀₃ r₁' r₂ (.cons bs' t₃ r₃) r'
    | .empty, _, bpush1 bs' => gtrSplit k r₀₃ r₁' (.cons bs' t₃ r₂) r₃ r'
    | _, .empty, bstack0 => gtrSplit k r₀₂ r₁' r₂ r₃ r'
    | _, .empty, bpush0 bs' => gtrSplit k r₀₂ r₁' (.cons bs' t₂ r₂) r₃ r'
    | _, .empty, bpush1 bs' => gtrSplit k r₀₂ r₁' r₂ (.cons bs' t₂ r₃) r'
    | _, _, bstack0 => gtrSplit k r₀₂₃ r₁' r₂ r₃ r'
    | _, _, bpush0 bs' => gtrSplit k r₀₂₃ r₁' (.cons bs' t₂ r₂) (.cons bs' t₃ r₃) r'
    | _, _, bpush1 bs' => gtrSplit k r₀₂₃ r₁' (.cons bs' t₃ r₂) (.cons bs' t₂ r₃) r'
  | r₀, r₁, r₂, r₃, .cons _ _ r' => gtrSplit k r₀ r₁ r₂ r₃ r'

theorem gtr_split_some {A : Sort*}
    (k : GtreeRestriction → GtreeRestriction → GtreeRestriction → GtreeRestriction → A)
    (bs : BitStack) (t₁ t₂ t₃ : Ctree) (r₀ r₁ r₂ r₃ r : GtreeRestriction) :
    gtrSplit k r₀ r₁ r₂ r₃ (.cons bs (.node t₁ t₂ t₃) r) =
      gtrSplit k (gtrCons (bpush0 bs) t₂ (gtrCons (bpush1 bs) t₃ r₀)) (gtrCons bs t₁ r₁)
        (match bs with
          | bstack0 => r₂ | bpush0 bs' => gtrCons bs' t₂ r₂ | bpush1 bs' => gtrCons bs' t₃ r₂)
        (match bs with
          | bstack0 => r₃ | bpush0 bs' => gtrCons bs' t₃ r₃ | bpush1 bs' => gtrCons bs' t₂ r₃)
        r := by
  cases bs <;> cases t₁ <;> cases t₂ <;> cases t₃ <;> rfl

/-- The component selector `gram_symbol_rec gt₀ gt₁ gt₂ gt₃ s` used with `gtrSplit`. -/
def gtrSel (s : GramSymbol) (r₀ r₁ r₂ r₃ : GtreeRestriction) : GtreeRestriction :=
  match s with
  | gpush => r₀
  | gskip => r₁
  | gpop0 => r₂
  | gpop1 => r₃

/-- **One component of a split** (Gonthier's section-local `gsplit`):
`gsplit r s = gtrSplit (gtrSel s) nil nil nil nil r`, the matches of `r` whose chromogram starts
with `s`, with that symbol removed. -/
def gsplit (r : GtreeRestriction) (s : GramSymbol) : GtreeRestriction :=
  gtrSplit (gtrSel s) .nil .nil .nil .nil r

private theorem gtr_split_eq_aux {A : Sort*}
    (rk : GtreeRestriction → GtreeRestriction → GtreeRestriction → GtreeRestriction → A)
    (r : GtreeRestriction) : ∀ r₀ r₁ r₂ r₃, gtrSplit rk r₀ r₁ r₂ r₃ r =
      rk (gtrSplit (gtrSel gpush) r₀ r₁ r₂ r₃ r) (gtrSplit (gtrSel gskip) r₀ r₁ r₂ r₃ r)
        (gtrSplit (gtrSel gpop0) r₀ r₁ r₂ r₃ r) (gtrSplit (gtrSel gpop1) r₀ r₁ r₂ r₃ r) := by
  induction r with
  | nil => intro r₀ r₁ r₂ r₃; rfl
  | cons bs t r ih =>
    intro r₀ r₁ r₂ r₃
    cases t with
    | node t₁ t₂ t₃ => simp only [gtr_split_some]; exact ih _ _ _ _
    | _ => exact ih r₀ r₁ r₂ r₃

theorem gtr_split_eq {A : Sort*}
    (rk : GtreeRestriction → GtreeRestriction → GtreeRestriction → GtreeRestriction → A)
    (r : GtreeRestriction) :
    gtrSplit rk .nil .nil .nil .nil r =
      rk (gsplit r gpush) (gsplit r gskip) (gsplit r gpop0) (gsplit r gpop1) :=
  gtr_split_eq_aux rk r _ _ _ _

private theorem hasMatch_nonnode {t : Ctree} (ht : ∀ t₁ t₂ t₃, t ≠ .node t₁ t₂ t₃)
    (bs : BitStack) (s : GramSymbol) (w : Chromogram) :
    hasMatch bs (ctreeMem t) (s :: w) = false := by
  cases hm : hasMatch bs (ctreeMem t) (s :: w)
  · rfl
  · obtain ⟨et, h1, h2⟩ := (has_matchP _ _ _).1 hm
    rcases et with _ | ⟨e, et⟩
    · simp [matchpg] at h2
    · cases t with
      | node t₁ t₂ t₃ => exact absurd rfl (ht t₁ t₂ t₃)
      | leaf => simp [ctreeMem] at h1
      | empty => simp at h1

private theorem ctreeMem_node_fun (t₁ t₂ t₃ : Ctree) :
    (fun et => ctreeMem (.node t₁ t₂ t₃) (c1 :: et)) = ctreeMem t₁ ∧
      (fun et => ctreeMem (.node t₁ t₂ t₃) (c2 :: et)) = ctreeMem t₂ ∧
      (fun et => ctreeMem (.node t₁ t₂ t₃) (c3 :: et)) = ctreeMem t₃ := ⟨rfl, rfl, rfl⟩

private theorem gtr_mem_split_aux (s : GramSymbol) (w : Chromogram) (r : GtreeRestriction) :
    ∀ r₀ r₁ r₂ r₃, gtrMem (gtrSplit (gtrSel s) r₀ r₁ r₂ r₃ r) w =
      (gtrMem (gtrSel s r₀ r₁ r₂ r₃) w || gtrMem r (s :: w)) := by
  induction r with
  | nil => intro r₀ r₁ r₂ r₃; simp [gtrSplit, gtrMem]
  | cons bs t r ih =>
    intro r₀ r₁ r₂ r₃
    cases t with
    | node t₁ t₂ t₃ =>
      obtain ⟨e₁, e₂, e₃⟩ := ctreeMem_node_fun t₁ t₂ t₃
      rw [gtr_split_some, ih]
      cases s <;> cases bs <;>
        simp only [gtrSel, gtrMem, gtr_mem_cons, hasMatch, e₁, e₂, e₃,
          Bool.or_comm, Bool.or_left_comm, Bool.false_or]
    | leaf lf =>
      rw [show gtrSplit (gtrSel s) r₀ r₁ r₂ r₃ (.cons bs (.leaf lf) r) =
        gtrSplit (gtrSel s) r₀ r₁ r₂ r₃ r from rfl, ih]
      simp [gtrMem, hasMatch_nonnode (t := .leaf lf) (by simp)]
    | empty =>
      rw [show gtrSplit (gtrSel s) r₀ r₁ r₂ r₃ (.cons bs .empty r) =
        gtrSplit (gtrSel s) r₀ r₁ r₂ r₃ r from rfl, ih]
      simp [gtrMem, hasMatch_nonnode (t := .empty) (by simp)]

theorem gtr_mem_gsplit (r : GtreeRestriction) (s : GramSymbol) (w : Chromogram) :
    gtrMem r (s :: w) = gtrMem (gsplit r s) w := by
  rw [gsplit, gtr_mem_split_aux]
  cases s <;> simp [gtrSel, gtrMem]

/-- **Matching `[gpush]`** (Gonthier's `gtr_match0`): some pair of the restriction has a node
whose `c2` or `c3` subtree is a leaf. -/
def gtrMatch0 : GtreeRestriction → Bool
  | .nil => false
  | .cons _ (.node _ (.leaf _) _) _ => true
  | .cons _ (.node _ _ (.leaf _)) _ => true
  | .cons _ _ r' => gtrMatch0 r'

theorem gtr_match0E (r : GtreeRestriction) : gtrMatch0 r = gtrMem r [gpush] := by
  induction r with
  | nil => rfl
  | cons bs t r ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      cases t₂ <;> cases t₃ <;> simp [gtrMatch0, gtrMem, hasMatch, ctreeMem, ih]
    | leaf => simp [gtrMatch0, gtrMem, hasMatch, ctreeMem, ih]
    | empty => simp [gtrMatch0, gtrMem, hasMatch, ih]

/-- **Matching `[gskip]`** (Gonthier's `gtr_match1`): some pair of the restriction has a node
whose `c1` subtree is a leaf. -/
def gtrMatch1 : GtreeRestriction → Bool
  | .nil => false
  | .cons _ (.node (.leaf _) _ _) _ => true
  | .cons _ _ r' => gtrMatch1 r'

theorem gtr_match1E (r : GtreeRestriction) : gtrMatch1 r = gtrMem r [gskip] := by
  induction r with
  | nil => rfl
  | cons bs t r ih =>
    cases t with
    | node t₁ t₂ t₃ => cases t₁ <;> simp [gtrMatch1, gtrMem, hasMatch, ctreeMem, ih]
    | leaf => simp [gtrMatch1, gtrMem, hasMatch, ctreeMem, ih]
    | empty => simp [gtrMatch1, gtrMem, hasMatch, ih]

/-- **Matching `[gpop0]`** (Gonthier's `gtr_match2`): some pair `(bpush0 _, t)` of the restriction
has a node `t` whose `c2` subtree is a leaf, or some pair `(bpush1 _, t)` one whose `c3` subtree
is a leaf. -/
def gtrMatch2 : GtreeRestriction → Bool
  | .nil => false
  | .cons (bpush0 _) (.node _ (.leaf _) _) _ => true
  | .cons (bpush1 _) (.node _ _ (.leaf _)) _ => true
  | .cons _ _ r' => gtrMatch2 r'

theorem gtr_match2E (r : GtreeRestriction) : gtrMatch2 r = gtrMem r [gpop0] := by
  induction r with
  | nil => rfl
  | cons bs t r ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      cases bs <;> cases t₂ <;> cases t₃ <;> simp [gtrMatch2, gtrMem, hasMatch, ctreeMem, ih]
    | leaf => cases bs <;> simp [gtrMatch2, gtrMem, hasMatch, ctreeMem, ih]
    | empty => cases bs <;> simp [gtrMatch2, gtrMem, hasMatch, ih]

/-- **Matching `[gpop1]`** (Gonthier's `gtr_match3`): some pair `(bpush0 _, t)` of the restriction
has a node `t` whose `c3` subtree is a leaf, or some pair `(bpush1 _, t)` one whose `c2` subtree
is a leaf. -/
def gtrMatch3 : GtreeRestriction → Bool
  | .nil => false
  | .cons (bpush0 _) (.node _ _ (.leaf _)) _ => true
  | .cons (bpush1 _) (.node _ (.leaf _) _) _ => true
  | .cons _ _ r' => gtrMatch3 r'

theorem gtr_match3E (r : GtreeRestriction) : gtrMatch3 r = gtrMem r [gpop1] := by
  induction r with
  | nil => rfl
  | cons bs t r ih =>
    cases t with
    | node t₁ t₂ t₃ =>
      cases bs <;> cases t₂ <;> cases t₃ <;> simp [gtrMatch3, gtrMem, hasMatch, ctreeMem, ih]
    | leaf => cases bs <;> simp [gtrMatch3, gtrMem, hasMatch, ctreeMem, ih]
    | empty => cases bs <;> simp [gtrMatch3, gtrMem, hasMatch, ih]

/-- Gonthier's `gtp_0_e`: `⟨leaf0, empty⟩`. -/
def gtp_0_e : GtreePair := ⟨.leaf0, .empty⟩
/-- Gonthier's `gtp_1_e`: `⟨leaf1, empty⟩`. -/
def gtp_1_e : GtreePair := ⟨.leaf1, .empty⟩
/-- Gonthier's `gtp_2_e`: `⟨leaf2, empty⟩`. -/
def gtp_2_e : GtreePair := ⟨.leaf2, .empty⟩
/-- Gonthier's `gtp_3_e`: `⟨leaf3, empty⟩`. -/
def gtp_3_e : GtreePair := ⟨.leaf3, .empty⟩
/-- Gonthier's `gtp_01_e`: `⟨leaf01, empty⟩`. -/
def gtp_01_e : GtreePair := ⟨.leaf01, .empty⟩
/-- Gonthier's `gtp_12_e`: `⟨leaf12, empty⟩`. -/
def gtp_12_e : GtreePair := ⟨.leaf12, .empty⟩
/-- Gonthier's `gtp_13_e`: `⟨leaf13, empty⟩`. -/
def gtp_13_e : GtreePair := ⟨.leaf13, .empty⟩
/-- Gonthier's `gtp_23_e`: `⟨leaf23, empty⟩`. -/
def gtp_23_e : GtreePair := ⟨.leaf23, .empty⟩
/-- Gonthier's `gtp_e_0`: `⟨empty, leaf0⟩`. -/
def gtp_e_0 : GtreePair := ⟨.empty, .leaf0⟩
/-- Gonthier's `gtp_e_1`: `⟨empty, leaf1⟩`. -/
def gtp_e_1 : GtreePair := ⟨.empty, .leaf1⟩
/-- Gonthier's `gtp_e_2`: `⟨empty, leaf2⟩`. -/
def gtp_e_2 : GtreePair := ⟨.empty, .leaf2⟩
/-- Gonthier's `gtp_e_3`: `⟨empty, leaf3⟩`. -/
def gtp_e_3 : GtreePair := ⟨.empty, .leaf3⟩
/-- Gonthier's `gtp_e_01`: `⟨empty, leaf01⟩`. -/
def gtp_e_01 : GtreePair := ⟨.empty, .leaf01⟩
/-- Gonthier's `gtp_e_12`: `⟨empty, leaf12⟩`. -/
def gtp_e_12 : GtreePair := ⟨.empty, .leaf12⟩
/-- Gonthier's `gtp_e_13`: `⟨empty, leaf13⟩`. -/
def gtp_e_13 : GtreePair := ⟨.empty, .leaf13⟩
/-- Gonthier's `gtp_e_23`: `⟨empty, leaf23⟩`. -/
def gtp_e_23 : GtreePair := ⟨.empty, .leaf23⟩
/-- Gonthier's `gtp_0_1`: `⟨leaf0, leaf1⟩`. -/
def gtp_0_1 : GtreePair := ⟨.leaf0, .leaf1⟩
/-- Gonthier's `gtp_1_0`: `⟨leaf1, leaf0⟩`. -/
def gtp_1_0 : GtreePair := ⟨.leaf1, .leaf0⟩
/-- Gonthier's `gtp_1_2`: `⟨leaf1, leaf2⟩`. -/
def gtp_1_2 : GtreePair := ⟨.leaf1, .leaf2⟩
/-- Gonthier's `gtp_2_1`: `⟨leaf2, leaf1⟩`. -/
def gtp_2_1 : GtreePair := ⟨.leaf2, .leaf1⟩
/-- Gonthier's `gtp_1_3`: `⟨leaf1, leaf3⟩`. -/
def gtp_1_3 : GtreePair := ⟨.leaf1, .leaf3⟩
/-- Gonthier's `gtp_3_1`: `⟨leaf3, leaf1⟩`. -/
def gtp_3_1 : GtreePair := ⟨.leaf3, .leaf1⟩
/-- Gonthier's `gtp_2_3`: `⟨leaf2, leaf3⟩`. -/
def gtp_2_3 : GtreePair := ⟨.leaf2, .leaf3⟩
/-- Gonthier's `gtp_3_2`: `⟨leaf3, leaf2⟩`. -/
def gtp_3_2 : GtreePair := ⟨.leaf3, .leaf2⟩

theorem gtree_partition_left (t : Gtree) : gtreePairPartition t ⟨t, .empty⟩ := by
  intro w; cases gtreeMem t w <;> simp

theorem gtree_partition_right (t : Gtree) : gtreePairPartition t ⟨.empty, t⟩ := by
  intro w; cases gtreeMem t w <;> simp

/-- **Restriction** (Gonthier's `gtree_restrict`): `gtreeRestrict t r` is the partition of `t`
whose first component holds the chromograms of `t` that match `r` (`gtrMem r`) and whose second
component holds the others: `⟨empty, t⟩` if `r = nil`; on a node, the pairs of the four subtrees
restricted by `gsplit r s`, recombined by `gtreeConsPairs`; on a leaf, the split of its one or two
chromograms decided by `gtrMatch0` … `gtrMatch3`. -/
def gtreeRestrict : Gtree → GtreeRestriction → GtreePair
  | t, .nil => ⟨.empty, t⟩
  | .node t₀ t₁ t₂ t₃, r =>
    gtrSplit (fun r₀ r₁ r₂ r₃ => gtreeConsPairs (.node t₀ t₁ t₂ t₃) (gtreeRestrict t₀ r₀)
      (gtreeRestrict t₁ r₁) (gtreeRestrict t₂ r₂) (gtreeRestrict t₃ r₃)) .nil .nil .nil .nil r
  | .leaf0, r => if gtrMatch0 r then gtp_0_e else gtp_e_0
  | .leaf1, r => if gtrMatch1 r then gtp_1_e else gtp_e_1
  | .leaf2, r => if gtrMatch2 r then gtp_2_e else gtp_e_2
  | .leaf3, r => if gtrMatch3 r then gtp_3_e else gtp_e_3
  | .leaf01, r =>
    if gtrMatch0 r then (if gtrMatch1 r then gtp_01_e else gtp_0_1)
    else if gtrMatch1 r then gtp_1_0 else gtp_e_01
  | .leaf12, r =>
    if gtrMatch1 r then (if gtrMatch2 r then gtp_12_e else gtp_1_2)
    else if gtrMatch2 r then gtp_2_1 else gtp_e_12
  | .leaf13, r =>
    if gtrMatch1 r then (if gtrMatch3 r then gtp_13_e else gtp_1_3)
    else if gtrMatch3 r then gtp_3_1 else gtp_e_13
  | .leaf23, r =>
    if gtrMatch2 r then (if gtrMatch3 r then gtp_23_e else gtp_2_3)
    else if gtrMatch3 r then gtp_3_2 else gtp_e_23
  | .empty, _ => emptyGtreePair

private theorem gtreeRestrict_nil (t : Gtree) : gtreeRestrict t .nil = ⟨.empty, t⟩ := by
  cases t <;> rfl

private theorem gtreeRestrict_node (t₀ t₁ t₂ t₃ : Gtree) (r : GtreeRestriction) :
    gtreeRestrict (.node t₀ t₁ t₂ t₃) r =
      gtreeConsPairs (.node t₀ t₁ t₂ t₃) (gtreeRestrict t₀ (gsplit r gpush))
        (gtreeRestrict t₁ (gsplit r gskip)) (gtreeRestrict t₂ (gsplit r gpop0))
        (gtreeRestrict t₃ (gsplit r gpop1)) := by
  cases r with
  | nil =>
    simp only [gtreeRestrict_nil, gsplit, gtrSplit, gtrSel, gtreeConsPairs, gtree_empty4P]
    simp
  | cons bs t r => exact gtr_split_eq _ _

theorem gtree_restrict_partition (t : Gtree) (r : GtreeRestriction) :
    gtreePairPartition t (gtreeRestrict t r) := by
  induction t generalizing r with
  | node t₀ t₁ t₂ t₃ ih₀ ih₁ ih₂ ih₃ =>
    rw [gtreeRestrict_node]
    exact gtree_cons_pairs_partition (ih₀ _) (ih₁ _) (ih₂ _) (ih₃ _)
  | empty => cases r <;> exact gtree_partition_left _
  | _ =>
    cases r with
    | nil => exact gtree_partition_right _
    | cons bs ct r =>
      simp only [gtreeRestrict]
      split_ifs <;> intro w <;> rcases w with _ | ⟨s, _ | ⟨s', w⟩⟩ <;>
        first | rfl | (cases s <;> rfl)

theorem gtree_mem0_restrict (t : Gtree) (r : GtreeRestriction) (w : Chromogram) :
    gtreeMem (gtreePairSub (gtreeRestrict t r) false) w = (gtreeMem t w && gtrMem r w) := by
  induction t generalizing r w with
  | node t₀ t₁ t₂ t₃ ih₀ ih₁ ih₂ ih₃ =>
    rw [gtreeRestrict_node, gtree_mem0_cons_pairs (gtree_restrict_partition _ _)
      (gtree_restrict_partition _ _) (gtree_restrict_partition _ _)
      (gtree_restrict_partition _ _)]
    rcases w with _ | ⟨s, w⟩
    · rfl
    · rw [gtr_mem_gsplit]
      cases s
      · exact ih₀ _ _
      · exact ih₁ _ _
      · exact ih₂ _ _
      · exact ih₃ _ _
  | empty => cases r <;> simp [gtreeRestrict, gtreePairSub, emptyGtreePair]
  | _ =>
    cases r with
    | nil => simp [gtreeRestrict, gtreePairSub, gtrMem]
    | cons bs ct r =>
      simp only [gtreeRestrict, gtr_match0E, gtr_match1E, gtr_match2E, gtr_match3E]
      rcases w with _ | ⟨s, _ | ⟨s', w⟩⟩
      · split_ifs <;> rfl
      · cases s <;> split_ifs <;> simp_all [gtreePairSub, gtreeMem, gtp_0_e, gtp_1_e, gtp_2_e,
          gtp_3_e, gtp_01_e, gtp_12_e, gtp_13_e, gtp_23_e, gtp_e_0, gtp_e_1, gtp_e_2, gtp_e_3,
          gtp_e_01, gtp_e_12, gtp_e_13, gtp_e_23, gtp_0_1, gtp_1_0, gtp_1_2, gtp_2_1, gtp_1_3,
          gtp_3_1, gtp_2_3, gtp_3_2]
      · split_ifs <;> cases s <;> rfl

end MetaMathlibExt.FourColor
