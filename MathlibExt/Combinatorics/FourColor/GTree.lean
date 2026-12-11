/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/gtree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Chromogram

/-!
# Chromogram trees

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`gtree.v`).

Sets of partial chromograms are stored as 4-way trees, much like partial edge traces are stored in
colour trees; unlike colour trees, chromogram trees never record multiplicities. A node stores the
partial chromograms that follow `gpush`, `gskip`, `gpop0` and `gpop1`, in this order, and eight
leaf constructors stand for the sets of one-symbol chromograms that occur at the bottom of a tree.

## Main definitions

* `MetaMathlibExt.FourColor.Gtree`, `MetaMathlibExt.FourColor.GtreePair`.
* `MetaMathlibExt.FourColor.gtreeMem t w`: `t` contains the partial chromogram `w`.
* `MetaMathlibExt.FourColor.hasMatch bs ct w`: some partial trace satisfying `ct` matches `w`
  in the open chord context `bs`.
* `MetaMathlibExt.FourColor.matchCount st bs et`, `MetaMathlibExt.FourColor.gtreeSub t bs et`: the
  number of partial chromograms satisfying `st` (in `t`) that match `et` in the context `bs`.
* `MetaMathlibExt.FourColor.gtreeEmpty4`, `MetaMathlibExt.FourColor.gtreeConsPairs`,
  `MetaMathlibExt.FourColor.sgtreePartition`, `MetaMathlibExt.FourColor.gtreePairPartition`.

## Main statements

* `MetaMathlibExt.FourColor.has_matchP`, `MetaMathlibExt.FourColor.match_countP`: the matching
  tests are exact.
* `MetaMathlibExt.FourColor.match_count_partition`: match counts add up over a partition.
* `MetaMathlibExt.FourColor.gtree_cons_pairs_partition`,
  `MetaMathlibExt.FourColor.gtree_mem0_cons_pairs`: the pair constructor builds partitions.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `gtree` (`GtreeNode`, `GtreeLeafX`, `GtreeEmpty`) | `Gtree` (`node`, `leafX`, `empty`) |
| `gtree_empty`, `gtree_mem` | `gtreeEmpty`, `gtreeMem` |
| `spec_ctree`, `spec_gtree` | `SpecCtree`, `SpecGtree` |
| `has_match`, `match_count`, `gtree_sub` | `hasMatch`, `matchCount`, `gtreeSub` |
| `gtree_empty_and`, `gtree_empty4` | `gtreeEmptyAnd`, `gtreeEmpty4` |
| `gtree_pair` (`GtreePair`), `empty_gtree_pair` | `GtreePair` (`mk`), `emptyGtreePair` |
| `gtree_pair_sub`, `sgtree_partition` | `gtreePairSub`, `sgtreePartition` |
| `gtree_pair_partition`, `gtree_cons_pairs` | `gtreePairPartition`, `gtreeConsPairs` |
| each lemma `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm GramSymbol BitStack

/-- **Chromogram trees** (Gonthier's `gtree`): `node t₀ t₁ t₂ t₃` stores in `t₀`, `t₁`, `t₂`,
`t₃` the partial chromograms that follow `gpush`, `gskip`, `gpop0`, `gpop1` respectively;
`leaf0`, `leaf1`, `leaf2`, `leaf3` store the one-symbol chromograms `[gpush]`, `[gskip]`,
`[gpop0]`, `[gpop1]`; `leafIJ` stores the two chromograms of `leafI` and `leafJ`; and `empty`
stores nothing. -/
inductive Gtree where
  /-- A node, with the subtrees after `gpush`, `gskip`, `gpop0` and `gpop1`. -/
  | node (t₀ t₁ t₂ t₃ : Gtree)
  /-- The set `{[gpush]}`. -/
  | leaf0
  /-- The set `{[gskip]}`. -/
  | leaf1
  /-- The set `{[gpop0]}`. -/
  | leaf2
  /-- The set `{[gpop1]}`. -/
  | leaf3
  /-- The set `{[gpush], [gskip]}`. -/
  | leaf01
  /-- The set `{[gskip], [gpop0]}`. -/
  | leaf12
  /-- The set `{[gskip], [gpop1]}`. -/
  | leaf13
  /-- The set `{[gpop0], [gpop1]}`. -/
  | leaf23
  /-- The empty set. -/
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- **Empty test** (Gonthier's `gtree_empty`): `gtreeEmpty t = true` if and only if
`t = empty`. -/
def gtreeEmpty : Gtree → Bool
  | .empty => true
  | _ => false

theorem gtree_emptyP {t : Gtree} : gtreeEmpty t = true ↔ t = .empty := by
  cases t <;> simp [gtreeEmpty]

/-- **Membership** (Gonthier's `gtree_mem`): `gtreeMem t w` follows `w` down the nodes of `t`
(taking the subtree for each symbol) and accepts when the remaining one-symbol chromogram is in the
leaf reached. -/
def gtreeMem : Gtree → Chromogram → Bool
  | .node t₀ _ _ _, gpush :: w => gtreeMem t₀ w
  | .node _ t₁ _ _, gskip :: w => gtreeMem t₁ w
  | .node _ _ t₂ _, gpop0 :: w => gtreeMem t₂ w
  | .node _ _ _ t₃, gpop1 :: w => gtreeMem t₃ w
  | .leaf0, [gpush] => true
  | .leaf1, [gskip] => true
  | .leaf2, [gpop0] => true
  | .leaf3, [gpop1] => true
  | .leaf01, [gpush] => true
  | .leaf01, [gskip] => true
  | .leaf12, [gskip] => true
  | .leaf12, [gpop0] => true
  | .leaf13, [gskip] => true
  | .leaf13, [gpop1] => true
  | .leaf23, [gpop0] => true
  | .leaf23, [gpop1] => true
  | _, _ => false

/-- **Colour tree specifications** (Gonthier's `spec_ctree`): predicates on partial traces. -/
abbrev SpecCtree := Colseq → Bool

/-- **Matching test** (Gonthier's `has_match`): `hasMatch bs ct w = true` if and only if some
partial trace `et` with `ct et` matches `w` in the open chord context `bs`
(`matchpg bs et w`); it is computed along `w`, following the colours `matchpg` allows for each
symbol: `c2` or `c3` for `gpush`, `c1` for `gskip`, and for `gpop0`/`gpop1` the colour equal
to/different from the one recorded on top of `bs`. -/
def hasMatch : BitStack → SpecCtree → Chromogram → Bool
  | _, ct, [] => ct []
  | bs, ct, gpush :: w =>
    hasMatch (bpush0 bs) (fun et => ct (c2 :: et)) w ||
      hasMatch (bpush1 bs) (fun et => ct (c3 :: et)) w
  | bs, ct, gskip :: w => hasMatch bs (fun et => ct (c1 :: et)) w
  | bpush0 bs, ct, gpop0 :: w => hasMatch bs (fun et => ct (c2 :: et)) w
  | bpush1 bs, ct, gpop0 :: w => hasMatch bs (fun et => ct (c3 :: et)) w
  | bpush0 bs, ct, gpop1 :: w => hasMatch bs (fun et => ct (c3 :: et)) w
  | bpush1 bs, ct, gpop1 :: w => hasMatch bs (fun et => ct (c2 :: et)) w
  | bstack0, _, gpop0 :: _ => false
  | bstack0, _, gpop1 :: _ => false

/-- **Chromogram tree specifications** (Gonthier's `spec_gtree`): predicates on partial
chromograms. -/
abbrev SpecGtree := Chromogram → Bool

/-- **Match counts** (Gonthier's `match_count`): `matchCount st bs et` is the number of partial
chromograms `w` with `st w` and `matchpg bs et w`, computed along `et`: `c0` matches nothing, `c1`
matches `gskip`, and `c2`/`c3` match `gpush` and, when a chord is open, the closing symbol that
`matchpg` allows. -/
def matchCount : SpecGtree → BitStack → Colseq → ℕ
  | st, _, [] => if st [] then 1 else 0
  | _, _, c0 :: _ => 0
  | st, bs, c1 :: et => matchCount (fun w => st (gskip :: w)) bs et
  | st, bs, c2 :: et =>
    matchCount (fun w => st (gpush :: w)) (bpush0 bs) et +
      match bs with
      | bstack0 => 0
      | bpush0 bs' => matchCount (fun w => st (gpop0 :: w)) bs' et
      | bpush1 bs' => matchCount (fun w => st (gpop1 :: w)) bs' et
  | st, bs, c3 :: et =>
    matchCount (fun w => st (gpush :: w)) (bpush1 bs) et +
      match bs with
      | bstack0 => 0
      | bpush0 bs' => matchCount (fun w => st (gpop1 :: w)) bs' et
      | bpush1 bs' => matchCount (fun w => st (gpop0 :: w)) bs' et

/-- **Tree match counts** (Gonthier's `gtree_sub`): `gtreeSub t = matchCount (gtreeMem t)`. -/
def gtreeSub (t : Gtree) : BitStack → Colseq → ℕ := matchCount (gtreeMem t)

/-! ### Exactness of the matching tests -/

private theorem matchpg_cons_cons (bs : BitStack) (e : Color) (et : Colseq) (s : GramSymbol)
    (w : Chromogram) :
    matchpg bs (e :: et) (s :: w) =
      match e, s, bs with
      | c1, .gskip, _ => matchpg bs et w
      | c2, .gpush, _ => matchpg (.bpush0 bs) et w
      | c2, .gpop0, .bpush0 bs' => matchpg bs' et w
      | c2, .gpop1, .bpush1 bs' => matchpg bs' et w
      | c3, .gpop0, .bpush1 bs' => matchpg bs' et w
      | c3, .gpush, _ => matchpg (.bpush1 bs) et w
      | c3, .gpop1, .bpush0 bs' => matchpg bs' et w
      | _, _, _ => false := rfl

@[simp] private theorem matchpg_nil_nil (bs : BitStack) : matchpg bs [] [] = true := rfl

@[simp] private theorem matchpg_nil_cons (bs : BitStack) (s : GramSymbol) (w : Chromogram) :
    matchpg bs [] (s :: w) = false := rfl

@[simp] private theorem matchpg_cons_nil (bs : BitStack) (e : Color) (et : Colseq) :
    matchpg bs (e :: et) [] = false := rfl

theorem has_matchP (bs : BitStack) (ct : SpecCtree) (w : Chromogram) :
    hasMatch bs ct w = true ↔ ∃ et, ct et = true ∧ matchpg bs et w = true := by
  induction w generalizing bs ct with
  | nil =>
    constructor
    · exact fun h => ⟨[], h, rfl⟩
    · rintro ⟨_ | ⟨e, et⟩, h₁, h₂⟩
      · exact h₁
      · simp at h₂
  | cons s w ih =>
    constructor
    · intro h
      cases s <;> cases bs <;> simp only [hasMatch, Bool.or_eq_true, ih] at h <;>
        first
        | (rcases h with ⟨et, h₁, h₂⟩ | ⟨et, h₁, h₂⟩
           · exact ⟨c2 :: et, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
           · exact ⟨c3 :: et, h₁, by rw [matchpg_cons_cons]; exact h₂⟩)
        | (obtain ⟨et, h₁, h₂⟩ := h
           first
           | exact ⟨c1 :: et, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
           | exact ⟨c2 :: et, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
           | exact ⟨c3 :: et, h₁, by rw [matchpg_cons_cons]; exact h₂⟩)
        | exact absurd h (by simp)
    · rintro ⟨_ | ⟨e, et⟩, h₁, h₂⟩
      · simp at h₂
      · rw [matchpg_cons_cons] at h₂
        cases s <;> cases e <;> cases bs <;> simp only [Bool.false_eq_true] at h₂ <;>
          simp only [hasMatch, Bool.or_eq_true, ih] <;>
          first
          | exact ⟨et, h₁, h₂⟩
          | exact Or.inl ⟨et, h₁, h₂⟩
          | exact Or.inr ⟨et, h₁, h₂⟩

theorem match_countP (st : SpecGtree) (bs : BitStack) (et : Colseq) :
    matchCount st bs et ≠ 0 ↔ ∃ w, st w = true ∧ matchpg bs et w = true := by
  induction et generalizing st bs with
  | nil =>
    constructor
    · intro h
      refine ⟨[], ?_, rfl⟩
      by_contra h'
      simp [matchCount, h'] at h
    · rintro ⟨_ | ⟨s, w⟩, h₁, h₂⟩
      · simp [matchCount, h₁]
      · simp at h₂
  | cons e et ih =>
    constructor
    · intro h
      cases e with
      | c0 => exact absurd rfl h
      | c1 =>
        obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 h
        exact ⟨gskip :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
      | c2 =>
        simp only [matchCount] at h
        by_cases hp : matchCount (fun w => st (gpush :: w)) (bpush0 bs) et = 0
        · rw [hp, Nat.zero_add] at h
          cases bs with
          | bstack0 => exact absurd rfl h
          | bpush0 bs =>
            obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 h
            exact ⟨gpop0 :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
          | bpush1 bs =>
            obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 h
            exact ⟨gpop1 :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
        · obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 hp
          exact ⟨gpush :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
      | c3 =>
        simp only [matchCount] at h
        by_cases hp : matchCount (fun w => st (gpush :: w)) (bpush1 bs) et = 0
        · rw [hp, Nat.zero_add] at h
          cases bs with
          | bstack0 => exact absurd rfl h
          | bpush0 bs =>
            obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 h
            exact ⟨gpop1 :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
          | bpush1 bs =>
            obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 h
            exact ⟨gpop0 :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
        · obtain ⟨w, h₁, h₂⟩ := (ih _ _).1 hp
          exact ⟨gpush :: w, h₁, by rw [matchpg_cons_cons]; exact h₂⟩
    · rintro ⟨_ | ⟨s, w⟩, h₁, h₂⟩
      · simp at h₂
      · rw [matchpg_cons_cons] at h₂
        have key : ∀ st' bs', st' w = true → matchpg bs' et w = true →
            matchCount st' bs' et ≠ 0 := fun st' bs' h₁ h₂ => (ih st' bs').2 ⟨w, h₁, h₂⟩
        cases s <;> cases e <;> cases bs <;> simp only [Bool.false_eq_true] at h₂ <;>
          simp only [matchCount, ne_eq, Nat.add_eq_zero_iff, not_and_or] <;>
          first
          | exact key _ _ h₁ h₂
          | exact Or.inl (key _ _ h₁ h₂)
          | exact Or.inr (key _ _ h₁ h₂)

/-! ### Interlocked emptiness tests and pairs -/

/-- Gonthier's `gtree_empty_and`: `gtreeEmptyAnd t b = (gtreeEmpty t && b)`, written so that it
is strict in `t`. -/
def gtreeEmptyAnd : Gtree → Bool → Bool
  | _, false => false
  | .empty, true => true
  | _, _ => false

theorem gtree_empty_and_spec (t : Gtree) (b : Bool) :
    gtreeEmptyAnd t b = (gtreeEmpty t && b) := by
  cases b <;> cases t <;> rfl

/-- **Empty nodes** (Gonthier's `gtree_empty4`): `gtreeEmpty4 t = true` if and only if
`t = node empty empty empty empty`; the test is strict in all four subtrees. -/
def gtreeEmpty4 : Gtree → Bool
  | .node t₀ t₁ t₂ t₃ =>
    gtreeEmptyAnd t₀ (gtreeEmptyAnd t₁ (gtreeEmptyAnd t₂ (gtreeEmpty t₃)))
  | _ => false

theorem gtree_empty4P {t₀ t₁ t₂ t₃ : Gtree} :
    gtreeEmpty4 (.node t₀ t₁ t₂ t₃) = true ↔
      t₀ = .empty ∧ t₁ = .empty ∧ t₂ = .empty ∧ t₃ = .empty := by
  simp only [gtreeEmpty4, gtree_empty_and_spec, Bool.and_eq_true, gtree_emptyP]

/-- **Pairs of chromogram trees** (Gonthier's `gtree_pair`): a monomorphic type equivalent to
`Gtree × Gtree`, `⟨t₀, t₁⟩`; the return type of the restriction operation. -/
structure GtreePair where
  /-- The component selected by `false`. -/
  fst : Gtree
  /-- The component selected by `true`. -/
  snd : Gtree
  deriving DecidableEq, Repr, Inhabited

/-- **The empty pair** (Gonthier's `empty_gtree_pair`): `⟨empty, empty⟩`. -/
def emptyGtreePair : GtreePair := ⟨.empty, .empty⟩

/-- **Pair components** (Gonthier's `gtree_pair_sub`): `gtreePairSub ⟨t₀, t₁⟩ b` is `t₁` if `b`
and `t₀` otherwise. -/
def gtreePairSub : GtreePair → Bool → Gtree
  | ⟨t₀, _⟩, false => t₀
  | ⟨_, t₁⟩, true => t₁

/-- **Partitions of specifications** (Gonthier's `sgtree_partition`): `st'` and `st''` partition
`st`, that is for every `w`, `(if st w then st' w == st'' w else st' w || st'' w) = false`:
exactly one of `st' w`, `st'' w` holds when `st w` does, and neither otherwise. -/
def sgtreePartition (st st' st'' : SpecGtree) : Prop :=
  ∀ w, (if st w then st' w == st'' w else st' w || st'' w) = false

/-- **Partition pairs** (Gonthier's `gtree_pair_partition`): the components of `⟨t₀, t₁⟩`
partition `t`, that is `sgtreePartition (gtreeMem t) (gtreeMem t₀) (gtreeMem t₁)`. -/
def gtreePairPartition (t : Gtree) : GtreePair → Prop
  | ⟨t₀, t₁⟩ => sgtreePartition (gtreeMem t) (gtreeMem t₀) (gtreeMem t₁)

theorem match_count_0 {st : SpecGtree} (hst : ∀ w, st w = false) (bs : BitStack) (et : Colseq) :
    matchCount st bs et = 0 := by
  induction et generalizing st bs with
  | nil => simp [matchCount, hst]
  | cons e et ih =>
    cases e with
    | c0 => rfl
    | c1 => exact ih (fun w => hst _) bs
    | c2 => cases bs <;> simp [matchCount, ih (fun w => hst _)]
    | c3 => cases bs <;> simp [matchCount, ih (fun w => hst _)]

@[simp] theorem gtree_mem_empty (w : Chromogram) : gtreeMem .empty w = false := by
  cases w <;> rfl

@[simp] theorem gtree_sub_empty (bs : BitStack) (et : Colseq) : gtreeSub .empty bs et = 0 :=
  match_count_0 gtree_mem_empty bs et

@[simp] theorem gtree_mem_nil (t : Gtree) : gtreeMem t [] = false := by
  cases t <;> rfl

theorem gtree_sub_node_0 (bs : BitStack) (t₀ t₁ t₂ t₃ : Gtree) {et : Colseq}
    (h : et.length - 1 = 0) : gtreeSub (.node t₀ t₁ t₂ t₃) bs et = 0 := by
  rcases et with _ | ⟨e, _ | ⟨e', et⟩⟩
  · rfl
  · cases e <;> cases bs <;> simp [gtreeSub, matchCount, gtreeMem]
  · simp at h

theorem match_count_eq {st st' : SpecGtree} (h : ∀ w, st w = st' w) :
    matchCount st = matchCount st' := by
  rw [show st = st' from funext h]

theorem match_count_partition {st st' st'' : SpecGtree} (h : sgtreePartition st st' st'')
    (bs : BitStack) (et : Colseq) :
    matchCount st bs et = matchCount st' bs et + matchCount st'' bs et := by
  induction et generalizing st st' st'' bs with
  | nil =>
    have := h []
    simp only [matchCount]
    cases h₁ : st [] <;> cases h₂ : st' [] <;> cases h₃ : st'' [] <;> simp_all
  | cons e et ih =>
    have h' : ∀ s, sgtreePartition (fun w => st (s :: w)) (fun w => st' (s :: w))
        (fun w => st'' (s :: w)) := fun s w => h (s :: w)
    cases e with
    | c0 => rfl
    | c1 => exact ih (h' _) bs
    | c2 =>
      cases bs <;> simp only [matchCount, ih (h' gpush), ih (h' gpop0), ih (h' gpop1)] <;> omega
    | c3 =>
      cases bs <;> simp only [matchCount, ih (h' gpush), ih (h' gpop0), ih (h' gpop1)] <;> omega

/-- **Pairs of nodes** (Gonthier's `gtree_cons_pairs`): from pairs `⟨t'ᵢ, t''ᵢ⟩` partitioning
the subtrees of `t = node t₀ t₁ t₂ t₃`, the pair `⟨node t'₀ t'₁ t'₂ t'₃, node t''₀ t''₁ t''₂ t''₃⟩`,
except that an empty first (second) node is replaced by `empty` and the other one by `t`
itself. -/
def gtreeConsPairs (t : Gtree) (pt₀ pt₁ pt₂ pt₃ : GtreePair) : GtreePair :=
  match pt₀, pt₁, pt₂, pt₃ with
  | ⟨t'₀, t''₀⟩, ⟨t'₁, t''₁⟩, ⟨t'₂, t''₂⟩, ⟨t'₃, t''₃⟩ =>
    let t' := Gtree.node t'₀ t'₁ t'₂ t'₃
    let t'' := Gtree.node t''₀ t''₁ t''₂ t''₃
    if gtreeEmpty4 t' then ⟨t'₀, t⟩ else if gtreeEmpty4 t'' then ⟨t, t''₀⟩ else ⟨t', t''⟩

private theorem sgtreePartition_iff {st st' st'' : SpecGtree} :
    sgtreePartition st st' st'' ↔
      ∀ w, (st' w = true → st w = true) ∧ (st'' w = true → st w = true) ∧
        (st w = true → (st' w = true ↔ st'' w = false)) := by
  refine forall_congr' fun w => ?_
  cases st w <;> cases st' w <;> cases st'' w <;> simp

theorem gtree_cons_pairs_partition {t₀ t₁ t₂ t₃ : Gtree} {pt₀ pt₁ pt₂ pt₃ : GtreePair}
    (h₀ : gtreePairPartition t₀ pt₀) (h₁ : gtreePairPartition t₁ pt₁)
    (h₂ : gtreePairPartition t₂ pt₂) (h₃ : gtreePairPartition t₃ pt₃) :
    gtreePairPartition (.node t₀ t₁ t₂ t₃)
      (gtreeConsPairs (.node t₀ t₁ t₂ t₃) pt₀ pt₁ pt₂ pt₃) := by
  obtain ⟨t'₀, t''₀⟩ := pt₀
  obtain ⟨t'₁, t''₁⟩ := pt₁
  obtain ⟨t'₂, t''₂⟩ := pt₂
  obtain ⟨t'₃, t''₃⟩ := pt₃
  simp only [gtreeConsPairs]
  split
  · rename_i he
    obtain ⟨rfl, -, -, -⟩ := gtree_empty4P.1 he
    intro w; cases h : gtreeMem (.node t₀ t₁ t₂ t₃) w <;> simp
  split
  · rename_i _ he
    obtain ⟨rfl, -, -, -⟩ := gtree_empty4P.1 he
    intro w; cases h : gtreeMem (.node t₀ t₁ t₂ t₃) w <;> simp
  · intro w
    rcases w with _ | ⟨s, w⟩
    · rfl
    · cases s
      exacts [h₀ w, h₁ w, h₂ w, h₃ w]

theorem gtree_mem0_cons_pairs {t₀ t₁ t₂ t₃ : Gtree} {pt₀ pt₁ pt₂ pt₃ : GtreePair}
    (h₀ : gtreePairPartition t₀ pt₀) (h₁ : gtreePairPartition t₁ pt₁)
    (h₂ : gtreePairPartition t₂ pt₂) (h₃ : gtreePairPartition t₃ pt₃) (w : Chromogram) :
    gtreeMem (gtreePairSub (gtreeConsPairs (.node t₀ t₁ t₂ t₃) pt₀ pt₁ pt₂ pt₃) false) w =
      gtreeMem (.node (gtreePairSub pt₀ false) (gtreePairSub pt₁ false)
        (gtreePairSub pt₂ false) (gtreePairSub pt₃ false)) w := by
  obtain ⟨t'₀, t''₀⟩ := pt₀
  obtain ⟨t'₁, t''₁⟩ := pt₁
  obtain ⟨t'₂, t''₂⟩ := pt₂
  obtain ⟨t'₃, t''₃⟩ := pt₃
  simp only [gtreeConsPairs]
  split
  · rename_i he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := gtree_empty4P.1 he
    rcases w with _ | ⟨s, w⟩
    · rfl
    · cases s <;> simp [gtreePairSub, gtreeMem]
  split
  · rename_i _ he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := gtree_empty4P.1 he
    have key : ∀ (u u' : Gtree), gtreePairPartition u ⟨u', .empty⟩ →
        ∀ w, gtreeMem u w = gtreeMem u' w := by
      intro u u' hp w
      have := hp w
      cases h : gtreeMem u w <;> cases h' : gtreeMem u' w <;> simp_all
    rcases w with _ | ⟨s, w⟩
    · rfl
    · cases s
      exacts [key _ _ h₀ w, key _ _ h₁ w, key _ _ h₂ w, key _ _ h₃ w]
  · rfl

end MetaMathlibExt.FourColor
