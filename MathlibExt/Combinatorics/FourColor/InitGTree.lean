/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/initgtree.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.GTree
public import MathlibExt.Combinatorics.FourColor.Dyck

/-!
# The initial chromogram tree

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`initgtree.v`).

The initial (full) chromogram tree for ring size `h` stores all the partial chromograms of length
`h` whose completion is balanced. It is built by dynamic programming, as the initial colour tree:
the `d`-th pair of a table holds the subtrees for a context of `d` open chords, the two components
for an even and an odd parity. Only the length of the tables depends on the ring size. The number
of such chromograms matching a trace is a Dyck number (`match_count_balanced`), which links the
initial chromogram tree to the initial colour tree.

## Main definitions

* `MetaMathlibExt.FourColor.gtreeInitTree h`: the initial chromogram tree for ring size `h`.
* `MetaMathlibExt.FourColor.initGtreeSpec h w`: its membership predicate.
* `MetaMathlibExt.FourColor.GtreeTable`, `MetaMathlibExt.FourColor.gtreeTableSub`,
  `MetaMathlibExt.FourColor.initGtreeH1`, `MetaMathlibExt.FourColor.gtreeMergePairs`,
  `MetaMathlibExt.FourColor.gtreeMergeLine`, `MetaMathlibExt.FourColor.gtreeInitTable`.

## Main statements

* `MetaMathlibExt.FourColor.match_count_balanced`: the number of balanced chromograms of length `h`
  matching a trace `et` of length `h` is `dyck (countCbit1 (ctrace et))` when `c0 ∉ ctrace et`.
* `MetaMathlibExt.FourColor.gtree_mem_init_tree`: the initial tree contains exactly the
  chromograms satisfying `initGtreeSpec h`.

## Gonthier names

| Gonthier | Lean |
| --- | --- |
| `gtree_table`, `gtree_table_sub` | `GtreeTable`, `gtreeTableSub` |
| `init_gtree_h1`, `gtree_merge_pairs` | `initGtreeH1`, `gtreeMergePairs` |
| `gtree_merge_line`, `gtree_init_table` | `gtreeMergeLine`, `gtreeInitTable` |
| `gtree_init_tree`, `init_gtree_spec` | `gtreeInitTree`, `initGtreeSpec` |
| each lemma `X` | the theorem `X` (same name) |

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm GramSymbol BitStack

/-- **Chromogram tree tables** (Gonthier's `gtree_table`): lists of chromogram tree pairs. -/
abbrev GtreeTable := List GtreePair

/-- **The table of height one** (Gonthier's `init_gtree_h1`):
`[⟨leaf01, leaf0⟩, ⟨leaf13, leaf12⟩, ⟨leaf23, leaf23⟩]`, the one-symbol chromograms whose
completion is balanced in a context of `0`, `1`, `2` open chords and even/odd parity. -/
def initGtreeH1 : GtreeTable :=
  [⟨.leaf01, .leaf0⟩, ⟨.leaf13, .leaf12⟩, ⟨.leaf23, .leaf23⟩]

/-- **Merging pairs** (Gonthier's `gtree_merge_pairs`): from `⟨t₀, t₀'⟩`, `⟨t₁, t₁'⟩`, `⟨t₂, t₃⟩`
(the entries for `d + 1`, `d` and `d - 1` open chords), the pair
`⟨node t₀ t₁' t₂ t₃, node t₀' t₁ t₃ t₂⟩` of entries one level higher for `d` open chords. -/
def gtreeMergePairs : GtreePair → GtreePair → GtreePair → GtreePair
  | ⟨t₀, t₀'⟩, ⟨t₁, t₁'⟩, ⟨t₂, t₃⟩ => ⟨.node t₀ t₁' t₂ t₃, .node t₀' t₁ t₃ t₂⟩

/-- **Merging a table** (Gonthier's `gtree_merge_line`): `gtreeMergeLine pt₀ pt₁ pt₂ lpt d` is
`gtreeMergePairs pt₀ pt₁ pt₂` followed by nothing if `d = 0`, by
`[gtreeMergePairs ∅ pt₀ pt₁, gtreeMergePairs ∅ ∅ pt₀]` if `lpt = []`, and by
`gtreeMergeLine pt pt₀ pt₁ lpt' (d - 1)` if `lpt = pt :: lpt'` (`∅` the empty pair). -/
def gtreeMergeLine : GtreePair → GtreePair → GtreePair → GtreeTable → ℕ → GtreeTable
  | pt₀, pt₁, pt₂, _, 0 => [gtreeMergePairs pt₀ pt₁ pt₂]
  | pt₀, pt₁, pt₂, [], _ + 1 =>
    [gtreeMergePairs pt₀ pt₁ pt₂, gtreeMergePairs emptyGtreePair pt₀ pt₁,
      gtreeMergePairs emptyGtreePair emptyGtreePair pt₀]
  | pt₀, pt₁, pt₂, pt :: lpt', d + 1 =>
    gtreeMergePairs pt₀ pt₁ pt₂ :: gtreeMergeLine pt pt₀ pt₁ lpt' d
termination_by structural _ _ _ _ d => d

/-- **Initial tables** (Gonthier's `gtree_init_table`): `gtreeInitTable d 0 = initGtreeH1`, and
`gtreeInitTable d (h + 1)` merges `gtreeInitTable (d + 1) h = pt₁ :: pt₀ :: lpt` as
`gtreeMergeLine pt₀ pt₁ ∅ lpt d` (a shorter table is returned unchanged); it is a table of trees
of height `h + 1` with at least `d + 1` entries. -/
def gtreeInitTable : ℕ → ℕ → GtreeTable
  | _, 0 => initGtreeH1
  | d, h + 1 =>
    match gtreeInitTable (d + 1) h with
    | pt₁ :: pt₀ :: lpt => gtreeMergeLine pt₀ pt₁ emptyGtreePair lpt d
    | tab => tab

/-- **The initial chromogram tree** (Gonthier's `gtree_init_tree`): for `h > 0`, the first
component of the first pair of `gtreeInitTable 0 (h - 1)`; `empty` otherwise. -/
def gtreeInitTree (h : ℕ) : Gtree :=
  match h, gtreeInitTable 0 (h - 1) with
  | _ + 1, ⟨t, _⟩ :: _ => t
  | _, _ => .empty

/-- **Specification of the initial tree** (Gonthier's `init_gtree_spec`):
`initGtreeSpec h w = (|w| = h) && gramBalanced 0 false (cgram 0 false w)`, the partial chromograms
of length `h` whose completion is balanced. -/
def initGtreeSpec (h : ℕ) (w : Chromogram) : Bool :=
  (w.length == h) && gramBalanced 0 false (cgram 0 false w)

/-- **Table entries** (Gonthier's `gtree_table_sub`): `gtreeTableSub tab d b` is component `b` of
the `d`-th pair of `tab`, and `empty` when `d` is out of range. -/
def gtreeTableSub : GtreeTable → ℕ → Bool → Gtree
  | [], _ => fun _ => .empty
  | pt :: _, 0 => gtreePairSub pt
  | _ :: tab, n + 1 => gtreeTableSub tab n

/-! ### The Dyck count of balanced chromograms -/

/-- The parity of the length of a list of bits. -/
private def oddLength (lb : List Bool) : Bool := lb.foldr (fun _ b => !b) false

/-- The exclusive or of a list of bits. -/
private def xorAll (lb : List Bool) : Bool := lb.foldr (· ^^ ·) false

private theorem countCbit1_cons' (c : Color) (l : Colseq) :
    countCbit1 (c :: l) = (cbit1 c).toNat + countCbit1 l := rfl

private theorem ofList_cons_false (lb : List Bool) :
    BitStack.ofList (false :: lb) = .bpush0 (BitStack.ofList lb) := rfl

private theorem ofList_cons_true (lb : List Bool) :
    BitStack.ofList (true :: lb) = .bpush1 (BitStack.ofList lb) := rfl

/-- The specification of the balanced completions in a context of `d` open chords and parity
`b`, among chromograms of length `h`. -/
private def bspec (h d : ℕ) (b : Bool) (w : Chromogram) : Bool :=
  decide (w.length = h) && gramBalanced d b (cgram d b w)

private theorem bspec_gskip (h d : ℕ) (b : Bool) :
    (fun w => bspec (h + 1) d b (gskip :: w)) = bspec h d (!b) := by
  funext w; simp [bspec, cgram, gramBalanced]

private theorem bspec_gpush (h d : ℕ) (b : Bool) :
    (fun w => bspec (h + 1) d b (gpush :: w)) = bspec h (d + 1) b := by
  funext w; simp [bspec, cgram, gramBalanced]

private theorem bspec_gpop0 (h d : ℕ) (b : Bool) :
    (fun w => bspec (h + 1) (d + 1) b (gpop0 :: w)) = bspec h d b := by
  funext w; simp [bspec, cgram, gramBalanced]

private theorem bspec_gpop1 (h d : ℕ) (b : Bool) :
    (fun w => bspec (h + 1) (d + 1) b (gpop1 :: w)) = bspec h d (!b) := by
  funext w; simp [bspec, cgram, gramBalanced]

private theorem match_count_cons_0 {st : SpecGtree} (hst : ∀ s w, st (s :: w) = false)
    (bs : BitStack) (e : Color) (et : Colseq) : matchCount st bs (e :: et) = 0 := by
  cases e <;> cases bs <;> simp [matchCount, match_count_0 (hst _)]

private theorem match_count_balanced_aux (et : Colseq) :
    ∀ (h : ℕ) (c : Color) (lb : List Bool) (b₀ : Bool),
      cbit0 c = (b₀ ^^ xorAll lb) → cbit1 c = oddLength lb →
      matchCount (bspec h lb.length b₀) (BitStack.ofList lb) et =
        if et.length = h ∧ c0 ∉ et ++ [c + sumt et] then
          genDyck (lb.length + 1) (countCbit1 (et ++ [c + sumt et]))
        else 0 := by
  induction et with
  | nil =>
    intro h c lb b₀ h0 h1
    simp only [matchCount, List.length_nil, List.nil_append, sumt_nil, add_zero, bspec]
    rcases lb with _ | ⟨b, lb⟩
    · have hc : c = ccons false b₀ := by
        rw [← ccons_cbits c, h1, h0]; simp [oddLength, xorAll]
      subst hc
      cases b₀ <;> rcases h with _ | h <;>
        simp [cgram, gramBalanced, ccons, countCbit1, cbit1, genDyck, -c0_eq_zero]
    · rcases lb with _ | ⟨b', lb⟩
      · have hc1 : cbit1 c = true := by rw [h1]; rfl
        have hc : (0 : Color) ≠ c := by rintro rfl; simp [cbit1] at hc1
        have hcnt : countCbit1 [c] = 1 := by simp [countCbit1, hc1]
        cases b₀ <;> rcases h with _ | h <;>
          simp [cgram, gramBalanced, hcnt, hc, genDyck]
      · have hcnt : countCbit1 [c] ≤ 1 := by
          cases c <;> simp [countCbit1, cbit1]
        have hg : genDyck (lb.length + 2 + 1) (countCbit1 [c]) = 0 :=
          genDyck_max (by simp at hcnt ⊢; omega)
        cases b₀ <;> simp [cgram, gramBalanced, hg]
  | cons e et ih =>
    intro h c lb b₀ h0 h1
    rcases h with _ | h
    · rw [match_count_cons_0 (fun s w => by simp [bspec])]
      simp
    have hsum : c + sumt (e :: et) = (e + c) + sumt et := by
      rw [sumt_cons, ← add_assoc, add_comm c e]
    simp only [hsum, List.cons_append, List.length_cons, Nat.add_right_cancel_iff,
      List.mem_cons, not_or, countCbit1_cons']
    cases e with
    | c0 => simp [matchCount, -c0_eq_zero]
    | c1 =>
      have := ih h (c1 + c) lb (!b₀) (by rw [cbit0_add, h0]; simp [cbit0])
        (by rw [cbit1_add, h1]; simp [cbit1])
      simp only [matchCount, bspec_gskip, this]
      simp [cbit1, -c0_eq_zero]
    | c2 =>
      have hpush := ih h (c2 + c) (false :: lb) b₀
        (by rw [cbit0_add, h0]; simp [cbit0, xorAll])
        (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
      simp only [ofList_cons_false, List.length_cons] at hpush
      simp only [matchCount, bspec_gpush, hpush]
      rcases lb with _ | ⟨b, lb⟩
      · clear ih
        simp only [BitStack.ofList]
        simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ, genDyck_zero_left,
          List.length_nil, Nat.add_zero, Nat.zero_add]
        split_ifs <;> simp_all [-c0_eq_zero]
      · cases b with
        | false =>
          have hpop := ih h (c2 + c) lb b₀
            (by rw [cbit0_add, h0]; simp [cbit0, xorAll])
            (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
          simp only [ofList_cons_false, List.length_cons, bspec_gpop0, hpop]
          clear ih
          simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ]
          split_ifs <;> simp_all [-c0_eq_zero]
        | true =>
          have hpop := ih h (c2 + c) lb (!b₀)
            (by rw [cbit0_add, h0]; simp [cbit0, xorAll])
            (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
          simp only [ofList_cons_true, List.length_cons, bspec_gpop1, hpop]
          clear ih
          simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ]
          split_ifs <;> simp_all [-c0_eq_zero]
    | c3 =>
      have hpush := ih h (c3 + c) (true :: lb) b₀
        (by rw [cbit0_add, h0]; cases b₀ <;> simp [cbit0, xorAll])
        (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
      simp only [ofList_cons_true, List.length_cons] at hpush
      simp only [matchCount, bspec_gpush, hpush]
      rcases lb with _ | ⟨b, lb⟩
      · clear ih
        simp only [BitStack.ofList]
        simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ, genDyck_zero_left,
          List.length_nil, Nat.add_zero, Nat.zero_add]
        split_ifs <;> simp_all [-c0_eq_zero]
      · cases b with
        | false =>
          have hpop := ih h (c3 + c) lb (!b₀)
            (by rw [cbit0_add, h0]; cases b₀ <;> simp [cbit0, xorAll])
            (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
          simp only [ofList_cons_false, List.length_cons, bspec_gpop1, hpop]
          clear ih
          simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ]
          split_ifs <;> simp_all [-c0_eq_zero]
        | true =>
          have hpop := ih h (c3 + c) lb b₀
            (by rw [cbit0_add, h0]; cases b₀ <;> simp [cbit0, xorAll])
            (by rw [cbit1_add, h1]; simp [cbit1, oddLength])
          simp only [ofList_cons_true, List.length_cons, bspec_gpop0, hpop]
          clear ih
          simp only [cbit1, Bool.toNat_true, Nat.add_comm 1, genDyck_succ_succ]
          split_ifs <;> simp_all [-c0_eq_zero]

theorem match_count_balanced (h : ℕ) (et : Colseq) :
    matchCount (initGtreeSpec h) .bstack0 et =
      if et.length = h ∧ c0 ∉ ctrace et then dyck (countCbit1 (ctrace et)) else 0 := by
  have hs : initGtreeSpec h = bspec h 0 false := by
    funext w
    simp only [initGtreeSpec, bspec]
    cases h' : (w.length == h) <;> simp_all
  have := match_count_balanced_aux et h c0 [] false rfl rfl
  rw [hs]
  simpa [ctrace, BitStack.ofList, dyck] using this

/-! ### The initial tree -/

/-- The membership specification of the entry `(dw, bw)` of a table of trees of height `h + 1`. -/
private def entrySpec (h dw : ℕ) (bw : Bool) (w : Chromogram) : Bool :=
  (w.length == h + 1) && gramBalanced dw bw (cgram dw bw w)

@[simp] private theorem gtreeTableSub_nil (n : ℕ) (b : Bool) : gtreeTableSub [] n b = .empty :=
  rfl

private theorem gtreeTableSub_cons_succ (pt : GtreePair) (tab : GtreeTable) (n : ℕ) :
    gtreeTableSub (pt :: tab) (n + 1) = gtreeTableSub tab n := rfl

private theorem gtreePairSub_merge (pt₀ pt₁ pt₂ : GtreePair) (b : Bool) :
    gtreePairSub (gtreeMergePairs pt₀ pt₁ pt₂) b =
      .node (gtreePairSub pt₀ b) (gtreePairSub pt₁ (!b)) (gtreePairSub pt₂ b)
        (gtreePairSub pt₂ (!b)) := by
  obtain ⟨_, _⟩ := pt₀; obtain ⟨_, _⟩ := pt₁; obtain ⟨_, _⟩ := pt₂; cases b <;> rfl

@[simp] private theorem gtreePairSub_empty (b : Bool) :
    gtreePairSub emptyGtreePair b = .empty := by cases b <;> rfl

private theorem gtreeMem_node_empty (w : Chromogram) :
    gtreeMem (.node .empty .empty .empty .empty) w = false := by
  rcases w with _ | ⟨s, w⟩
  · rfl
  · cases s <;> simp [gtreeMem]

private theorem gtreeTableSub_eq_empty (tab : GtreeTable) (n : ℕ) (hn : tab.length ≤ n)
    (b : Bool) : gtreeTableSub tab n b = .empty := by
  induction tab generalizing n with
  | nil => rfl
  | cons pt tab ih =>
    rcases n with _ | n
    · simp at hn
    · exact ih n (by simpa using hn)

private theorem gtreeTableSub_cons_zero (pt : GtreePair) (tab : GtreeTable) :
    gtreeTableSub (pt :: tab) 0 = gtreePairSub pt := rfl

private theorem gtreeMergeLine_head (pt₀ pt₁ pt₂ : GtreePair) (lpt : GtreeTable) (d : ℕ) :
    ∃ rest, gtreeMergeLine pt₀ pt₁ pt₂ lpt d = gtreeMergePairs pt₀ pt₁ pt₂ :: rest := by
  rcases d with _ | d
  · exact ⟨_, rfl⟩
  · rcases lpt with _ | ⟨pt, lpt⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- The entries of a merged line are nodes of the entries of the merged table. -/
private theorem gtree_mem_merge_line (bw : Bool) (w : Chromogram) :
    ∀ (dw d : ℕ) (pt₀ pt₁ pt₂ : GtreePair) (lpt : GtreeTable), dw ≤ d →
      gtreeMem (gtreeTableSub (gtreeMergeLine pt₀ pt₁ pt₂ lpt d) dw bw) w =
        gtreeMem (.node (gtreeTableSub (pt₂ :: pt₁ :: pt₀ :: lpt) (dw + 2) bw)
          (gtreeTableSub (pt₂ :: pt₁ :: pt₀ :: lpt) (dw + 1) (!bw))
          (gtreeTableSub (pt₂ :: pt₁ :: pt₀ :: lpt) dw bw)
          (gtreeTableSub (pt₂ :: pt₁ :: pt₀ :: lpt) dw (!bw))) w := by
  intro dw
  induction dw with
  | zero =>
    intro d pt₀ pt₁ pt₂ lpt _
    obtain ⟨rest, hr⟩ := gtreeMergeLine_head pt₀ pt₁ pt₂ lpt d
    rw [hr, gtreeTableSub_cons_zero, gtreePairSub_merge]
    rfl
  | succ dw ih =>
    intro d pt₀ pt₁ pt₂ lpt hd
    rcases d with _ | d
    · omega
    rcases lpt with _ | ⟨pt, lpt⟩
    · simp only [gtreeMergeLine, gtreeTableSub_cons_succ]
      rcases dw with _ | _ | dw
      · simp only [gtreeTableSub, gtreePairSub_merge, gtreePairSub_empty]
      · simp only [gtreeTableSub, gtreePairSub_merge, gtreePairSub_empty]
      · simp only [gtreeTableSub_cons_succ, gtreeTableSub_nil, gtree_mem_empty,
          gtreeMem_node_empty]
    · simp only [gtreeMergeLine, gtreeTableSub_cons_succ]
      rw [ih d pt pt₀ pt₁ lpt (by omega)]
      simp only [gtreeTableSub_cons_succ]

private theorem gtree_mem_node_spec (h dw : ℕ) (bw : Bool) (A B C D : Gtree)
    (hA : ∀ w, gtreeMem A w = entrySpec h (dw + 1) bw w)
    (hB : ∀ w, gtreeMem B w = entrySpec h dw (!bw) w)
    (hC : ∀ w, gtreeMem C w = if dw = 0 then false else entrySpec h (dw - 1) bw w)
    (hD : ∀ w, gtreeMem D w = if dw = 0 then false else entrySpec h (dw - 1) (!bw) w)
    (w : Chromogram) :
    gtreeMem (.node A B C D) w = entrySpec (h + 1) dw bw w := by
  rcases w with _ | ⟨s, w⟩
  · simp [entrySpec]
  · cases s with
    | gpush => simp [gtreeMem, hA, entrySpec, cgram, gramBalanced]
    | gskip => simp [gtreeMem, hB, entrySpec, cgram, gramBalanced]
    | gpop0 =>
      rcases dw with _ | dw
      · simp [gtreeMem, hC, entrySpec, cgram, gramBalanced]
      · simp [gtreeMem, hC, entrySpec, cgram, gramBalanced]
    | gpop1 =>
      rcases dw with _ | dw
      · simp [gtreeMem, hD, entrySpec, cgram, gramBalanced]
      · simp [gtreeMem, hD, entrySpec, cgram, gramBalanced]

private theorem init_table_inv (h : ℕ) :
    (∀ d, 1 ≤ (gtreeInitTable d h).length ∧ (d ≠ 0 → 2 ≤ (gtreeInitTable d h).length)) ∧
      ∀ d dw bw w, dw ≤ d →
        gtreeMem (gtreeTableSub (gtreeInitTable d h) dw bw) w = entrySpec h dw bw w := by
  induction h with
  | zero =>
    refine ⟨fun d => by simp [gtreeInitTable, initGtreeH1], fun d dw bw w _ => ?_⟩
    simp only [gtreeInitTable, initGtreeH1]
    rcases w with _ | ⟨s, _ | ⟨s', w⟩⟩
    · simp [entrySpec]
    · rcases dw with _ | _ | _ | dw <;> cases s <;> cases bw <;>
        simp [gtreeTableSub, gtreePairSub, gtreeMem, entrySpec, cgram, gramBalanced]
    · rcases dw with _ | _ | _ | dw <;> cases s <;> cases bw <;>
        simp [gtreeTableSub, gtreePairSub, gtreeMem, entrySpec]
  | succ h ih =>
    obtain ⟨hsz, hmem⟩ := ih
    have hshape : ∀ d, ∃ pt₁ pt₀ lpt, gtreeInitTable (d + 1) h = pt₁ :: pt₀ :: lpt := by
      intro d
      have := (hsz (d + 1)).2 (by omega)
      generalize gtreeInitTable (d + 1) h = tab at this ⊢
      match tab, this with
      | pt₁ :: pt₀ :: lpt, _ => exact ⟨pt₁, pt₀, lpt, rfl⟩
    refine ⟨fun d => ?_, fun d dw bw w hdw => ?_⟩
    · obtain ⟨pt₁, pt₀, lpt, he⟩ := hshape d
      simp only [gtreeInitTable, he]
      rcases d with _ | d
      · simp [gtreeMergeLine]
      · rcases lpt with _ | ⟨pt, lpt⟩
        · simp [gtreeMergeLine]
        · obtain ⟨rest, hr⟩ := gtreeMergeLine_head pt pt₀ pt₁ lpt d
          simp [gtreeMergeLine, hr]
    · obtain ⟨pt₁, pt₀, lpt, he⟩ := hshape d
      simp only [gtreeInitTable, he]
      rw [gtree_mem_merge_line bw w dw d pt₀ pt₁ emptyGtreePair lpt hdw]
      have hm := fun dw' bw' w' (hle : dw' ≤ d + 1) => hmem (d + 1) dw' bw' w' hle
      rw [he] at hm
      apply gtree_mem_node_spec
      · intro w'; rw [gtreeTableSub_cons_succ]; exact hm _ _ _ (by omega)
      · intro w'; rw [gtreeTableSub_cons_succ]; exact hm _ _ _ (by omega)
      · intro w'
        rcases dw with _ | dw
        · simp [gtreeTableSub]
        · rw [gtreeTableSub_cons_succ]; simpa using hm dw bw w' (by omega)
      · intro w'
        rcases dw with _ | dw
        · simp [gtreeTableSub]
        · rw [gtreeTableSub_cons_succ]; simpa using hm dw (!bw) w' (by omega)

theorem gtree_mem_init_tree (h : ℕ) (w : Chromogram) :
    gtreeMem (gtreeInitTree h) w = initGtreeSpec h w := by
  rcases h with _ | h
  · rcases w with _ | ⟨s, w⟩
    · rfl
    · simp [gtreeInitTree, initGtreeSpec]
  · obtain ⟨hsz, hmem⟩ := init_table_inv h
    have h1 := (hsz 0).1
    have hm := hmem 0 0 false w le_rfl
    simp only [gtreeInitTree, Nat.add_sub_cancel]
    generalize gtreeInitTable 0 h = tab at h1 hm ⊢
    match tab, h1 with
    | ⟨t, _⟩ :: _, _ =>
      simpa [gtreeTableSub, gtreePairSub, entrySpec, initGtreeSpec] using hm

end MetaMathlibExt.FourColor
