/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/chromogram.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.Color

/-!
# Chromograms and Kempe closure

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`chromogram.v`).

Chromograms are words representing the congruence classes of ring edge colourings under Kempe
inversions for one edge colour (`c1`) and colour permutation. The topological information of a
class is a set of non-crossing chords linking perimeter edges, together with the parity of the
number of links of each chord. A chromogram is a Dyck word augmented with spaces (`gskip`, for
perimeter edges with the inversion colour `c1`) and parities (on closing brackets): each chord is
a matching pair of a `gpush` and a `gpop0` (the chord's end edges have the same colour) or a
`gpop1` (they have different colours).

## Main definitions

* `MetaMathlibExt.FourColor.GramSymbol`, `MetaMathlibExt.FourColor.Chromogram`.
* `MetaMathlibExt.FourColor.gramBalanced d b w`: `w` is balanced in a context with `d` open chords
  and parity `b`.
* `MetaMathlibExt.FourColor.matchg lb et w`: the edge trace `et` matches the chromogram `w` in a
  context of open chords whose start colours have parities `lb`.
* `MetaMathlibExt.FourColor.KempeClosed P`: `P` is closed under colour permutations, and every
  trace in `P` matches a chromogram all of whose matching traces are in `P`.
* `MetaMathlibExt.FourColor.KempeCoclosure P et`: `P` meets every Kempe-closed predicate that
  holds for `et`.
* `MetaMathlibExt.FourColor.BitStack`, `MetaMathlibExt.FourColor.cgram`,
  `MetaMathlibExt.FourColor.matchpg`: the partial-chromogram forms used by the reducibility check.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008),
  1382–1393; the Coq development math-comp/fourcolor.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-- **Chromogram symbols** (Gonthier's `gram_symbol`): `gpush` starts a chord (the edge has colour
`c2` or `c3`), `gskip` is an edge without chord (colour `c1`), `gpop0` ends a chord whose end
edges have the same colour, and `gpop1` ends a chord whose end edges have different colours. -/
inductive GramSymbol where
  /-- Chord start. -/
  | gpush
  /-- No chord: the edge has colour `c1`. -/
  | gskip
  /-- Chord end, same colour as the chord start. -/
  | gpop0
  /-- Chord end, colour different from the chord start. -/
  | gpop1
  deriving DecidableEq, Repr

/-- **Chromograms** (Gonthier's `chromogram`): words `[s₁, …, sₙ]` over `GramSymbol`. -/
abbrev Chromogram := List GramSymbol

/-- **Balanced chromograms** (Gonthier's `gram_balanced`): `gramBalanced d b w = true` if and only
if `w` closes exactly the `d` open chords of its context, never closing a chord that is not open,
and its total parity, counting one for each `gskip` and each `gpop1`, added to `b`, is even;
recursively `gramBalanced 0 b [] = !b`, `gpush` opens a chord, `gskip` flips the parity, `gpop0`
closes a chord, and `gpop1` closes a chord and flips the parity. -/
def gramBalanced : ℕ → Bool → Chromogram → Bool
  | 0, b, [] => !b
  | d, b, .gpush :: w => gramBalanced (d + 1) b w
  | d, b, .gskip :: w => gramBalanced d (!b) w
  | d + 1, b, .gpop0 :: w => gramBalanced d b w
  | d + 1, b, .gpop1 :: w => gramBalanced d (!b) w
  | _, _, _ => false

/-- **Trace matching** (Gonthier's `matchg`): `matchg lb et w = true` if and only if the edge
trace `et` has the same length as `w` and, position by position, `c1` edges face `gskip`, `c2`
and `c3` edges face `gpush` (pushing `false` for `c2` and `true` for `c3` onto the stack `lb` of
open chord parities) or a closing symbol, where `gpop0` requires the colour of the chord start
(the top of the stack) and `gpop1` requires the other colour of `{c2, c3}`, popping the stack;
the match succeeds when the trace, the chromogram and the stack are exhausted together. -/
def matchg : List Bool → Colseq → Chromogram → Bool
  | [], [], [] => true
  | lb, e :: et, s :: w =>
    match e, s, lb with
    | c1, .gskip, _ => matchg lb et w
    | c2, .gpush, _ => matchg (false :: lb) et w
    | c2, .gpop0, false :: lb' => matchg lb' et w
    | c2, .gpop1, true :: lb' => matchg lb' et w
    | c3, .gpush, _ => matchg (true :: lb) et w
    | c3, .gpop0, true :: lb' => matchg lb' et w
    | c3, .gpop1, false :: lb' => matchg lb' et w
    | _, _, _ => false
  | _, _, _ => false

/-- **Kempe-closed predicates** (Gonthier's `Kempe_closed`): a predicate `P` on edge traces is
Kempe-closed if for every trace `et` with `P et`, `P (permt g et)` holds for every edge
permutation `g`, and there is a chromogram `w` with `matchg [] et w` such that every trace `et'`
with `matchg [] et' w` satisfies `P et'`. -/
def KempeClosed (P : Colseq → Prop) : Prop :=
  ∀ et, P et →
    (∀ g : EdgePerm, P (permt g et)) ∧
      ∃ w : Chromogram, matchg [] et w = true ∧ ∀ et', matchg [] et' w = true → P et'

/-- **Kempe co-closure** (Gonthier's `Kempe_coclosure`): `KempeCoclosure P et` holds if every
Kempe-closed predicate `P'` with `P' et` meets `P`, that is, `P et'` and `P' et'` for some
trace `et'`. -/
def KempeCoclosure (P : Colseq → Prop) (et : Colseq) : Prop :=
  ∀ P' : Colseq → Prop, KempeClosed P' → P' et → ∃ et', P et' ∧ P' et'

/-- **Bit stacks** (Gonthier's `bit_stack`): a datatype equivalent to `List Bool`, with
constructors `bstack0` (empty), `bpush0 bs` (push `false`) and `bpush1 bs` (push `true`). -/
inductive BitStack where
  /-- The empty stack. -/
  | bstack0
  /-- Push `false`. -/
  | bpush0 (bs : BitStack)
  /-- Push `true`. -/
  | bpush1 (bs : BitStack)
  deriving DecidableEq, Repr

/-- **Bit list of a stack** (Gonthier's `bitseq_of_stack`): `bstack0 ↦ []`,
`bpush0 bs ↦ false :: ⟦bs⟧`, `bpush1 bs ↦ true :: ⟦bs⟧`. -/
def BitStack.toList : BitStack → List Bool
  | .bstack0 => []
  | .bpush0 bs => false :: bs.toList
  | .bpush1 bs => true :: bs.toList

/-- **Stack of a bit list** (Gonthier's `stack_of_bitseq`): the inverse of `BitStack.toList`,
`[] ↦ bstack0`, `false :: l ↦ bpush0 ⟦l⟧`, `true :: l ↦ bpush1 ⟦l⟧`. -/
def BitStack.ofList : List Bool → BitStack
  | [] => .bstack0
  | b :: l => if b then .bpush1 (ofList l) else .bpush0 (ofList l)

/-- **Chromogram completion** (Gonthier's `cgram`): `cgram d b w` is `w` followed by the one symbol
that completes it in the context of a prefix with `d` open chords and parity `b`: `gskip` when no
chord is open, otherwise `gpop1` if the parity is odd and `gpop0` if it is even; the context is
updated along `w` as in `gramBalanced`. -/
def cgram : ℕ → Bool → Chromogram → Chromogram
  | d, b, [] => [if d = 0 then .gskip else if b then .gpop1 else .gpop0]
  | d, b, .gpush :: w => .gpush :: cgram (d + 1) b w
  | d, b, .gskip :: w => .gskip :: cgram d (!b) w
  | d, b, .gpop0 :: w => .gpop0 :: cgram (d - 1) b w
  | d, b, .gpop1 :: w => .gpop1 :: cgram (d - 1) (!b) w

/-- **Partial trace matching** (Gonthier's `matchpg`): `matchpg bs et w` is `matchg` on a partial
trace and a partial chromogram, with the stack of open chord parities held in a `BitStack`; it
requires `et` and `w` to end together but does not require the stack to be empty. -/
def matchpg : BitStack → Colseq → Chromogram → Bool
  | _, [], [] => true
  | bs, e :: et, s :: w =>
    match e, s, bs with
    | c1, .gskip, _ => matchpg bs et w
    | c2, .gpush, _ => matchpg (.bpush0 bs) et w
    | c2, .gpop0, .bpush0 bs' => matchpg bs' et w
    | c2, .gpop1, .bpush1 bs' => matchpg bs' et w
    | c3, .gpop0, .bpush1 bs' => matchpg bs' et w
    | c3, .gpush, _ => matchpg (.bpush1 bs) et w
    | c3, .gpop1, .bpush0 bs' => matchpg bs' et w
    | _, _, _ => false
  | _, _, _ => false

/-- **Matching preserves length** (Gonthier's `matchg_size`): if `matchg lb et w` then
`w.length = et.length`. -/
theorem length_eq_of_matchg {lb : List Bool} {et : Colseq} {w : Chromogram}
    (h : matchg lb et w = true) : w.length = et.length := by
  induction et generalizing lb w with
  | nil => cases w <;> cases lb <;> simp_all [matchg]
  | cons e et ih =>
    cases w with
    | nil => cases lb <;> simp [matchg] at h
    | cons s w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      cases e <;> cases s <;> cases lb <;> (try rename_i b lb; cases b) <;>
        simp only [matchg, Bool.false_eq_true] at h <;> exact ih h

/-- **Partial matching preserves length** (Gonthier's `matchpg_size`): if `matchpg bs et w` then
`w.length = et.length`. -/
theorem length_eq_of_matchpg {bs : BitStack} {et : Colseq} {w : Chromogram}
    (h : matchpg bs et w = true) : w.length = et.length := by
  induction et generalizing bs w with
  | nil => cases w <;> simp_all [matchpg]
  | cons e et ih =>
    cases w with
    | nil => simp [matchpg] at h
    | cons s w =>
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      cases e <;> cases s <;> cases bs <;>
        simp only [matchpg, Bool.false_eq_true] at h <;> exact ih h

/-- **Matched traces avoid `c0`** (Gonthier's `matchg_memc0`): if `matchg lb et w` then
`c0 ∉ et`. -/
theorem matchg_memc0 {lb : List Bool} {et : Colseq} {w : Chromogram}
    (h : matchg lb et w = true) : c0 ∉ et := by
  induction et generalizing lb w with
  | nil => simp
  | cons e et ih =>
    cases w with
    | nil => cases lb <;> simp [matchg] at h
    | cons s w =>
      cases e <;> cases s <;> cases lb <;> (try rename_i b lb; cases b) <;>
        simp only [matchg, Bool.false_eq_true] at h <;> simpa using ih h

/-- The stack-generalised form of `matchg_balanced`: a trace matching `w` with open chord
parities `lb` has `cbit1 (sumt et)` equal to the parity of `|lb|`, and `w` is balanced in the
context of `|lb|` open chords with parity `cbit0 (sumt et) xor (xor of lb)`. -/
private theorem matchg_balanced_aux {lb : List Bool} {et : Colseq} {w : Chromogram}
    (h : matchg lb et w = true) :
    cbit1 (sumt et) = lb.foldr (fun _ b => !b) false ∧
      gramBalanced lb.length (cbit0 (sumt et) ^^ lb.foldr (· ^^ ·) false) w = true := by
  induction et generalizing lb w with
  | nil =>
    cases w <;> cases lb <;> simp_all [matchg, sumt, gramBalanced, cbit0, cbit1]
  | cons e et ih =>
    cases w with
    | nil => cases lb <;> simp [matchg] at h
    | cons s w =>
      have hsum : sumt (e :: et) = e + sumt et := rfl
      rw [hsum, cbit1_add, cbit0_add]
      cases e <;> cases s <;> cases lb <;> (try rename_i b lb; cases b) <;>
        simp only [matchg, Bool.false_eq_true] at h <;>
        obtain ⟨h1, h2⟩ := ih h <;>
        simp_all [gramBalanced, cbit0, cbit1]

/-- **Matched traces are balanced** (Gonthier's `matchg_balanced`): if `matchg [] et w` then
`cbit1 (sumt et) = false` and `gramBalanced 0 (cbit0 (sumt et)) w`. -/
theorem matchg_balanced {et : Colseq} {w : Chromogram} (h : matchg [] et w = true) :
    cbit1 (sumt et) = false ∧ gramBalanced 0 (cbit0 (sumt et)) w = true := by
  simpa using matchg_balanced_aux h

/-- **Balance contexts are unique** (Gonthier's `balanced_inj`): if `w` is balanced in the
contexts `(n₁, b₁)` and `(n₂, b₂)` then `n₁ = n₂` and `b₁ = b₂`. -/
theorem balanced_inj {w : Chromogram} {n₁ n₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : gramBalanced n₁ b₁ w = true) (h₂ : gramBalanced n₂ b₂ w = true) :
    n₁ = n₂ ∧ b₁ = b₂ := by
  induction w generalizing n₁ n₂ b₁ b₂ with
  | nil =>
    cases n₁ <;> cases n₂ <;> cases b₁ <;> cases b₂ <;> simp_all [gramBalanced]
  | cons s w ih =>
    cases s <;> cases n₁ <;> cases n₂ <;>
      simp only [gramBalanced, Bool.false_eq_true] at h₁ h₂ <;>
      have := ih h₁ h₂ <;> simp_all

/-- **Balanced chromograms match zero-sum traces** (Gonthier's `balanced_sumt0`): if `w` is
balanced in the empty context with even parity and `matchg [] et w`, then `sumt et = c0`. -/
theorem balanced_sumt0 {w : Chromogram} {et : Colseq} (hb : gramBalanced 0 false w = true)
    (hm : matchg [] et w = true) : sumt et = c0 := by
  obtain ⟨h1, h0⟩ := matchg_balanced hm
  have h0' : cbit0 (sumt et) = false := (balanced_inj h0 hb).2
  rw [← ccons_cbits (sumt et), h1, h0']
  rfl

/-- Swapping `c2` and `c3` in a trace while negating the open chord parities preserves
matching. -/
private theorem matchg_permt_e132 (lb : List Bool) (et : Colseq) (w : Chromogram) :
    matchg (lb.map (!·)) (permt e132 et) w = matchg lb et w := by
  induction et generalizing lb w with
  | nil => cases w <;> cases lb <;> rfl
  | cons e et ih =>
    cases w with
    | nil => cases lb <;> rfl
    | cons s w =>
      cases e <;> cases s <;> cases lb <;> (try rename_i b lb; cases b) <;>
        simp only [permt, List.map_cons, List.map_nil, matchg, permc, Bool.not_true,
          Bool.not_false] <;> first | (rw [← ih]; done) | (rw [← ih]; exact rfl)

/-- **Matching ignores the even normalisation** (Gonthier's `match_etrace`):
`matchg [] (etrace et) w = matchg [] et w`. -/
theorem match_etrace (et : Colseq) (w : Chromogram) :
    matchg [] (etrace et) w = matchg [] et w := by
  unfold etrace etracePerm
  split
  · have hid : ∀ l : Colseq, l.map e123.permc = l := fun l => by
      induction l with
      | nil => rfl
      | cons c l ih => rw [List.map_cons, ih]; rfl
    simp [permt, hid]
  · simpa using matchg_permt_e132 [] et w

/-! ### Partial chromograms and their completions

The remaining balance lemmas of `chromogram.v` (Gonthier's `matchg_cgram`, `matchg_pg`,
`matchpg_etrace`, `matchpg_flip`), relating complete matches of complete traces to partial matches
of partial traces and chromograms. -/

/-- The parity of the length of a list of bits. -/
private def oddLength (lb : List Bool) : Bool := lb.foldr (fun _ b => !b) false

/-- The exclusive or of a list of bits. -/
private def xorAll (lb : List Bool) : Bool := lb.foldr (· ^^ ·) false

private theorem ccons_add_c1 (p q : Bool) : ccons p q + c1 = ccons p (!q) := by
  cases p <;> cases q <;> rfl

private theorem ccons_add_c2 (p q : Bool) : ccons p q + c2 = ccons (!p) q := by
  cases p <;> cases q <;> rfl

private theorem ccons_add_c3 (p q : Bool) : ccons p q + c3 = ccons (!p) (!q) := by
  cases p <;> cases q <;> rfl

private theorem cgram_balanced_eq (w : List GramSymbol) :
    ∀ (s : GramSymbol) (d : ℕ) (b : Bool), gramBalanced d b (s :: w) = true →
      s :: w = cgram d b ((s :: w).take w.length) := by
  induction w with
  | nil =>
    intro s d b h
    cases s <;> rcases d with _ | _ | d <;> cases b <;> simp_all [gramBalanced, cgram]
  | cons s' w ih =>
    intro s d b h
    rw [List.length_cons, List.take_succ_cons]
    cases s
    · simp only [gramBalanced] at h
      rw [cgram, ← ih s' _ _ h]
    · simp only [gramBalanced] at h
      rw [cgram, ← ih s' _ _ h]
    · rcases d with _ | d
      · simp [gramBalanced] at h
      · simp only [gramBalanced] at h
        rw [cgram, Nat.add_sub_cancel, ← ih s' _ _ h]
    · rcases d with _ | d
      · simp [gramBalanced] at h
      · simp only [gramBalanced] at h
        rw [cgram, Nat.add_sub_cancel, ← ih s' _ _ h]

/-- **Complete chromograms are completions** (Gonthier's `matchg_cgram`): a chromogram `cw`
matching a complete trace `ctrace et` is the completion `cgram 0 false` of its prefix of length
`|cw| - 1`. -/
theorem matchg_cgram {cw : Chromogram} {et : Colseq} (h : matchg [] (ctrace et) cw = true) :
    cw = cgram 0 false (cw.take (cw.length - 1)) := by
  have hb := (matchg_balanced h).2
  rw [sumt_ctrace] at hb
  rcases cw with _ | ⟨s, w⟩
  · have := length_eq_of_matchg h
    simp [ctrace] at this
  · simpa using cgram_balanced_eq w s 0 false hb

private theorem length_cgram (w : Chromogram) :
    ∀ (d : ℕ) (b : Bool), (cgram d b w).length = w.length + 1 := by
  induction w with
  | nil => intro d b; rfl
  | cons s w ih => intro d b; cases s <;> simp [cgram, ih]

private theorem matchg_pg_aux (et : Colseq) :
    ∀ (lb : List Bool) (b : Bool) (w : Chromogram) (c : Color),
      gramBalanced lb.length b (cgram lb.length b w) = true →
      c = ccons (oddLength lb) (b ^^ xorAll lb) →
      matchg lb (et ++ [c + sumt et]) (cgram lb.length b w) =
        matchpg (BitStack.ofList lb) et w := by
  induction et with
  | nil =>
    intro lb b w c hb hc
    subst hc
    rcases w with _ | ⟨s, w⟩
    · rcases lb with _ | ⟨x, _ | ⟨y, lb⟩⟩
      · cases b <;> simp_all [cgram, gramBalanced, matchg, matchpg, oddLength, xorAll, ccons]
      · cases x <;> cases b <;> simp_all [cgram, gramBalanced, matchg, matchpg, oddLength, xorAll,
          ccons]
      · cases b <;> simp_all [cgram, gramBalanced]
    · have hl : (cgram lb.length b (s :: w)).length ≠ ([] ++ [ccons (oddLength lb)
          (b ^^ xorAll lb) + sumt []]).length := by
        cases s <;> simp [cgram, length_cgram]
      have hm : matchpg (BitStack.ofList lb) [] (s :: w) = false := rfl
      rw [hm]
      cases hmg : matchg lb ([] ++ [ccons (oddLength lb) (b ^^ xorAll lb) + sumt []])
        (cgram lb.length b (s :: w))
      · rfl
      · exact absurd (length_eq_of_matchg hmg) hl
  | cons e et ih =>
    intro lb b w c hb hc
    have hsum : c + sumt (e :: et) = (c + e) + sumt et := by rw [sumt_cons, add_assoc]
    rw [List.cons_append, hsum]
    rcases w with _ | ⟨s, w⟩
    · have hm : matchpg (BitStack.ofList lb) (e :: et) [] = false := rfl
      rw [hm]
      cases hmg : matchg lb (e :: (et ++ [c + e + sumt et])) (cgram lb.length b [])
      · rfl
      · have := length_eq_of_matchg hmg
        simp [cgram] at this
    · subst hc
      cases e <;> cases s <;> rcases lb with _ | ⟨x, lb⟩ <;> (try cases x) <;>
        simp only [cgram, gramBalanced, matchg, matchpg, BitStack.ofList, List.length_cons,
          List.length_nil, Nat.add_sub_cancel, Bool.false_eq_true, ite_true, ite_false] at hb ⊢ <;>
        first
        | exact ih _ _ _ _ hb (by
            simp [oddLength, xorAll, ccons_add_c1, ccons_add_c2, ccons_add_c3])

/-- **Completed matches are partial matches** (Gonthier's `matchg_pg`): if the completion
`cgram 0 false w` is balanced, then it matches the complete trace `ctrace et` if and only if `w`
matches `et` partially (`matchpg bstack0 et w`). -/
theorem matchg_pg (et : Colseq) (w : Chromogram)
    (h : gramBalanced 0 false (cgram 0 false w) = true) :
    matchg [] (ctrace et) (cgram 0 false w) = matchpg .bstack0 et w := by
  have := matchg_pg_aux et [] false w c0 h rfl
  simp only [Color.c0_eq_zero, zero_add, List.length_nil] at this
  exact this

private theorem matchpg_permt_e132 (lb : List Bool) (et : Colseq) (w : Chromogram) :
    matchpg (BitStack.ofList (lb.map (!·))) (permt e132 et) w =
      matchpg (BitStack.ofList lb) et w := by
  induction et generalizing lb w with
  | nil => cases w <;> rfl
  | cons e et ih =>
    cases w with
    | nil => rfl
    | cons s w =>
      cases e <;> cases s <;> rcases lb with _ | ⟨x, lb⟩ <;> (try cases x) <;>
        simp only [permt, List.map_cons, List.map_nil, matchpg, permc, BitStack.ofList,
          Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact ih lb w | exact ih [] w | exact ih (false :: lb) w |
          exact ih (true :: lb) w | exact ih [false] w | exact ih [true] w |
          exact ih (false :: false :: lb) w | exact ih (false :: true :: lb) w |
          exact ih (true :: false :: lb) w | exact ih (true :: true :: lb) w

/-- **Swapping `c2` and `c3`** (Gonthier's `matchpg_flip`):
`matchpg bstack0 (permt e132 et) w = matchpg bstack0 et w`. -/
theorem matchpg_flip (et : Colseq) (w : Chromogram) :
    matchpg .bstack0 (permt e132 et) w = matchpg .bstack0 et w :=
  matchpg_permt_e132 [] et w

/-- **Partial matching ignores the even normalisation** (Gonthier's `matchpg_etrace`):
`matchpg bstack0 (etrace et) w = matchpg bstack0 et w`. -/
theorem matchpg_etrace (et : Colseq) (w : Chromogram) :
    matchpg .bstack0 (etrace et) w = matchpg .bstack0 et w := by
  unfold etrace etracePerm
  split
  · rw [permt_id]
  · exact matchpg_flip et w

end MetaMathlibExt.FourColor
