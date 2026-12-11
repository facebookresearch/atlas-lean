/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/hubcap.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Discharge
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hubcaps: ruling out parts by discharging and reducibility

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`hubcap.v`).

A *hubcap* is a list of constraints `T[j] ≤ b` and `T[j₁] + T[j₂] ≤ b` on the net score transfers
`T[j] = dscore2 (face^j x)` across the edges of a hub. `hubcapCover` checks that the constraints
cover every edge and force a non-positive score; `hubcapFit` checks, by a search over the
discharging rules that may apply, that every dart fitting a part satisfies the constraints. The
search calls a reducibility test `redp` on parts where the bounds would be exceeded; `redp` is a
parameter here, assumed to reject every part that fits the map (it is instantiated with
`redpart` in `Present`).

## Main definitions

* `Hubcap`: hubcap constraint lists.
* `checkDbound1`, `checkDbound2`, `check2Dbound2`: rule-count bound checks.
* `hubcapCover`, `hubcapFit`: the hubcap checks.
* `C2Cut`, `c2At`, `hubcapFitCut`: the dual bound search cut into separately checked subtrees.

## Main statements

* `hubcapCover_sound`: a cover forces a non-positive total bound.
* `Hypermap.hubcap_bound`: a part with a hubcap bounds the score of every hub fitting it.
* `Hypermap.not_exactFitp_of_hubcap`: no hub with a positive score fits a part with a hubcap
  (Gonthier's `hubcap_fit_bound`).
* `hubcapFit_of_cut`: the cut search implies the full search.

## References

* G. Gonthier, *Formal proof — the four-color theorem*, Notices Amer. Math. Soc. 55 (2008).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- **Hubcaps** (Gonthier's `hubcap`): `nil`, `one j b hc` for the constraint
`dscore2 (face^j x) ≤ b`, and `two j₁ j₂ b hc` for
`dscore2 (face^j₁ x) + dscore2 (face^j₂ x) ≤ b` (indices start at `0`). -/
inductive Hubcap
  /-- No constraint. -/
  | nil
  /-- The constraint `T[j] ≤ b`, then `hc`. -/
  | one (j : ℕ) (b : ℤ) (hc : Hubcap)
  /-- The constraint `T[j₁] + T[j₂] ≤ b`, then `hc`. -/
  | two (j1 j2 : ℕ) (b : ℤ) (hc : Hubcap)
  deriving DecidableEq, Repr

section Check

variable (nhub : ℕ) (redp : Part → Bool) (rs0 rt0 : List Part)

/-- **Source bound search** (Gonthier's `check_dbound1_rec`): with `p` the intersection of the
initial part with the source rules assumed to fit, `rs` the rules straddling `p`, and `ns` the
remaining budget, check that at most `ns` rules of `rs` can fit, calling `redp` on the parts where
the budget is exceeded; `m` is a termination count. -/
def checkDbound1Rec : Part → List Part → ℕ → ℕ → Bool
  | _, _, _, 0 => false
  | _, [], _, _ + 1 => true
  | p, r :: rs', ns, m + 1 =>
    if rs'.length < ns then true else
    let p' := meetPart p r
    (let sd := sortDrules p' rs'
     match ns - sd.nbForced with
     | ns' + 1 => checkDbound1Rec p' sd.straddling ns' m
     | 0 => redp p') &&
    checkDbound1Rec p rs' ns m

/-- **Source bound check** (Gonthier's `check_dbound1`): `checkDbound1Rec p rs0 ns`, with count
`length rs0 + 1`. -/
def checkDbound1 (p : Part) (ns : ℕ) : Bool :=
  checkDbound1Rec redp p rs0 ns (rs0.length + 1)

/-- **Excluded rules** (Gonthier's `check_unfit`): `p` implies one of the rules of `ru`
(`cmpPart p r = subset`). -/
def checkUnfit (p : Part) : List Part → Bool
  | [] => false
  | r :: ru' =>
    match cmpPart p r with
    | .subset => true
    | _ => checkUnfit p ru'

/-- **Target bound search** (Gonthier's `check_dbound2_rec`): as `checkDbound1Rec`, for the
target rules `rt` against the source rules `rs`, keeping in `ru` the target rules assumed not to
fit. -/
def checkDbound2Rec : Part → List Part → List Part → List Part → ℕ → ℕ → Bool
  | _, _, _, _, _, 0 => false
  | _, [], _, _, _, _ + 1 => true
  | p, r :: rt', rs, ru, nt, m + 1 =>
    if rt'.length < nt then true else
    let p' := meetPart p r
    (if checkUnfit p' ru then true else
      let st := sortDrules p' rt'
      let ss := sortDrules p' rs
      match ss.nbForced + nt - st.nbForced with
      | nt' + 1 => checkDbound2Rec p' st.straddling ss.straddling ru nt' m
      | 0 => redp p') &&
    checkDbound2Rec p rt' rs (r :: ru) nt m

/-- **Single transfer bound** (Gonthier's `check_dbound2`): every dart fitting `p` has net
transfer at most `b`, `dbound2 rt0 rs0 x ≤ b`, checked by `checkDbound2Rec` after sorting the
rules against `p`. -/
def checkDbound2 (p : Part) (b : ℤ) : Bool :=
  let st := sortDrules p rt0
  let ss := sortDrules p rs0
  match (ss.nbForced : ℤ) - (st.nbForced : ℤ) + b with
  | .ofNat nt => checkDbound2Rec redp p st.straddling ss.straddling [] nt (st.straddling.length + 2)
  | .negSucc _ => false

/-- **Dual transfer bound search** (Gonthier's `check_2dbound2_rec`): as `checkDbound2Rec`, for
two darts `x` and `face^i x` matched by `p1` and `p2 = rot i p1` simultaneously. -/
def check2Dbound2Rec : Part → Part → List Part → List Part → List Part →
    List Part → List Part → List Part → ℕ → ℕ → ℕ → Bool
  | _, _, _, _, _, _, _, _, _, _, 0 => false
  | p1, p2, [], rs1, ru1, rt2, rs2, ru2, i, nt, m + 1 =>
    match rt2 with
    | [] => true
    | _ :: _ => check2Dbound2Rec p2 p1 rt2 rs2 ru2 [] rs1 ru1 (nhub - i) nt m
  | p1, p2, r :: rt1', rs1, ru1, rt2, rs2, ru2, i, nt, m + 1 =>
    if rt1'.length + rt2.length < nt then true else
    let p1' := meetPart p1 r
    let p2' := Part.rot i p1'
    (if checkUnfit p1' ru1 || checkUnfit p2' ru2 then true else
      let st1 := sortDrules p1' rt1'
      let ss1 := sortDrules p1' rs1
      let st2 := sortDrules p2' rt2
      let ss2 := sortDrules p2' rs2
      match ss1.nbForced + (ss2.nbForced + nt) - (st1.nbForced + st2.nbForced) with
      | nt' + 1 => check2Dbound2Rec p1' p2' st1.straddling ss1.straddling ru1
          st2.straddling ss2.straddling ru2 i nt' m
      | 0 => redp p1') &&
    check2Dbound2Rec p1 p2 rt1' rs1 (r :: ru1) rt2 rs2 ru2 i nt m

/-- **Dual transfer bound** (Gonthier's `check_2dbound2`): every dart `x` fitting `p1` satisfies
`dbound2 rt0 rs0 x + dbound2 rt0 rs0 (face^i x) ≤ b`. -/
def check2Dbound2 (p1 : Part) (i : ℕ) (b : ℤ) : Bool :=
  let p2 := Part.rot i p1
  let st1 := sortDrules p1 rt0
  let ss1 := sortDrules p1 rs0
  let st2 := sortDrules p2 rt0
  let ss2 := sortDrules p2 rs0
  match ((ss1.nbForced + ss2.nbForced : ℕ) : ℤ) - ((st1.nbForced + st2.nbForced : ℕ) : ℤ) + b with
  | .ofNat nt =>
    check2Dbound2Rec nhub redp p1 p2 st1.straddling ss1.straddling [] st2.straddling
      ss2.straddling [] i nt (st1.straddling.length + (st2.straddling.length + 3))
  | .negSucc _ => false

/-- `incrNth v i` (mathcomp's `incr_nth`): `v` with its `i`-th entry incremented, padding `v`
with zeros first if it is too short. -/
def incrNth : List ℕ → ℕ → List ℕ
  | n :: v', i + 1 => n :: incrNth v' i
  | n :: v', 0 => (n + 1) :: v'
  | [], i => List.replicate i 0 ++ [1]

/-- **Hubcap tally** (Gonthier's `tally_hubcap`): the multiset of indices of `hc`, as the list
whose `i`-th entry is the number of occurrences of `i`. -/
def tallyHubcap : Hubcap → List ℕ
  | .one i _ hc => incrNth (tallyHubcap hc) i
  | .two i j _ hc => incrNth (incrNth (tallyHubcap hc) i) j
  | .nil => []

/-- **Cover check loop** (Gonthier's `hubcap_cover_rec`): with `v` the tally and `-b` the bound
on the weighted sum of the remaining constraint bounds, each `one i` index occurs once (its bound
counts twice), each `two i j` pair has equal counts at most `2` (bound doubled when the indices
occur once), and finally `b ≤ 0`. -/
def hubcapCoverRec (v : List ℕ) : ℤ → Hubcap → Bool
  | b, .one i b' hc => v.getD i 0 == 1 && hubcapCoverRec v (b' * 2 + b) hc
  | b, .two i j b' hc =>
    let ni := v.getD i 0
    let nj := v.getD j 0
    ni == nj && decide (ni ≤ 2) && hubcapCoverRec v (b' * (if ni == 1 then 2 else 1) + b) hc
  | b, .nil =>
    match b with
    | .ofNat (_ + 1) => false
    | _ => true

/-- **Hubcap cover** (Gonthier's `hubcap_cover`): `hc` covers every index below `nhub`
(`tallyHubcap hc` has length `nhub` and no zero entry) and `hubcapCoverRec` succeeds from
`2 * dboundK nhub - 1`, so the constraints force a non-positive score. -/
def hubcapCover (hc : Hubcap) : Bool :=
  let b := dboundK nhub * 2 - 1
  let v := tallyHubcap hc
  v.length == nhub && !(v.any (· == 0)) && hubcapCoverRec v b hc

/-- The rotation amount of `hubcapRot`: `j - 2` modulo `nhub` (`j - 2` if `2 ≤ j`, and
`nhub + j - 2` otherwise). -/
def hubcapShift (j : ℕ) : ℕ :=
  match j with
  | j' + 2 => j'
  | _ => nhub + j - 2

/-- **Hubcap rotation** (Gonthier's `hubcap_rot`): `p` rotated by `hubcapShift nhub j`, that is
`j - 2` modulo `nhub`, aligning the rules with the transfer `T[j]`. -/
def hubcapRot (j : ℕ) (p : Part) : Part := Part.rot (hubcapShift nhub j) p

/-- `hubSubn i j` (Gonthier's `hub_subn`): `i - j` modulo `nhub`, for `i, j < nhub`. -/
def hubSubn (i j : ℕ) : ℕ := (if j ≤ i then i else i + nhub) - j

/-- **Hubcap fit** (Gonthier's `hubcap_fit`): each constraint of `hc` holds for darts fitting
`p`, by `checkDbound2` or `check2Dbound2` on the rotations of `p`. -/
def hubcapFit (p : Part) : Hubcap → Bool
  | .one j b hc => checkDbound2 redp rs0 rt0 (hubcapRot nhub j p) b && hubcapFit p hc
  | .two j1 j2 b hc =>
    check2Dbound2 nhub redp rs0 rt0 (hubcapRot nhub j1 p) (hubSubn nhub j2 j1) b &&
      hubcapFit p hc
  | .nil => true

end Check

/-! ### Cutting the dual bound search

The search of `check2Dbound2Rec` can be cut into subtrees evaluated separately: a `C2Cut` tree
follows the binary branching of the search and marks the subtrees whose evaluation is recorded
in a table of separately checked facts (`c2At`). -/

/-- A state of the dual transfer bound search: the arguments of `check2Dbound2Rec`. -/
structure C2State where
  /-- The first part. -/
  p1 : Part
  /-- The second part. -/
  p2 : Part
  /-- Straddling target rules of the first part. -/
  rt1 : List Part
  /-- Straddling source rules of the first part. -/
  rs1 : List Part
  /-- Target rules assumed not to fit the first part. -/
  ru1 : List Part
  /-- Straddling target rules of the second part. -/
  rt2 : List Part
  /-- Straddling source rules of the second part. -/
  rs2 : List Part
  /-- Target rules assumed not to fit the second part. -/
  ru2 : List Part
  /-- The rotation between the two parts. -/
  i : ℕ
  /-- The remaining budget. -/
  nt : ℕ
  /-- The termination count. -/
  m : ℕ

/-- The directions of the dual bound search: the branch where the next target rule fits, the
branch where it does not, and the exchange of the two parts. -/
inductive C2Dir
  /-- The next target rule fits. -/
  | left
  /-- The next target rule does not fit. -/
  | right
  /-- The two parts are exchanged. -/
  | swap
  deriving DecidableEq, Repr

/-- **Search cuts**: `leaf` evaluates the search, `hole k` refers to entry `k` of a table of
separately checked subtrees, and `node l r` and `swap t` follow a binary or exchange step. -/
inductive C2Cut
  /-- Evaluate the remaining search. -/
  | leaf
  /-- A subtree checked separately, entry `k` of the table. -/
  | hole (k : ℕ)
  /-- A binary step: cuts for the fitting and the non-fitting branch. -/
  | node (l r : C2Cut)
  /-- An exchange step. -/
  | swap (t : C2Cut)
  deriving DecidableEq, Repr

section Cut

variable (nhub : ℕ) (redp : Part → Bool) (rs0 rt0 : List Part)

/-- The search from a state: `check2Dbound2Rec` on its arguments. -/
def C2State.run (s : C2State) : Bool :=
  check2Dbound2Rec nhub redp s.p1 s.p2 s.rt1 s.rs1 s.ru1 s.rt2 s.rs2 s.ru2 s.i s.nt s.m

/-- The child of a search state in a direction, as computed by `check2Dbound2Rec`; `none` if
there is no such child. -/
def C2State.child (s : C2State) : C2Dir → Option C2State
  | .swap =>
    match s.m, s.rt1, s.rt2 with
    | m + 1, [], _ :: _ =>
      some ⟨s.p2, s.p1, s.rt2, s.rs2, s.ru2, [], s.rs1, s.ru1, nhub - s.i, s.nt, m⟩
    | _, _, _ => none
  | .right =>
    match s.m, s.rt1 with
    | m + 1, r :: rt1' =>
      some ⟨s.p1, s.p2, rt1', s.rs1, r :: s.ru1, s.rt2, s.rs2, s.ru2, s.i, s.nt, m⟩
    | _, _ => none
  | .left =>
    match s.m, s.rt1 with
    | m + 1, r :: rt1' =>
      let p1' := meetPart s.p1 r
      let p2' := Part.rot s.i p1'
      let st1 := sortDrules p1' rt1'
      let ss1 := sortDrules p1' s.rs1
      let st2 := sortDrules p2' s.rt2
      let ss2 := sortDrules p2' s.rs2
      match ss1.nbForced + (ss2.nbForced + s.nt) - (st1.nbForced + st2.nbForced) with
      | nt' + 1 =>
        some ⟨p1', p2', st1.straddling, ss1.straddling, s.ru1, st2.straddling, ss2.straddling,
          s.ru2, s.i, nt', m⟩
      | 0 => none
    | _, _ => none

/-- The state reached from `s` along a path of directions. -/
def C2State.follow : C2State → List C2Dir → Option C2State
  | s, [] => some s
  | s, d :: ds =>
    match s.child nhub d with
    | some s' => C2State.follow s' ds
    | none => none

/-- The root state of the dual bound search of `check2Dbound2 p1 i b`, if its budget is not
negative. -/
def c2Root (p1 : Part) (i : ℕ) (b : ℤ) : Option C2State :=
  let p2 := Part.rot i p1
  let st1 := sortDrules p1 rt0
  let ss1 := sortDrules p1 rs0
  let st2 := sortDrules p2 rt0
  let ss2 := sortDrules p2 rs0
  match ((ss1.nbForced + ss2.nbForced : ℕ) : ℤ) - ((st1.nbForced + st2.nbForced : ℕ) : ℤ) + b with
  | .ofNat nt =>
    some ⟨p1, p2, st1.straddling, ss1.straddling, [], st2.straddling, ss2.straddling, [], i, nt,
      st1.straddling.length + (st2.straddling.length + 3)⟩
  | .negSucc _ => none

/-- A separately checked subtree of a dual bound search: the search of `check2Dbound2 p1 i b`
followed along `path` succeeds. -/
def c2At (e : Part × ℕ × ℤ × List C2Dir) : Bool :=
  match c2Root rs0 rt0 e.1 e.2.1 e.2.2.1 with
  | some s =>
    match s.follow nhub e.2.2.2 with
    | some s' => s'.run nhub redp
    | none => false
  | none => false

variable (holes : List (Part × ℕ × ℤ × List C2Dir))

/-- **Cut search**: evaluate the search from the state `s`, reached along `path` from the root of
`check2Dbound2 p1 i b`, following the cut `t`; a `hole k` succeeds when entry `k` of `holes` is
`(p1, i, b, path)`. -/
def cutRun (p1 : Part) (i : ℕ) (b : ℤ) : List C2Dir → C2State → C2Cut → Bool
  | _, s, .leaf => s.run nhub redp
  | path, _, .hole k =>
    match holes[k]? with
    | some e => decide (e = (p1, i, b, path))
    | none => false
  | path, s, .swap t =>
    match s.child nhub .swap with
    | some s' => cutRun p1 i b (path ++ [.swap]) s' t
    | none => false
  | path, s, .node l r =>
    match s.m, s.rt1 with
    | _ + 1, r0 :: rt1' =>
      if rt1'.length + s.rt2.length < s.nt then true else
      let p1' := meetPart s.p1 r0
      let p2' := Part.rot s.i p1'
      (if checkUnfit p1' s.ru1 || checkUnfit p2' s.ru2 then true else
        match s.child nhub .left with
        | some s' => cutRun p1 i b (path ++ [.left]) s' l
        | none => redp p1') &&
      (match s.child nhub .right with
        | some s' => cutRun p1 i b (path ++ [.right]) s' r
        | none => false)
    | _, _ => false

/-- **Cut dual bound check**: `check2Dbound2 p1 i b` evaluated along the cut `t`. -/
def check2Dbound2Cut (p1 : Part) (i : ℕ) (b : ℤ) (t : C2Cut) : Bool :=
  match c2Root rs0 rt0 p1 i b with
  | some s => cutRun nhub redp holes p1 i b [] s t
  | none => false

/-- **Cut hubcap fit**: `hubcapFit`, with the dual bound constraints evaluated along the cuts of
`cuts` (one per constraint, in order; `leaf` evaluates the whole search). -/
def hubcapFitCut (p : Part) : Hubcap → List C2Cut → Bool
  | .one j b hc, cuts =>
    checkDbound2 redp rs0 rt0 (hubcapRot nhub j p) b && hubcapFitCut p hc cuts.tail
  | .two j1 j2 b hc, cuts =>
    check2Dbound2Cut nhub redp rs0 rt0 holes (hubcapRot nhub j1 p) (hubSubn nhub j2 j1) b
      (cuts.headD .leaf) && hubcapFitCut p hc cuts.tail
  | .nil, _ => true

end Cut

section CutSound

variable {nhub : ℕ} {redp : Part → Bool} {rs0 rt0 : List Part}

lemma C2State.follow_append (s : C2State) (path : List C2Dir) (d : C2Dir) :
    s.follow nhub (path ++ [d]) = (s.follow nhub path).bind (·.child nhub d) := by
  induction path generalizing s with
  | nil =>
    simp only [List.nil_append, C2State.follow, Option.bind_some]
    cases s.child nhub d <;> rfl
  | cons d' ds ih =>
    simp only [List.cons_append, C2State.follow]
    cases s.child nhub d' with
    | none => rfl
    | some s' => exact ih s'

lemma C2State.run_swap {s s' : C2State} (h : s.child nhub .swap = some s') :
    s.run nhub redp = s'.run nhub redp := by
  rcases s with ⟨p1, p2, rt1, rs1, ru1, rt2, rs2, ru2, i, nt, m⟩
  simp only [C2State.child] at h
  split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst h
  simp only [C2State.run, check2Dbound2Rec]

lemma C2State.run_binary {s : C2State} {m : ℕ} {r0 : Part} {rt1' : List Part}
    (hm : s.m = m + 1) (hrt : s.rt1 = r0 :: rt1') :
    s.run nhub redp =
      (if rt1'.length + s.rt2.length < s.nt then true else
        (if checkUnfit (meetPart s.p1 r0) s.ru1 ||
            checkUnfit (Part.rot s.i (meetPart s.p1 r0)) s.ru2 then true else
          match s.child nhub .left with
          | some s' => s'.run nhub redp
          | none => redp (meetPart s.p1 r0)) &&
        (match s.child nhub .right with
          | some s' => s'.run nhub redp
          | none => false)) := by
  rcases s with ⟨p1, p2, rt1, rs1, ru1, rt2, rs2, ru2, i, nt, m'⟩
  simp only at hm hrt
  subst hm hrt
  simp only [C2State.run, check2Dbound2Rec, C2State.child]
  split_ifs <;> try rfl
  congr 1
  split <;> simp only

lemma check2Dbound2_eq_root (p1 : Part) (i : ℕ) (b : ℤ) :
    check2Dbound2 nhub redp rs0 rt0 p1 i b =
      match c2Root rs0 rt0 p1 i b with
      | some s => s.run nhub redp
      | none => false := by
  unfold check2Dbound2 c2Root
  simp only
  split <;> simp [C2State.run]

/-- Soundness of cut search: if every table entry holds, a successful cut search from a state
reached along `path` shows that the search from that state succeeds. -/
lemma run_of_cutRun {holes : List (Part × ℕ × ℤ × List C2Dir)}
    (hholes : ∀ e ∈ holes, e.1.size = nhub → c2At nhub redp rs0 rt0 e = true) {p1 : Part}
    (hp1 : p1.size = nhub) {i : ℕ} {b : ℤ} {s0 : C2State}
    (hroot : c2Root rs0 rt0 p1 i b = some s0) :
    ∀ (t : C2Cut) (path : List C2Dir) (s : C2State), s0.follow nhub path = some s →
      cutRun nhub redp holes p1 i b path s t = true → s.run nhub redp = true := by
  intro t
  induction t with
  | leaf => intro path s _ h; exact h
  | hole k =>
    intro path s hs h
    simp only [cutRun] at h
    split at h
    · next e he =>
      rw [decide_eq_true_eq] at h
      have := hholes e (List.mem_of_getElem? he) (by rw [h]; exact hp1)
      rw [h] at this
      simp only [c2At, hroot, hs] at this
      exact this
    · simp at h
  | swap t ih =>
    intro path s hs h
    simp only [cutRun] at h
    split at h
    · next s' hs' =>
      rw [C2State.run_swap hs']
      exact ih _ s' (by rw [C2State.follow_append, hs]; simpa using hs') h
    · simp at h
  | node l r ihl ihr =>
    intro path s hs h
    simp only [cutRun] at h
    split at h
    · next m r0 rt1' hm hrt =>
      rw [C2State.run_binary hm hrt]
      split
      · rfl
      · next hlen =>
        simp only [hlen, ↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rw [Bool.and_eq_true]
        constructor
        · split
          · rfl
          · next hu =>
            simp only [hu, Bool.false_eq_true, ↓reduceIte] at h1
            split
            · next s' hs' =>
              rw [hs'] at h1
              exact ihl _ s' (by rw [C2State.follow_append, hs]; simpa using hs') h1
            · next hs' => rw [hs'] at h1; exact h1
        · split
          · next s' hs' =>
            rw [hs'] at h2
            exact ihr _ s' (by rw [C2State.follow_append, hs]; simpa using hs') h2
          · next hs' => rw [hs'] at h2; exact h2
    · simp at h

lemma check2Dbound2_of_cut {holes : List (Part × ℕ × ℤ × List C2Dir)}
    (hholes : ∀ e ∈ holes, e.1.size = nhub → c2At nhub redp rs0 rt0 e = true) {p1 : Part}
    (hp1 : p1.size = nhub) {i : ℕ} {b : ℤ} {t : C2Cut}
    (h : check2Dbound2Cut nhub redp rs0 rt0 holes p1 i b t = true) :
    check2Dbound2 nhub redp rs0 rt0 p1 i b = true := by
  rw [check2Dbound2_eq_root]
  unfold check2Dbound2Cut at h
  split at h
  · next s hs =>
    exact run_of_cutRun hholes hp1 hs t [] s rfl h
  · simp at h

/-- If every table entry of size `nhub` passes `c2At`, the cut hubcap check implies the full
`hubcapFit`, for a part of size `nhub`. -/
lemma hubcapFit_of_cut {holes : List (Part × ℕ × ℤ × List C2Dir)}
    (hholes : ∀ e ∈ holes, e.1.size = nhub → c2At nhub redp rs0 rt0 e = true) {p : Part}
    (hp : p.size = nhub) :
    ∀ (hc : Hubcap) (cuts : List C2Cut), hubcapFitCut nhub redp rs0 rt0 holes p hc cuts = true →
      hubcapFit nhub redp rs0 rt0 p hc = true := by
  intro hc
  induction hc with
  | nil => intro _ _; rfl
  | one j b hc ih =>
    intro cuts h
    simp only [hubcapFitCut, hubcapFit, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | two j1 j2 b hc ih =>
    intro cuts h
    simp only [hubcapFitCut, hubcapFit, Bool.and_eq_true] at h ⊢
    exact ⟨check2Dbound2_of_cut hholes (by rw [hubcapRot, Part.size_rot, hp]) h.1, ih _ h.2⟩

end CutSound

/-! ### Soundness of the cover check -/

/-- The weight of a constraint index with tally `n`: `2` if `n = 1`, and `1` otherwise. -/
def hubcapWeight (n : ℕ) : ℤ := if n = 1 then 2 else 1

/-- The constraints of `hc` hold for the transfers `T`: `T j ≤ b` for each `one j b`, and
`T j₁ + T j₂ ≤ b` for each `two j₁ j₂ b`. -/
def HubcapHolds (T : ℕ → ℤ) : Hubcap → Prop
  | .nil => True
  | .one j b hc => T j ≤ b ∧ HubcapHolds T hc
  | .two j1 j2 b hc => T j1 + T j2 ≤ b ∧ HubcapHolds T hc

/-- The weighted sum of the left-hand sides of the constraints of `hc`, each index `k` weighted
by `hubcapWeight (v.getD k 0)`. -/
def hubcapWsum (v : List ℕ) (T : ℕ → ℤ) : Hubcap → ℤ
  | .nil => 0
  | .one j _ hc => hubcapWeight (v.getD j 0) * T j + hubcapWsum v T hc
  | .two j1 j2 _ hc => hubcapWeight (v.getD j1 0) * T j1 + hubcapWeight (v.getD j2 0) * T j2 +
      hubcapWsum v T hc

/-- The number of occurrences of the index `k` in `hc`. -/
def hubcapOcc (k : ℕ) : Hubcap → ℕ
  | .nil => 0
  | .one j _ hc => hubcapOcc k hc + if k = j then 1 else 0
  | .two j1 j2 _ hc => hubcapOcc k hc + (if k = j1 then 1 else 0) + if k = j2 then 1 else 0

lemma getD_incrNth (v : List ℕ) (i k : ℕ) :
    (incrNth v i).getD k 0 = v.getD k 0 + if k = i then 1 else 0 := by
  induction v generalizing i k with
  | nil =>
    induction i generalizing k with
    | zero => cases k <;> simp [incrNth]
    | succ i ih =>
      have h := ih
      simp only [incrNth] at h ⊢
      cases k with
      | zero => simp [List.replicate_succ]
      | succ k => simpa [List.replicate_succ] using h k
  | cons n v ih =>
    cases i with
    | zero => cases k <;> simp [incrNth]
    | succ i =>
      cases k with
      | zero => simp [incrNth]
      | succ k => simpa [incrNth] using ih i k

lemma getD_tallyHubcap (hc : Hubcap) (k : ℕ) : (tallyHubcap hc).getD k 0 = hubcapOcc k hc := by
  induction hc with
  | nil => simp [tallyHubcap, hubcapOcc]
  | one j b hc ih => rw [tallyHubcap, getD_incrNth, ih, hubcapOcc]
  | two j1 j2 b hc ih => rw [tallyHubcap, getD_incrNth, getD_incrNth, ih, hubcapOcc]

lemma hubcapWsum_eq (v : List ℕ) (T : ℕ → ℤ) (N : ℕ) :
    ∀ hc : Hubcap, (∀ k, 0 < hubcapOcc k hc → k < N) →
      hubcapWsum v T hc =
        ∑ k ∈ Finset.range N, (hubcapOcc k hc : ℤ) * hubcapWeight (v.getD k 0) * T k := by
  intro hc
  induction hc with
  | nil => intro _; simp [hubcapWsum, hubcapOcc]
  | one j b hc ih =>
    intro hN
    have hj : j < N := hN j (by simp [hubcapOcc])
    rw [hubcapWsum, ih (fun k hk => hN k (by simp [hubcapOcc]; omega))]
    simp only [hubcapOcc, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, hj, ↓reduceIte]
    ring
  | two j1 j2 b hc ih =>
    intro hN
    have hj1 : j1 < N := hN j1 (by simp [hubcapOcc])
    have hj2 : j2 < N := hN j2 (by simp [hubcapOcc])
    rw [hubcapWsum, ih (fun k hk => hN k (by simp [hubcapOcc]; omega))]
    simp only [hubcapOcc, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, hj1, hj2, ↓reduceIte]
    ring

/-- Gonthier's cover bound: a successful `hubcapCoverRec v b0 hc` and constraints that hold give
`b0 + 2 * Σ T ≤ 0` in weighted form, and every index of `hc` has tally at most `2`. -/
lemma hubcapCoverRec_sound (v : List ℕ) (T : ℕ → ℤ) :
    ∀ (hc : Hubcap) (b0 : ℤ), hubcapCoverRec v b0 hc = true → HubcapHolds T hc →
      b0 + hubcapWsum v T hc ≤ 0 ∧ ∀ k, 0 < hubcapOcc k hc → v.getD k 0 ≤ 2 := by
  intro hc
  induction hc with
  | nil =>
    intro b0 h _
    refine ⟨?_, fun k hk => by simp [hubcapOcc] at hk⟩
    simp only [hubcapWsum, add_zero]
    rcases b0 with (_ | n) | n
    · simp
    · simp [hubcapCoverRec] at h
    · exact le_of_lt (Int.negSucc_lt_zero n)
  | one j b hc ih =>
    intro b0 h hT
    simp only [hubcapCoverRec, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hv, h⟩ := h
    obtain ⟨hT1, hT⟩ := hT
    obtain ⟨ih1, ih2⟩ := ih _ h hT
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [hubcapWsum, hubcapWeight, hv, ↓reduceIte]
      linarith
    · simp only [hubcapOcc] at hk
      by_cases hkj : k = j
      · subst hkj; omega
      · simp only [hkj, ↓reduceIte, add_zero] at hk; exact ih2 k hk
  | two j1 j2 b hc ih =>
    intro b0 h hT
    simp only [hubcapCoverRec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hv12, hv2⟩, h⟩ := h
    obtain ⟨hT1, hT⟩ := hT
    obtain ⟨ih1, ih2⟩ := ih _ h hT
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [hubcapWsum]
      rw [← hv12]
      have hw : 0 ≤ hubcapWeight (v.getD j1 0) := by unfold hubcapWeight; split <;> norm_num
      have := mul_le_mul_of_nonneg_left hT1 hw
      have hw' : (if v.getD j1 0 = 1 then (2 : ℤ) else 1) = hubcapWeight (v.getD j1 0) := rfl
      rw [hw'] at ih1
      nlinarith
    · simp only [hubcapOcc] at hk
      by_cases hk1 : k = j1
      · subst hk1; omega
      by_cases hk2 : k = j2
      · subst hk2; omega
      simp only [hk1, ↓reduceIte, add_zero, hk2] at hk; exact ih2 k hk

lemma hubcapCover_index {nhub : ℕ} {hc : Hubcap} (h : hubcapCover nhub hc = true) :
    ∀ k, 0 < hubcapOcc k hc → k < nhub := by
  unfold hubcapCover at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  intro k hk
  by_contra hkn
  rw [← getD_tallyHubcap, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hk
  simp at hk

/-- **Cover soundness** (Gonthier's `hubcap_cover`, the arithmetic of `hubcap_fit_bound`): if
`hubcapCover nhub hc` holds and the constraints of `hc` hold for `T`, then
`dboundK nhub + Σ_{k < nhub} T k ≤ 0`. -/
theorem hubcapCover_sound {nhub : ℕ} {hc : Hubcap} (h : hubcapCover nhub hc = true)
    (T : ℕ → ℤ) (hT : HubcapHolds T hc) :
    dboundK nhub + ∑ k ∈ Finset.range nhub, T k ≤ 0 := by
  unfold hubcapCover at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at h
  obtain ⟨⟨hlen, hz⟩, hrec⟩ := h
  set v := tallyHubcap hc with hv
  have hidx : ∀ k, 0 < hubcapOcc k hc → k < nhub := by
    intro k hk
    by_contra hkn
    rw [← getD_tallyHubcap, ← hv, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)] at hk
    simp at hk
  obtain ⟨h1, h2⟩ := hubcapCoverRec_sound v T hc _ hrec hT
  rw [hubcapWsum_eq v T nhub hc hidx] at h1
  have hk2 : ∀ k ∈ Finset.range nhub,
      (hubcapOcc k hc : ℤ) * hubcapWeight (v.getD k 0) * T k = 2 * T k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hocc : v.getD k 0 = hubcapOcc k hc := getD_tallyHubcap hc k
    have hpos : 0 < hubcapOcc k hc := by
      rw [← hocc]
      have hmem : v[k]'(by omega) ∈ v := List.getElem_mem _
      have hne := hz _ hmem
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      exact Nat.pos_of_ne_zero (by simpa using hne)
    have hle := h2 k hpos
    rw [hocc] at hle ⊢
    unfold hubcapWeight
    interval_cases (hubcapOcc k hc) <;> simp
  rw [Finset.sum_congr rfl hk2, ← Finset.mul_sum] at h1
  linarith

/-! ### Soundness of the bound checks -/

namespace Hypermap

variable {G : Hypermap}

lemma dbound1_nil (x : G.Dart) : G.dbound1 [] x = 0 := rfl

lemma dbound1_cons_of_fitp {r : Part} {x : G.Dart} (h : G.fitp x r) (rs : List Part) :
    G.dbound1 (r :: rs) x = G.dbound1 rs x + 1 := by
  classical
  simp [dbound1, h]

lemma dbound1_cons_of_not_fitp {r : Part} {x : G.Dart} (h : ¬ G.fitp x r) (rs : List Part) :
    G.dbound1 (r :: rs) x = G.dbound1 rs x := by
  classical
  simp [dbound1, h]

lemma dbound1_le_length (rs : List Part) (x : G.Dart) : G.dbound1 rs x ≤ rs.length := by
  classical
  exact List.countP_le_length

variable {redp : Part → Bool} {x : G.Dart}

/-- Gonthier's `check_dbound1P`, recursive form: if `x` fits `p` exactly and `redp` rejects
every part `x` fits, a successful `checkDbound1Rec p rs ns m` bounds the rules of `rs` fitting
`x` by `ns`. -/
lemma dbound1_le_of_checkDbound1Rec (hredp : ∀ q, redp q = true → ¬ G.ExactFitp x q) :
    ∀ (m : ℕ) (p : Part) (rs : List Part) (ns : ℕ), G.ExactFitp x p →
      checkDbound1Rec redp p rs ns m = true → G.dbound1 rs x ≤ ns := by
  intro m
  induction m with
  | zero => intro p rs ns _ h; simp [checkDbound1Rec] at h
  | succ m ih =>
    intro p rs ns hp h
    rcases rs with _ | ⟨r, rs'⟩
    · simp [dbound1_nil]
    unfold checkDbound1Rec at h
    by_cases hlen : rs'.length < ns
    · have := dbound1_le_length (r :: rs') x
      simp only [List.length_cons] at this
      omega
    simp only [hlen, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hr : G.fitp x r
    · have hp' := exactFitp_meet hp hr
      rw [dbound1_cons_of_fitp hr, dbound1_sortDrules hp'.2 rs']
      revert h1
      generalize hsd : sortDrules (meetPart p r) rs' = sd
      intro h1
      split at h1
      · next ns' hns =>
        have := ih _ _ _ hp' h1
        omega
      · exact absurd hp' (hredp _ h1)
    · rw [dbound1_cons_of_not_fitp hr]
      exact ih p rs' ns hp h2

/-- Gonthier's `check_dbound1P`: if `redp` rejects every part fitting `x` exactly (`hredp`), a
successful `checkDbound1 p ns` bounds by `ns` the source rules of `rs0` fitting `x`, for `x`
fitting `p` exactly. -/
theorem dbound1_le_of_checkDbound1 (rs0 : List Part)
    (hredp : ∀ q, redp q = true → ¬ G.ExactFitp x q) {p : Part} {ns : ℕ}
    (hp : G.ExactFitp x p) (h : checkDbound1 redp rs0 p ns = true) : G.dbound1 rs0 x ≤ ns :=
  dbound1_le_of_checkDbound1Rec hredp _ p rs0 ns hp h

/-- Gonthier's `check_unfitP`: if `x` fits `p` and none of the rules of `ru` fits `x`, then
`checkUnfit p ru = false`. -/
lemma checkUnfit_eq_false {p : Part} (hp : G.fitp x p) :
    ∀ ru : List Part, G.dbound1 ru x = 0 → checkUnfit p ru = false := by
  intro ru
  induction ru with
  | nil => intro _; rfl
  | cons r ru ih =>
    intro h0
    by_cases hr : G.fitp x r
    · rw [dbound1_cons_of_fitp hr] at h0; omega
    rw [dbound1_cons_of_not_fitp hr] at h0
    have hc := G.fitp_cmp hp r
    unfold checkUnfit
    cases hcmp : cmpPart p r with
    | subset => rw [hcmp] at hc; exact absurd hc hr
    | straddle => exact ih h0
    | disjoint => exact ih h0

/-- Gonthier's `check_dbound2P`, recursive form. -/
lemma dbound1_le_of_checkDbound2Rec (hredp : ∀ q, redp q = true → ¬ G.ExactFitp x q) :
    ∀ (m : ℕ) (p : Part) (rt rs ru : List Part) (nt : ℕ), G.ExactFitp x p →
      G.dbound1 ru x = 0 → checkDbound2Rec redp p rt rs ru nt m = true →
      G.dbound1 rt x ≤ nt + G.dbound1 rs x := by
  intro m
  induction m with
  | zero => intro p rt rs ru nt _ _ h; simp [checkDbound2Rec] at h
  | succ m ih =>
    intro p rt rs ru nt hp hru h
    rcases rt with _ | ⟨r, rt'⟩
    · simp [dbound1_nil]
    unfold checkDbound2Rec at h
    by_cases hlen : rt'.length < nt
    · have := dbound1_le_length (r :: rt') x
      simp only [List.length_cons] at this
      omega
    simp only [hlen, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hr : G.fitp x r
    · have hp' := exactFitp_meet hp hr
      rw [checkUnfit_eq_false hp'.2 ru hru] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      rw [dbound1_cons_of_fitp hr, dbound1_sortDrules hp'.2 rt', dbound1_sortDrules hp'.2 rs]
      revert h1
      generalize sortDrules (meetPart p r) rt' = st
      generalize sortDrules (meetPart p r) rs = ss
      intro h1
      split at h1
      · next nt' hnt =>
        have := ih _ _ _ _ _ hp' hru h1
        omega
      · exact absurd hp' (hredp _ h1)
    · rw [dbound1_cons_of_not_fitp hr]
      exact ih p rt' rs (r :: ru) nt hp (by rw [dbound1_cons_of_not_fitp hr]; exact hru) h2

/-- Gonthier's `check_dbound2P`: if `redp` rejects every part fitting `x` exactly (`hredp`), a
successful `checkDbound2 p b` bounds the net transfer `dbound2 rt0 rs0 x` by `b`, for `x` fitting
`p` exactly. -/
theorem dbound2_le_of_checkDbound2 (rs0 rt0 : List Part)
    (hredp : ∀ q, redp q = true → ¬ G.ExactFitp x q) {p : Part} {b : ℤ}
    (hp : G.ExactFitp x p) (h : checkDbound2 redp rs0 rt0 p b = true) :
    G.dbound2 rt0 rs0 x ≤ b := by
  unfold checkDbound2 at h
  unfold dbound2
  rw [dbound1_sortDrules hp.2 rt0, dbound1_sortDrules hp.2 rs0]
  revert h
  generalize sortDrules p rt0 = st
  generalize sortDrules p rs0 = ss
  intro h
  simp only at h
  split at h
  · next nt hnt =>
    have := dbound1_le_of_checkDbound2Rec hredp _ p _ _ [] nt hp rfl h
    rw [Int.ofNat_eq_natCast] at hnt
    push_cast
    omega
  · simp at h

/-- Gonthier's `check_2dbound2P`, recursive form. -/
lemma dbound1_le_of_check2Dbound2Rec {nhub : ℕ}
    (hredp : ∀ q (y : G.Dart), redp q = true → ¬ G.ExactFitp y q) :
    ∀ (m : ℕ) (p1 p2 : Part) (rt1 rs1 ru1 rt2 rs2 ru2 : List Part) (i nt : ℕ) (x1 : G.Dart),
      G.arity x1 = nhub → i ≤ nhub → G.ExactFitp x1 p1 → G.ExactFitp (G.face^[i] x1) p2 →
      G.dbound1 ru1 x1 = 0 → G.dbound1 ru2 (G.face^[i] x1) = 0 →
      check2Dbound2Rec nhub redp p1 p2 rt1 rs1 ru1 rt2 rs2 ru2 i nt m = true →
      G.dbound1 rt1 x1 + G.dbound1 rt2 (G.face^[i] x1) ≤
        nt + G.dbound1 rs1 x1 + G.dbound1 rs2 (G.face^[i] x1) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [check2Dbound2Rec] at h
  | succ m ih =>
    intro p1 p2 rt1 rs1 ru1 rt2 rs2 ru2 i nt x1 hx1 hi hp1 hp2 hru1 hru2 h
    rcases rt1 with _ | ⟨r, rt1'⟩
    · rcases rt2 with _ | ⟨r2, rt2'⟩
      · simp [dbound1_nil]
      simp only [check2Dbound2Rec] at h
      have hx2 : G.arity (G.face^[i] x1) = nhub := by rw [G.arity_face_iterate]; exact hx1
      have hback : G.face^[nhub - i] (G.face^[i] x1) = x1 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, ← hx1, G.face_iterate_arity]
      have := ih p2 p1 (r2 :: rt2') rs2 ru2 [] rs1 ru1 (nhub - i) nt (G.face^[i] x1) hx2
        (Nat.sub_le _ _) hp2 (by rw [hback]; exact hp1) hru2 (by rw [hback]; exact hru1) h
      rw [hback, dbound1_nil] at this
      rw [dbound1_nil]
      omega
    unfold check2Dbound2Rec at h
    by_cases hlen : rt1'.length + rt2.length < nt
    · have h1 := dbound1_le_length (r :: rt1') x1
      have h2 := dbound1_le_length rt2 (G.face^[i] x1)
      simp only [List.length_cons] at h1
      omega
    simp only [hlen, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hr : G.fitp x1 r
    · have hp1' := exactFitp_meet hp1 hr
      have hsz : (meetPart p1 r).size = nhub := by rw [← hp1'.1, hx1]
      have hp2' : G.ExactFitp (G.face^[i] x1) (Part.rot i (meetPart p1 r)) :=
        (exactFitp_rot (by omega) x1).mp hp1'
      rw [checkUnfit_eq_false hp1'.2 ru1 hru1, checkUnfit_eq_false hp2'.2 ru2 hru2] at h1
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
      rw [dbound1_cons_of_fitp hr, dbound1_sortDrules hp1'.2 rt1', dbound1_sortDrules hp1'.2 rs1,
        dbound1_sortDrules hp2'.2 rt2, dbound1_sortDrules hp2'.2 rs2]
      revert h1
      generalize sortDrules (meetPart p1 r) rt1' = st1
      generalize sortDrules (meetPart p1 r) rs1 = ss1
      generalize sortDrules (Part.rot i (meetPart p1 r)) rt2 = st2
      generalize sortDrules (Part.rot i (meetPart p1 r)) rs2 = ss2
      intro h1
      split at h1
      · next nt' hnt =>
        have := ih _ _ _ _ _ _ _ _ i nt' x1 hx1 hi hp1' hp2' hru1 hru2 h1
        omega
      · exact absurd hp1' (hredp _ _ h1)
    · rw [dbound1_cons_of_not_fitp hr]
      exact ih p1 p2 rt1' rs1 (r :: ru1) rt2 rs2 ru2 i nt x1 hx1 hi hp1 hp2
        (by rw [dbound1_cons_of_not_fitp hr]; exact hru1) hru2 h2

/-- Gonthier's `check_2dbound2P`: if `redp` rejects every part fitting any dart exactly
(`hredp`), a successful `check2Dbound2 p i b` bounds
`dbound2 rt0 rs0 x + dbound2 rt0 rs0 (face^i x)` by `b` for every dart `x` of arity `nhub`
fitting `p` exactly, when `i ≤ nhub`. -/
theorem dbound2_add_le_of_check2Dbound2 {nhub : ℕ} (rs0 rt0 : List Part)
    (hredp : ∀ q (y : G.Dart), redp q = true → ¬ G.ExactFitp y q) {p : Part} {i : ℕ} {b : ℤ}
    (hx : G.arity x = nhub) (hi : i ≤ nhub) (hp : G.ExactFitp x p)
    (h : check2Dbound2 nhub redp rs0 rt0 p i b = true) :
    G.dbound2 rt0 rs0 x + G.dbound2 rt0 rs0 (G.face^[i] x) ≤ b := by
  have hsz : p.size = nhub := by rw [← hp.1, hx]
  have hp2 : G.ExactFitp (G.face^[i] x) (Part.rot i p) := (exactFitp_rot (by omega) x).mp hp
  unfold check2Dbound2 at h
  simp only at h
  unfold dbound2
  rw [dbound1_sortDrules hp.2 rt0, dbound1_sortDrules hp.2 rs0, dbound1_sortDrules hp2.2 rt0,
    dbound1_sortDrules hp2.2 rs0]
  revert h
  generalize sortDrules p rt0 = st1
  generalize sortDrules p rs0 = ss1
  generalize sortDrules (Part.rot i p) rt0 = st2
  generalize sortDrules (Part.rot i p) rs0 = ss2
  intro h
  split at h
  · next nt hnt =>
    have := dbound1_le_of_check2Dbound2Rec hredp _ p _ _ _ [] _ _ [] i nt x hx hi hp hp2 rfl rfl h
    rw [Int.ofNat_eq_natCast] at hnt
    push_cast at hnt ⊢
    omega
  · simp at h


lemma iterate_invFace2 {nhub : ℕ} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub) (j : ℕ) :
    G.face^[j] (G.invFace2 x) = G.face^[hubcapShift nhub j] x := by
  have hn : G.face^[nhub] x = x := by rw [← hx]; exact G.face_iterate_arity x
  rcases j with _ | _ | j'
  · change G.invFace2 x = G.face^[nhub + 0 - 2] x
    apply (G.face_injective.iterate 2)
    rw [← Function.iterate_add_apply, show 2 + (nhub + 0 - 2) = nhub by omega, hn]
    simp [invFace2_face_face']
  · change G.face (G.invFace2 x) = G.face^[nhub + 1 - 2] x
    apply G.face_injective
    rw [invFace2_face_face', ← Function.iterate_succ_apply' G.face,
      show (nhub + 1 - 2).succ = nhub by omega, hn]
  · change G.face^[j' + 2] (G.invFace2 x) = G.face^[j'] x
    rw [Function.iterate_add_apply]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      invFace2_face_face', Function.id_def]

/-- Gonthier's `fit_hubcap_rot`. -/
lemma exactFitp_hubcapRot {nhub : ℕ} {p : Part} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub)
    (hp : G.ExactFitp x p) {j : ℕ} (hj : j < nhub) :
    G.ExactFitp (G.face^[j] (G.invFace2 x)) (hubcapRot nhub j p) := by
  have hsz : p.size = nhub := by rw [← hp.1, hx]
  rw [iterate_invFace2 hx h2, hubcapRot]
  apply (exactFitp_rot _ x).mp hp
  rcases j with _ | _ | j' <;> simp only [hubcapShift] <;> omega

/-- Gonthier's `iter_hub_subn`. -/
lemma iterate_hubSubn {nhub : ℕ} {y : G.Dart} (hy : G.arity y = nhub) {i j : ℕ} (hj : j < nhub) :
    G.face^[hubSubn nhub i j] (G.face^[j] y) = G.face^[i] y := by
  have hn : G.face^[nhub] y = y := by rw [← hy]; exact G.face_iterate_arity y
  rw [← Function.iterate_add_apply, hubSubn]
  split
  · rw [Nat.sub_add_cancel (by assumption)]
  · rw [show i + nhub - j + j = i + nhub by omega, Function.iterate_add_apply, hn]

lemma hubSubn_le {nhub i j : ℕ} (hi : i < nhub) : hubSubn nhub i j ≤ nhub := by
  unfold hubSubn; split <;> omega

/-- **Hubcap bound** (Gonthier's `hubcap_fit_bound`, its discharging part): if `redp` rejects
every part that fits the map, `hubcapCover nhub hc` and `hubcapFit nhub redp rs0 rt0 p hc` hold,
and `x` of arity `nhub ≥ 2` fits `p` exactly, then
`dboundK nhub + Σ_{k < nhub} dbound2 rt0 rs0 (face^k (invFace2 x)) ≤ 0`. -/
theorem hubcap_bound (rs0 rt0 : List Part)
    (hredp : ∀ q (y : G.Dart), redp q = true → ¬ G.ExactFitp y q) {nhub : ℕ} {p : Part}
    {hc : Hubcap} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub) (hp : G.ExactFitp x p)
    (hcov : hubcapCover nhub hc = true) (hfit : hubcapFit nhub redp rs0 rt0 p hc = true) :
    dboundK nhub + ∑ k ∈ Finset.range nhub, G.dbound2 rt0 rs0 (G.face^[k] (G.invFace2 x)) ≤ 0 := by
  apply hubcapCover_sound hcov
  have hx1 : G.arity (G.invFace2 x) = nhub := by rw [arity_invFace2, hx]
  have hidx := hubcapCover_index hcov
  clear hcov
  induction hc with
  | nil => trivial
  | one j b hc ih =>
    simp only [hubcapFit, Bool.and_eq_true] at hfit
    have hj : j < nhub := hidx j (by simp [hubcapOcc])
    refine ⟨?_, ih hfit.2 (fun k hk => hidx k (by simp [hubcapOcc]; omega))⟩
    exact dbound2_le_of_checkDbound2 rs0 rt0 (fun q hq => hredp q _ hq)
      (exactFitp_hubcapRot hx h2 hp hj) hfit.1
  | two j1 j2 b hc ih =>
    simp only [hubcapFit, Bool.and_eq_true] at hfit
    have hj1 : j1 < nhub := hidx j1 (by simp [hubcapOcc])
    have hj2 : j2 < nhub := hidx j2 (by simp [hubcapOcc])
    refine ⟨?_, ih hfit.2 (fun k hk => hidx k (by simp [hubcapOcc]; omega))⟩
    have := dbound2_add_le_of_check2Dbound2 rs0 rt0 hredp (by rw [G.arity_face_iterate]; exact hx1)
      (hubSubn_le hj2) (exactFitp_hubcapRot hx h2 hp hj1) hfit.1
    rwa [iterate_hubSubn hx1 hj1] at this

/-- **Hubcap soundness** (Gonthier's `hubcap_fit_bound`): in a plain cubic pentagonal map where
`redp` rejects every part that fits, a part `p` with a hubcap `hc` satisfying `hubcapCover` and
`hubcapFit` (for the rule fork of its size) fits no dart with a positive discharge score. -/
theorem not_exactFitp_of_hubcap (hG : G.PlainCubicPentagonal)
    (hredp : ∀ q (y : G.Dart), redp q = true → ¬ G.ExactFitp y q) {p : Part} {hc : Hubcap}
    (hcov : hubcapCover p.size hc = true)
    (hfit : hubcapFit p.size redp (druleFork p.size).1 (druleFork p.size).2 p hc = true)
    (hpos : 0 < G.dscore x) : ¬ G.ExactFitp x p := by
  intro hp
  have hx : G.arity x = p.size := hp.1
  have h2 : 2 ≤ p.size := by have := hG.pentagonal x; omega
  have h1 := dscore_le_dboundK_add hG.pentagonal
    (fun y hy => dscore2_face_face_le hG hy) hx
  have h3 := hubcap_bound (druleFork p.size).1 (druleFork p.size).2 hredp hx h2 hp hcov hfit
  simp only [druleFork] at h1 h3
  linarith

end Hypermap

end MetaMathlibExt.FourColor
