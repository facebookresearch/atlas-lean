/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# RFC 9162 §2.1: Merkle Tree Hash, inclusion and consistency proofs

An executable reading of RFC 9162 (Certificate Transparency Version 2.0),
§2.1.1 (the Merkle Tree Hash), §2.1.3.1 and §2.1.3.2 (generating and
verifying inclusion proofs), §2.1.4.1 and §2.1.4.2 (generating and
verifying consistency proofs). The text is RFC 9162, `https://www.rfc-editor.org/rfc/rfc9162.txt` (128,266 octets, SHA-256 `a0e432ce7580c99fcc8faf0cf3f6191f9ce6b4864f949158e020d4ecb295081f`).

The hash function is a parameter: `leafH d` is `HASH(0x00 || d)`, `nodeH l r`
is `HASH(0x01 || l || r)`, and `emptyH` is `HASH()`. Definitions about trees
take the list of leaf hashes (`D.map leafH`), which is how MTH treats its
input once the one-element case has hashed it; `MTH` itself is stated on data.

Errata: one, 8670 (Held for Document Update, editorial), on step 4.b.ii of
§2.1.3.2 and step 6.b.iii of §2.1.4.2: "or fn is 0" is unreachable. The
reading here keeps the published text; both versions behave the same
(`shiftUntilOdd` stops at 0 only when it starts at 0).
-/

namespace Rfc9162Merkle.Spec

/-- The largest power of two smaller than `n`, for `n > 1` (§2.1.1:
"k < n <= 2k"). -/
def splitPoint (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

theorem splitPoint_lt (n : Nat) (h : 1 < n) : splitPoint n < n := by
  have := Nat.log2_self_le (n := n - 1) (by omega)
  unfold splitPoint; omega

theorem le_two_mul_splitPoint (n : Nat) (h : 1 < n) : n ≤ 2 * splitPoint n := by
  have := Nat.lt_log2_self (n := n - 1)
  unfold splitPoint; rw [Nat.pow_succ] at this; omega

theorem splitPoint_pos (n : Nat) : 0 < splitPoint n := Nat.two_pow_pos _

section Tree

variable {β : Type} (nodeH : β → β → β) (emptyH : β)

/-- MTH over the list of leaf hashes (§2.1.1). -/
def mth (l : List β) : β :=
  if h1 : 1 < l.length then
    have _hk := splitPoint_lt l.length h1
    have _hk0 := splitPoint_pos l.length
    nodeH (mth (l.take (splitPoint l.length))) (mth (l.drop (splitPoint l.length)))
  else
    match l with
    | [a] => a
    | _ => emptyH
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- PATH(m, D_n) over the list of leaf hashes (§2.1.3.1). Defined for
`m < n`; returns `[]` on the one-leaf tree (and, outside the domain, on the
empty tree). -/
def path (m : Nat) (l : List β) : List β :=
  if h1 : 1 < l.length then
    have _hk := splitPoint_lt l.length h1
    have _hk0 := splitPoint_pos l.length
    let k := splitPoint l.length
    if m < k then path m (l.take k) ++ [mth nodeH emptyH (l.drop k)]
    else path (m - k) (l.drop k) ++ [mth nodeH emptyH (l.take k)]
  else []
termination_by l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- SUBPROOF(m, D_n, b) over the list of leaf hashes (§2.1.4.1), for
`0 < m <= n`. -/
def subproof : Nat → List β → Bool → List β
  | m, l, b =>
    if m = l.length then (if b then [] else [mth nodeH emptyH l])
    else if h1 : 1 < l.length then
      have _hk := splitPoint_lt l.length h1
      have _hk0 := splitPoint_pos l.length
      let k := splitPoint l.length
      if m ≤ k then subproof m (l.take k) b ++ [mth nodeH emptyH (l.drop k)]
      else subproof (m - k) (l.drop k) false ++ [mth nodeH emptyH (l.take k)]
    else []
termination_by _ l _ => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- PROOF(m, D_n) = SUBPROOF(m, D_n, true) (§2.1.4.1), for `0 < m < n`. -/
def proof (m : Nat) (l : List β) : List β := subproof nodeH emptyH m l true

end Tree

/-- MTH on data (§2.1.1): leaves are hashed with `leafH`. -/
def MTH {α β : Type} (leafH : α → β) (nodeH : β → β → β) (emptyH : β) (D : List α) : β :=
  mth nodeH emptyH (D.map leafH)

/-! ## Verification algorithms (§2.1.3.2, §2.1.4.2) -/

/-- "right-shift both fn and sn equally until either LSB(fn) is set or fn is
0" (§2.1.3.2 step 4.b.ii, §2.1.4.2 step 6.b.iii). -/
def shiftUntilOdd : Nat → Nat → Nat × Nat
  | fn, sn =>
    if h : fn ≠ 0 ∧ fn % 2 = 0 then
      have : fn / 2 < fn := Nat.div_lt_self (by omega) (by decide)
      shiftUntilOdd (fn / 2) (sn / 2)
    else (fn, sn)
termination_by fn => fn

/-- "right-shift both fn and sn equally until LSB(fn) is not set" (§2.1.4.2
step 4). -/
def shiftWhileOdd : Nat → Nat → Nat × Nat
  | fn, sn =>
    if h : fn % 2 = 1 then
      have : fn / 2 < fn := Nat.div_lt_self (by omega) (by decide)
      shiftWhileOdd (fn / 2) (sn / 2)
    else (fn, sn)
termination_by fn => fn

section Verify

variable {β : Type} (nodeH : β → β → β)

/-- Step 4 of §2.1.3.2 over the remaining path: `none` when step 4.a fails. -/
def inclLoop : Nat → Nat → β → List β → Option (Nat × β)
  | _, sn, r, [] => some (sn, r)
  | fn, sn, r, p :: ps =>
    if sn = 0 then none
    else if fn % 2 = 1 ∨ fn = sn then
      let r := nodeH p r
      let (fn, sn) := if fn % 2 = 1 then (fn, sn) else shiftUntilOdd fn sn
      inclLoop (fn / 2) (sn / 2) r ps
    else inclLoop (fn / 2) (sn / 2) (nodeH r p) ps

/-- §2.1.3.2: does the inclusion proof prove `hash` at `leafIndex` in the tree
of `treeSize` leaves with root `rootHash`? -/
def verifyInclusion [DecidableEq β] (leafIndex treeSize : Nat) (hash : β) (inclusionPath : List β)
    (rootHash : β) : Bool :=
  if treeSize ≤ leafIndex then false
  else
    match inclLoop nodeH leafIndex (treeSize - 1) hash inclusionPath with
    | none => false
    | some (sn, r) => decide (sn = 0) && decide (r = rootHash)

/-- Step 6 of §2.1.4.2 over the remaining path. -/
def consLoop : Nat → Nat → β → β → List β → Option (Nat × β × β)
  | _, sn, fr, sr, [] => some (sn, fr, sr)
  | fn, sn, fr, sr, c :: cs =>
    if sn = 0 then none
    else if fn % 2 = 1 ∨ fn = sn then
      let fr := nodeH c fr
      let sr := nodeH c sr
      let (fn, sn) := if fn % 2 = 1 then (fn, sn) else shiftUntilOdd fn sn
      consLoop (fn / 2) (sn / 2) fr sr cs
    else consLoop (fn / 2) (sn / 2) fr (nodeH sr c) cs

/-- Is `n` an exact power of 2? -/
def isPow2 (n : Nat) : Bool := n ≠ 0 && decide (2 ^ Nat.log2 n = n)

/-- §2.1.4.2, for `0 < first < second`. Outside that domain the RFC states no
algorithm; this reading fails. -/
def verifyConsistency [DecidableEq β] (first second : Nat) (firstHash secondHash : β)
    (consistencyPath : List β) : Bool :=
  if ¬ (0 < first ∧ first < second) then false
  else if consistencyPath.isEmpty then false
  else
    let cpath := if isPow2 first then firstHash :: consistencyPath else consistencyPath
    let (fn, sn) := shiftWhileOdd (first - 1) (second - 1)
    match cpath with
    | [] => false
    | c0 :: cs =>
      match consLoop nodeH fn sn c0 c0 cs with
      | none => false
      | some (sn, fr, sr) => decide (fr = firstHash) && decide (sr = secondHash) && decide (sn = 0)

end Verify

end Rfc9162Merkle.Spec
