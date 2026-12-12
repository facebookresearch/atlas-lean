/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Karp-Lipton theorem: NP in P/poly collapses PH

Source:
R. M. Karp and R. J. Lipton, "Some connections between nonuniform and uniform complexity
classes", Proceedings of the Twelfth Annual ACM Symposium on Theory of Computing (STOC 1980),
302-309.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.PolynomialHierarchyCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLipton

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity

/-!
# Karp-Lipton theorem: NP in P/poly collapses PH

If `NP` is contained in `P/poly` (polynomial time with polynomial advice), then the polynomial
hierarchy collapses to its second level: `PH = Σ₂^p`. `PH` and `Σ₂^p` are the alternating-
quantifier classes of the shared file; `P/poly` is the advice class.
-/

section Helpers

/-! ### Basic polynomial-time combinators on raw bit strings -/

/-! ### Transparent field extraction with length bounds -/

private def mySplitStep (left right : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def myField (left right : Bool) : Bits → Bits :=
  scan (mySplitStep left right) (fun _ => []) (some false)

private theorem polyMyField (left right : Bool) : IsPolyTime (myField left right) :=
  polyScan _ _ _

private theorem myField_delimit (left right : Bool) (p r : Bits) :
    myField left right (delimit p ++ r) =
      (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (mySplitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, mySplitStep]
  induction p with
  | nil => simpa [myField, delimit, scan, mySplitStep] using tail
  | cons b p ih => cases left <;> simp_all [myField, delimit, scan, mySplitStep]

private theorem myField_delimit_nil (p : Bits) : myField true false (delimit p) = p := by
  simpa using myField_delimit true false p []

private theorem polyId : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

private def fstW (s : Bits) : Bits := unframeBits (myField true false s)

private def sndW (s : Bits) : Bits := unframeBits (myField false true s)

private theorem polyFstW : IsPolyTime fstW := (polyMyField _ _).comp (polyBlocks _ _ _)

private theorem polySndW : IsPolyTime sndW := (polyMyField _ _).comp (polyBlocks _ _ _)

private theorem encode_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_cons (a : Bits) (l : List Bits) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem fstW_delimit (a r : Bits) : fstW (delimit (bitEncode a) ++ r) = a := by
  simp [fstW, myField_delimit, unframeBits_encode]

private theorem tail_delimit (a r : Bits) : myField false true (delimit a ++ r) = r := by
  simp [myField_delimit]

private theorem fstW_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    fstW (bitEncode (a, b)) = a := by
  rw [encode_pair, fstW_delimit]

private theorem sndW_pair (a b : Bits) : sndW (bitEncode (a, b)) = b := by
  simp [sndW, encode_pair, myField_delimit, unframeBits_encode]

private theorem tail_pair {β : Type} [BitstringEncoding β] (a : Bits) (b : β) :
    myField false true (bitEncode (a, b)) = bitEncode b := by
  rw [encode_pair, tail_delimit]

private theorem tail_cons (a : Bits) (l : List Bits) :
    myField false true (bitEncode (a :: l)) = bitEncode l := by
  rw [encode_cons, tail_delimit]

private theorem fstW_nil : fstW ([] : Bits) = [] := by
  simp [fstW, myField, scan, unframeBits, blocks_nil]

private theorem myField_nil (l r : Bool) : myField l r ([] : Bits) = [] := rfl

private theorem bitEncode_nil_list : bitEncode ([] : List Bits) = [] := rfl

private theorem polyNilList : IsPolyTime (fun _ : Bits => ([] : List Bits)) :=
  polyDecode (polyConst [])

private theorem length_encode (a : Bits) : (bitEncode a).length = 3 * a.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list]
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [Cslib.Complexity.DenseSAT.Converter.encSnd, List.flatMap_cons,
      List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem polyPairOf {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → α} {g : Bits → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

private theorem polyConsOf {α : Type} [BitstringEncoding α]
    {f : Bits → α} {g : Bits → List α} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s :: g s) := by
  apply polyDecode
  change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)

private theorem polyLeOf {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide ((a s).length ≤ (b s).length)) :=
  (polyPairOf hb ha).comp polyLengthLe

private theorem polyNot : IsPolyTime (fun b : Bool => !b) := by
  have hh : IsPolyTime (fun s : Bits => s.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  exact polyFromRaw (compl_mem_P hh) (fun b => by cases b <;> rfl)

private theorem polyBoolToBits : IsPolyTime (fun b : Bool => [b]) := isPolyTime_singleton

/-! ### Conditional branching on bit strings via a 7-state stream scan -/

private inductive BranchState
  | start | copyFirstTag | copyFirstBit | skipFirstTag | skipFirstBit | copySecond | done
  deriving DecidableEq

private instance : Fintype BranchState where
  elems := ⟨↑[BranchState.start, .copyFirstTag, .copyFirstBit, .skipFirstTag,
    .skipFirstBit, .copySecond, .done], by decide⟩
  complete q := by cases q <;> decide

private def branchStep : BranchState → Bool → BranchState × Bits
  | .start, true => (.copyFirstTag, [])
  | .start, false => (.skipFirstTag, [])
  | .copyFirstTag, true => (.copyFirstBit, [])
  | .copyFirstTag, false => (.done, [])
  | .copyFirstBit, b => (.copyFirstTag, [b])
  | .skipFirstTag, true => (.skipFirstBit, [])
  | .skipFirstTag, false => (.copySecond, [])
  | .skipFirstBit, _ => (.skipFirstTag, [])
  | .copySecond, b => (.copySecond, [b])
  | .done, _ => (.done, [])

private def selectBranch : Bits → Bits := scan branchStep (fun _ => []) .start

private theorem selectBranch_done (r : Bits) :
    scan branchStep (fun _ => []) .done r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, branchStep] using ih

private theorem selectBranch_copySecond (r : Bits) :
    scan branchStep (fun _ => []) .copySecond r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, branchStep] using ih

private theorem selectBranch_true (a b : Bits) :
    selectBranch ([true] ++ delimit a ++ b) = a := by
  change scan branchStep (fun _ => []) .copyFirstTag (delimit a ++ b) = a
  induction a with
  | nil => simpa [delimit, scan, branchStep] using selectBranch_done b
  | cons x a ih => simpa [delimit, scan, branchStep] using ih

private theorem selectBranch_false (a b : Bits) :
    selectBranch ([false] ++ delimit a ++ b) = b := by
  change scan branchStep (fun _ => []) .skipFirstTag (delimit a ++ b) = b
  induction a with
  | nil => simpa [delimit, scan, branchStep] using selectBranch_copySecond b
  | cons x a ih => simpa [delimit, scan, branchStep] using ih

private theorem polySelectBranch : IsPolyTime selectBranch := polyScan _ _ _

private theorem polyIf {c : Bits → Bool} {f g : Bits → Bits}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => if c s then f s else g s) := by
  have hraw : IsPolyTime (fun s => selectBranch (([c s] ++ delimit (f s)) ++ g s)) :=
    (polyAppend (polyAppend (hc.comp polyBoolToBits) (hf.comp polyDelimit)) hg).comp
      polySelectBranch
  convert hraw using 1
  funext s
  cases hc_eq : c s
  · simpa only [Bool.false_eq_true, ↓reduceIte] using (selectBranch_false (f s) (g s)).symm
  · simpa only [↓reduceIte] using (selectBranch_true (f s) (g s)).symm

/-! ### Length accounting for `myField` and `delimit` -/

private theorem length_delimit_eq (a : Bits) : (delimit a).length = 2 * a.length + 1 := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [delimit, ih]; omega

private theorem field_length_bound (t : Bits) :
    2 * (myField true false t).length + (myField false true t).length ≤ t.length := by
  have hgen : ∀ (q : Option Bool) (s : Bits),
      2 * (scan (mySplitStep true false) (fun _ => []) q s).length +
        (scan (mySplitStep false true) (fun _ => []) q s).length ≤
        s.length + (if q = some true then 1 else 0) := by
    intro q s
    induction s generalizing q with
    | nil => cases q <;> simp [scan]
    | cons b s ih =>
      cases q with
      | none =>
        have := ih none
        simp [scan, mySplitStep] at this ⊢
        omega
      | some f =>
        cases f with
        | false =>
          cases b with
          | false =>
            have := ih none
            simp [scan, mySplitStep] at this ⊢
            omega
          | true =>
            have := ih (some true)
            simp [scan, mySplitStep] at this ⊢
            omega
        | true =>
          have := ih (some false)
          simp [scan, mySplitStep] at this ⊢
          omega
  simpa [myField] using hgen (some false) t

private theorem delimit_field_add_tail_le (t : Bits) :
    (delimit (myField true false t)).length + (myField false true t).length ≤ t.length + 1 := by
  have h := field_length_bound t
  rw [length_delimit_eq]
  omega

private theorem field_left_length_le (t : Bits) : (myField true false t).length ≤ t.length := by
  have h := field_length_bound t
  omega

/-! ### Fixed-length padded framing via `IsPolyTime.iterate` -/

private def pack3 (a b c : Bits) : Bits := delimit a ++ delimit b ++ delimit c

private def f3_1 (s : Bits) : Bits := myField true false s
private def f3_2 (s : Bits) : Bits := myField true false (myField false true s)
private def f3_3 (s : Bits) : Bits := myField true false (myField false true (myField false true s))

private theorem unpack_pack3 (a b c : Bits) :
    f3_1 (pack3 a b c) = a ∧ f3_2 (pack3 a b c) = b ∧ f3_3 (pack3 a b c) = c := by
  simp [f3_1, f3_2, f3_3, pack3, List.append_assoc, myField_delimit, myField_delimit_nil]

private theorem pack3_repack_le (s : Bits) :
    (pack3 (f3_1 s) (f3_2 s) (f3_3 s)).length ≤ s.length + 3 := by
  have h1 := delimit_field_add_tail_le s
  have h2 := delimit_field_add_tail_le (myField false true s)
  have h3 := delimit_field_add_tail_le (myField false true (myField false true s))
  simp only [pack3, f3_1, f3_2, f3_3, List.length_append]
  omega

private def padStep (s : Bits) : Bits :=
  if decide ((f3_1 s).length ≤ (f3_2 s ++ f3_3 s).length) then s
  else pack3 (f3_1 s) (f3_2 s) (false :: f3_3 s)

private theorem polyPadStep : IsPolyTime padStep := by
  have hf1 : IsPolyTime f3_1 := polyMyField true false
  have hf2 : IsPolyTime f3_2 := (polyMyField false true).comp (polyMyField true false)
  have hf3 : IsPolyTime f3_3 :=
    ((polyMyField false true).comp (polyMyField false true)).comp (polyMyField true false)
  have hcond : IsPolyTime (fun s => decide ((f3_1 s).length ≤ (f3_2 s ++ f3_3 s).length)) :=
    polyLeOf hf1 (polyAppend hf2 hf3)
  have hcons : IsPolyTime (fun s => false :: f3_3 s) :=
    polyAppend (polyConst [false]) hf3
  have helse : IsPolyTime (fun s => pack3 (f3_1 s) (f3_2 s) (false :: f3_3 s)) :=
    polyAppend (polyAppend (hf1.comp polyDelimit) (hf2.comp polyDelimit))
      (hcons.comp polyDelimit)
  exact polyIf hcond polyId helse

private theorem padStep_length_le (s : Bits) :
    (bitEncode (padStep s)).length ≤ (bitEncode s).length + 15 := by
  rw [length_encode, length_encode]
  unfold padStep
  split_ifs
  · omega
  · have h := pack3_repack_le s
    simp only [pack3, List.length_append, length_delimit_eq, List.length_cons] at h ⊢
    omega

private def padIter (s : Bits) : Bits := padStep^[(bitEncode s).length + 1] s

private theorem polyPadIter : IsPolyTime padIter :=
  IsPolyTime.iterate polyPadStep 15 padStep_length_le

private theorem padStep_iterate_pack3 (b u pad : Bits) :
    ∀ k : ℕ, padStep^[k] (pack3 b u pad) =
      pack3 b u (List.replicate (min k (b.length - (u.length + pad.length))) false ++ pad) := by
  intro k
  induction k generalizing pad with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hu := unpack_pack3 b u pad
    by_cases hle : b.length ≤ u.length + pad.length
    · have hstep : padStep (pack3 b u pad) = pack3 b u pad := by
        unfold padStep
        rw [hu.1, hu.2.1, hu.2.2]
        simp [hle]
      rw [hstep, ih]
      have h0 : b.length - (u.length + pad.length) = 0 := by omega
      simp [h0]
    · have hstep : padStep (pack3 b u pad) = pack3 b u (false :: pad) := by
        unfold padStep
        rw [hu.1, hu.2.1, hu.2.2]
        simp [hle]
      rw [hstep, ih]
      congr 1
      have hmin : min k (b.length - (u.length + (pad.length + 1))) + 1 =
          min (k + 1) (b.length - (u.length + pad.length)) := by omega
      rw [List.length_cons, ← List.singleton_append (x := false) (l := pad), ← List.append_assoc,
        ← List.replicate_succ', hmin]

private def padDelim (b u : Bits) : Bits :=
  let r := padIter (pack3 b u [])
  delimit (f3_2 r) ++ f3_3 r ++ f3_3 r

private theorem polyPadDelim {fb fu : Bits → Bits} (hb : IsPolyTime fb) (hu : IsPolyTime fu) :
    IsPolyTime (fun s => padDelim (fb s) (fu s)) := by
  have hinit : IsPolyTime (fun s => pack3 (fb s) (fu s) []) :=
    polyAppend (polyAppend (hb.comp polyDelimit) (hu.comp polyDelimit))
      (polyConst (delimit []))
  have hr : IsPolyTime (fun s => padIter (pack3 (fb s) (fu s) [])) := hinit.comp polyPadIter
  have hf2 : IsPolyTime (fun s => f3_2 (padIter (pack3 (fb s) (fu s) []))) :=
    hr.comp ((polyMyField false true).comp (polyMyField true false))
  have hf3 : IsPolyTime (fun s => f3_3 (padIter (pack3 (fb s) (fu s) []))) :=
    hr.comp (((polyMyField false true).comp (polyMyField false true)).comp (polyMyField true false))
  exact polyAppend (polyAppend (hf2.comp polyDelimit) hf3) hf3

private theorem padDelim_spec {b u : Bits} (hle : u.length ≤ b.length) :
    (padDelim b u).length = 2 * b.length + 1 ∧ myField true false (padDelim b u) = u := by
  unfold padDelim padIter
  rw [padStep_iterate_pack3]
  have hge : b.length - (u.length + ([] : Bits).length) ≤
      (bitEncode (pack3 b u [])).length + 1 := by
    rw [length_encode]
    simp only [pack3, List.length_append, length_delimit_eq, List.length_nil]
    omega
  have hmin : min ((bitEncode (pack3 b u [])).length + 1)
      (b.length - (u.length + ([] : Bits).length)) = b.length - u.length := by
    rw [Nat.min_eq_right hge]
    simp
  rw [hmin, List.append_nil]
  dsimp only
  have hu := unpack_pack3 b u (List.replicate (b.length - u.length) false)
  rw [hu.2.1, hu.2.2]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, length_delimit_eq, List.length_replicate]
    omega
  · rw [List.append_assoc, myField_delimit]
    simp

/-! ### Fixed-length query string encoding `(x, u, pref)` -/

private def queryStr (x b u pref : Bits) : Bits :=
  delimit x ++ delimit (padDelim b u) ++ padDelim b pref

private def qX (z : Bits) : Bits := myField true false z
private def qU (z : Bits) : Bits := myField true false (myField true false (myField false true z))
private def qPref (z : Bits) : Bits :=
  myField true false (myField false true (myField false true z))

private theorem queryStr_spec {x b u pref : Bits}
    (hu : u.length ≤ b.length) (hp : pref.length ≤ b.length) :
    (queryStr x b u pref).length = 2 * x.length + 6 * b.length + 5 ∧
      qX (queryStr x b u pref) = x ∧
      qU (queryStr x b u pref) = u ∧
      qPref (queryStr x b u pref) = pref := by
  have hpu := padDelim_spec hu
  have hpp := padDelim_spec hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [queryStr, List.length_append, length_delimit_eq, hpu.1, hpp.1]
    omega
  · simp [qX, queryStr, List.append_assoc, myField_delimit]
  · simp [qU, queryStr, List.append_assoc, myField_delimit, hpu.2]
  · simp [qPref, queryStr, List.append_assoc, myField_delimit, hpp.2]

private theorem polyQueryStr {fx fb fu fpref : Bits → Bits}
    (hx : IsPolyTime fx) (hb : IsPolyTime fb) (hu : IsPolyTime fu) (hp : IsPolyTime fpref) :
    IsPolyTime (fun s => queryStr (fx s) (fb s) (fu s) (fpref s)) :=
  polyAppend (polyAppend (hx.comp polyDelimit) ((polyPadDelim hb hu).comp polyDelimit))
    (polyPadDelim hb hp)

private theorem polyQX : IsPolyTime qX := polyMyField true false
private theorem polyQU : IsPolyTime qU :=
  ((polyMyField false true).comp (polyMyField true false)).comp (polyMyField true false)
private theorem polyQPref : IsPolyTime qPref :=
  ((polyMyField false true).comp (polyMyField false true)).comp (polyMyField true false)

/-! ### Polynomial monotonicity -/

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-! ### Packing 5 bit strings for the greedy witness-finding loop -/

private def pack5 (a b c d e : Bits) : Bits :=
  delimit a ++ delimit b ++ delimit c ++ delimit d ++ delimit e

private def f5_1 (s : Bits) : Bits := myField true false s
private def f5_2 (s : Bits) : Bits := myField true false (myField false true s)
private def f5_3 (s : Bits) : Bits := myField true false (myField false true (myField false true s))
private def f5_4 (s : Bits) : Bits :=
  myField true false (myField false true (myField false true (myField false true s)))
private def f5_5 (s : Bits) : Bits :=
  myField true false
    (myField false true (myField false true (myField false true (myField false true s))))

private theorem unpack_pack5 (a b c d e : Bits) :
    f5_1 (pack5 a b c d e) = a ∧ f5_2 (pack5 a b c d e) = b ∧
      f5_3 (pack5 a b c d e) = c ∧ f5_4 (pack5 a b c d e) = d ∧
      f5_5 (pack5 a b c d e) = e := by
  simp [f5_1, f5_2, f5_3, f5_4, f5_5, pack5, List.append_assoc, myField_delimit,
    myField_delimit_nil]

private theorem pack5_repack_le (s : Bits) :
    (pack5 (f5_1 s) (f5_2 s) (f5_3 s) (f5_4 s) (f5_5 s)).length ≤ s.length + 5 := by
  have h1 := delimit_field_add_tail_le s
  have h2 := delimit_field_add_tail_le (myField false true s)
  have h3 := delimit_field_add_tail_le (myField false true (myField false true s))
  have h4 := delimit_field_add_tail_le
    (myField false true (myField false true (myField false true s)))
  have h5 := delimit_field_add_tail_le
    (myField false true (myField false true (myField false true (myField false true s))))
  simp only [pack5, f5_1, f5_2, f5_3, f5_4, f5_5, List.length_append]
  omega

private theorem polyF5_1 : IsPolyTime f5_1 := polyMyField true false
private theorem polyF5_2 : IsPolyTime f5_2 := (polyMyField false true).comp (polyMyField true false)
private theorem polyF5_3 : IsPolyTime f5_3 :=
  ((polyMyField false true).comp (polyMyField false true)).comp (polyMyField true false)
private theorem polyF5_4 : IsPolyTime f5_4 :=
  (((polyMyField false true).comp (polyMyField false true)).comp (polyMyField false true)).comp
    (polyMyField true false)
private theorem polyF5_5 : IsPolyTime f5_5 :=
  ((((polyMyField false true).comp (polyMyField false true)).comp (polyMyField false true)).comp
    (polyMyField false true)).comp (polyMyField true false)

/-! ### Greedy prefix-extension step and iteration -/

private def greedyStep (R : Bits × List Bits → Bool) (D : Bits × Bits → Bool) (s : Bits) : Bits :=
  let x := f5_1 s
  let b := f5_2 s
  let w := f5_3 s
  let u := f5_4 s
  let pref := f5_5 s
  if R (x, [u, pref]) || decide (b.length ≤ pref.length) then s
  else
    let bit := D (queryStr x b u (pref ++ [true]), w)
    pack5 x b w u (pref ++ [bit])

private theorem polyGreedyStep {R : Bits × List Bits → Bool} {D : Bits × Bits → Bool}
    (hR : IsPolyTime R) (hD : IsPolyTime D) : IsPolyTime (greedyStep R D) := by
  have hR_eval : IsPolyTime (fun s => R (f5_1 s, [f5_4 s, f5_5 s])) :=
    (polyPairOf polyF5_1 (polyConsOf polyF5_4 (polyConsOf polyF5_5 polyNilList))).comp hR
  have hle : IsPolyTime (fun s => decide ((f5_2 s).length ≤ (f5_5 s).length)) :=
    polyLeOf polyF5_2 polyF5_5
  have hcond : IsPolyTime (fun s =>
      R (f5_1 s, [f5_4 s, f5_5 s]) || decide ((f5_2 s).length ≤ (f5_5 s).length)) :=
    IsPolyTime.combine (· || ·) hR_eval hle
  have hq : IsPolyTime (fun s => queryStr (f5_1 s) (f5_2 s) (f5_4 s) (f5_5 s ++ [true])) :=
    polyQueryStr polyF5_1 polyF5_2 polyF5_4 (polyAppend polyF5_5 (polyConst [true]))
  have hbit : IsPolyTime (fun s => D (queryStr (f5_1 s) (f5_2 s) (f5_4 s) (f5_5 s ++ [true]),
      f5_3 s)) :=
    (polyPairOf hq polyF5_3).comp hD
  have helse : IsPolyTime (fun s =>
      pack5 (f5_1 s) (f5_2 s) (f5_3 s) (f5_4 s)
        (f5_5 s ++ [D (queryStr (f5_1 s) (f5_2 s) (f5_4 s) (f5_5 s ++ [true]), f5_3 s)])) :=
    polyAppend
      (polyAppend
        (polyAppend
          (polyAppend (polyF5_1.comp polyDelimit) (polyF5_2.comp polyDelimit))
          (polyF5_3.comp polyDelimit))
        (polyF5_4.comp polyDelimit))
      ((polyAppend polyF5_5 (hbit.comp polyBoolToBits)).comp polyDelimit)
  exact polyIf hcond polyId helse

private theorem greedyStep_length_le (R : Bits × List Bits → Bool) (D : Bits × Bits → Bool)
    (s : Bits) : (bitEncode (greedyStep R D s)).length ≤ (bitEncode s).length + 21 := by
  rw [length_encode, length_encode]
  unfold greedyStep
  dsimp only
  split_ifs
  · omega
  · have h := pack5_repack_le s
    simp only [pack5, List.length_append, length_delimit_eq, List.length_singleton] at h ⊢
    omega

private def findWitness (R : Bits × List Bits → Bool) (D : Bits × Bits → Bool) (s : Bits) : Bits :=
  (greedyStep R D)^[(bitEncode s).length + 1] s

private theorem polyFindWitness {R : Bits × List Bits → Bool} {D : Bits × Bits → Bool}
    (hR : IsPolyTime R) (hD : IsPolyTime D) : IsPolyTime (findWitness R D) :=
  IsPolyTime.iterate (polyGreedyStep hR hD) 21 (greedyStep_length_le R D)

private theorem greedyStep_preserves (R : Bits × List Bits → Bool) (D : Bits × Bits → Bool)
    (x b w u : Bits) :
    ∀ (k : ℕ) (pref : Bits),
      ∃ pref', (greedyStep R D)^[k] (pack5 x b w u pref) = pack5 x b w u pref' := by
  intro k
  induction k with
  | zero => intro pref; exact ⟨pref, rfl⟩
  | succ k ih =>
    intro pref
    rw [Function.iterate_succ_apply]
    unfold greedyStep
    have hu := unpack_pack5 x b w u pref
    dsimp only
    rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
    split_ifs
    · exact ih pref
    · exact ih (pref ++ [D (queryStr x b u (pref ++ [true]), w)])

private theorem greedyStep_finds_witness
    {R : Bits × List Bits → Bool} {D : Bits × Bits → Bool}
    {x b w u : Bits}
    (hD_ok : ∀ pref : Bits, pref.length ≤ b.length →
      (D (queryStr x b u pref, w) = true ↔
        ∃ suf : Bits, (pref ++ suf).length ≤ b.length ∧ R (x, [u, pref ++ suf]) = true)) :
    ∀ (k : ℕ) (pref : Bits),
      (∃ suf : Bits, (pref ++ suf).length ≤ b.length ∧ R (x, [u, pref ++ suf]) = true) →
      b.length - pref.length ≤ k →
      ∃ v : Bits, (greedyStep R D)^[k] (pack5 x b w u pref) = pack5 x b w u v ∧
        v.length ≤ b.length ∧ R (x, [u, v]) = true := by
  intro k
  induction k with
  | zero =>
    intro pref ⟨suf, hlen, hR⟩ hk
    have hsuf : suf = [] := by
      rw [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hsuf
    simp only [List.append_nil] at hlen hR
    exact ⟨pref, rfl, hlen, hR⟩
  | succ k ih =>
    intro pref ⟨suf, hlen, hR⟩ hk
    rw [Function.iterate_succ_apply]
    have hup := unpack_pack5 x b w u pref
    by_cases hdone : R (x, [u, pref]) = true
    · have hcond : (R (x, [u, pref]) || decide (b.length ≤ pref.length)) = true := by
        simp [hdone]
      have hstep : greedyStep R D (pack5 x b w u pref) = pack5 x b w u pref := by
        unfold greedyStep; dsimp only
        rw [hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2, hcond]; rfl
      rw [hstep]
      have hplen : pref.length ≤ b.length := by rw [List.length_append] at hlen; omega
      have hstay : ∀ m : ℕ, (greedyStep R D)^[m] (pack5 x b w u pref) = pack5 x b w u pref := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply, hstep]
          exact ihm
      exact ⟨pref, hstay k, hplen, hdone⟩
    · cases suf with
      | nil =>
        simp only [List.append_nil] at hR
        exact absurd hR hdone
      | cons c suf' =>
        have hlt : pref.length < b.length := by
          simp only [List.length_append, List.length_cons] at hlen
          omega
        have hcond : (R (x, [u, pref]) || decide (b.length ≤ pref.length)) = false := by
          have h1 : R (x, [u, pref]) = false := Bool.eq_false_iff.mpr hdone
          have h2 : decide (b.length ≤ pref.length) = false := decide_eq_false (by omega)
          simp [h1, h2]
        have hstep : greedyStep R D (pack5 x b w u pref) =
            pack5 x b w u (pref ++ [D (queryStr x b u (pref ++ [true]), w)]) := by
          unfold greedyStep; dsimp only
          rw [hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2, hcond]; rfl
        rw [hstep]
        have hpt_le : (pref ++ [true]).length ≤ b.length := by
          simp only [List.length_append, List.length_singleton]; omega
        by_cases hbit : D (queryStr x b u (pref ++ [true]), w) = true
        · rw [hbit]
          have hext := (hD_ok (pref ++ [true]) hpt_le).1 hbit
          exact ih (pref ++ [true]) hext (by simp; omega)
        · have hbitf : D (queryStr x b u (pref ++ [true]), w) = false :=
            Bool.eq_false_iff.mpr hbit
          rw [hbitf]
          have hc : c = false := by
            cases c with
            | false => rfl
            | true =>
              exfalso
              apply hbit
              refine (hD_ok (pref ++ [true]) hpt_le).2 ⟨suf', ?_, ?_⟩
              · simpa [List.append_assoc] using hlen
              · simpa [List.append_assoc] using hR
          subst hc
          have hext : ∃ suf0 : Bits, ((pref ++ [false]) ++ suf0).length ≤ b.length ∧
              R (x, [u, (pref ++ [false]) ++ suf0]) = true :=
            ⟨suf', by simpa [List.append_assoc] using hlen, by simpa [List.append_assoc] using hR⟩
          exact ih (pref ++ [false]) hext (by simp; omega)

/-! ### Main Karp–Lipton step: `NP ⊆ PPoly → PiK 2 ⊆ SigmaK 2` -/

private theorem pi2_subset_sigma2 (hNP : MetaMathlibExt.ComplexityTheory.NP ⊆ PPoly) :
    PiK 2 ⊆ SigmaK 2 := by
  classical
  rintro L ⟨p, R, hR, hL⟩
  -- Step 1: The fixed-length prefix-extension language `L_pref` lies in `NP`.
  let L_pref : DecisionProblem := fun z =>
    decide (∃ suf : Bits, (qPref z ++ suf).length ≤ p.eval (qX z).length ∧
      R (qX z, [qU z, qPref z ++ suf]) = true)
  let V_pref : Bits × Bits → Bool := fun q =>
    let z := q.1
    let suf := q.2
    let v := qPref z ++ suf
    decide (v.length ≤ (List.replicate (p.eval (qX z).length) false).length) &&
      R (qX z, [qU z, v])
  have hV_pref : IsPolyTime V_pref := by
    let vRaw : Bits → Bits := fun s => qPref (fstW s) ++ sndW s
    have hvRaw : IsPolyTime vRaw := polyAppend (polyFstW.comp polyQPref) polySndW
    have hbRaw : IsPolyTime (fun s => List.replicate (p.eval (qX (fstW s)).length) false) :=
      (polyFstW.comp polyQX).comp (polySize p)
    have hleRaw : IsPolyTime (fun s =>
        decide ((vRaw s).length ≤ (List.replicate (p.eval (qX (fstW s)).length) false).length)) :=
      polyLeOf hvRaw hbRaw
    have hRRaw : IsPolyTime (fun s => R (qX (fstW s), [qU (fstW s), vRaw s])) :=
      (polyPairOf (polyFstW.comp polyQX)
        (polyConsOf (polyFstW.comp polyQU) (polyConsOf hvRaw polyNilList))).comp hR
    apply polyFromRaw (IsPolyTime.combine (· && ·) hleRaw hRRaw)
    rintro ⟨z, suf⟩
    simp only [V_pref, vRaw, fstW_pair, sndW_pair]
  have hL_pref_NP : L_pref ∈ MetaMathlibExt.ComplexityTheory.NP := by
    refine ⟨p, V_pref, hV_pref, fun z => ?_⟩
    simp only [L_pref, V_pref, decide_eq_true_eq, Bool.and_eq_true, List.length_replicate]
    constructor
    · rintro ⟨suf, hlen, hRs⟩
      have hxle : (qX z).length ≤ z.length := field_left_length_le z
      have hsle : suf.length ≤ p.eval z.length :=
        (by rw [List.length_append] at hlen; omega : suf.length ≤ p.eval (qX z).length).trans
          (poly_eval_mono p hxle)
      exact ⟨suf, hsle, hlen, hRs⟩
    · rintro ⟨suf, -, hlen, hRs⟩
      exact ⟨suf, hlen, hRs⟩
  -- Step 2: Obtain `P/poly` advice and decider for `L_pref`.
  obtain ⟨q, advice, hadv, D, hD, hL_pref_PPoly⟩ := hNP hL_pref_NP
  -- Step 3: Construct the `Σ₂^p` verifier using `findWitness`.
  let qN : Polynomial ℕ := 2 * Polynomial.X + 6 * p + 5
  let P_bound : Polynomial ℕ := p + q.comp qN
  let runRaw : Bits → Bits := fun s =>
    let x := fstW s
    let b := List.replicate (p.eval x.length) false
    let w := fstW (myField false true s)
    let u := fstW (myField false true (myField false true s))
    f5_5 (findWitness R D (pack5 x b w u []))
  have hrunRaw : IsPolyTime runRaw := by
    have hx : IsPolyTime fstW := polyFstW
    have hb : IsPolyTime (fun s => List.replicate (p.eval (fstW s).length) false) :=
      hx.comp (polySize p)
    have hw : IsPolyTime (fun s => fstW (myField false true s)) :=
      (polyMyField false true).comp polyFstW
    have hu : IsPolyTime (fun s => fstW (myField false true (myField false true s))) :=
      ((polyMyField false true).comp (polyMyField false true)).comp polyFstW
    have hinit : IsPolyTime (fun s =>
        pack5 (fstW s) (List.replicate (p.eval (fstW s).length) false)
          (fstW (myField false true s))
          (fstW (myField false true (myField false true s))) []) :=
      polyAppend
        (polyAppend
          (polyAppend
            (polyAppend (hx.comp polyDelimit) (hb.comp polyDelimit))
            (hw.comp polyDelimit))
          (hu.comp polyDelimit))
        (polyConst (delimit []))
    simpa only [runRaw, Function.comp_def] using
      (hinit.comp (polyFindWitness hR hD)).comp polyF5_5
  let V_sigma : Bits × List Bits → Bool := fun q =>
    let x := q.1
    let w := q.2.getD 0 []
    let u := q.2.getD 1 []
    let b := List.replicate (p.eval x.length) false
    let v := f5_5 (findWitness R D (pack5 x b w u []))
    if u.length ≤ p.eval x.length then
      decide (v.length ≤ p.eval x.length) && R (x, [u, v])
    else true
  have hV_sigma : IsPolyTime V_sigma := by
    have hx : IsPolyTime fstW := polyFstW
    have hb : IsPolyTime (fun s => List.replicate (p.eval (fstW s).length) false) :=
      hx.comp (polySize p)
    have hu : IsPolyTime (fun s => fstW (myField false true (myField false true s))) :=
      ((polyMyField false true).comp (polyMyField false true)).comp polyFstW
    have hu_le : IsPolyTime (fun s =>
        decide ((fstW (myField false true (myField false true s))).length ≤
          (List.replicate (p.eval (fstW s).length) false).length)) :=
      polyLeOf hu hb
    have hv_le : IsPolyTime (fun s =>
        decide ((runRaw s).length ≤ (List.replicate (p.eval (fstW s).length) false).length)) :=
      polyLeOf hrunRaw hb
    have hR_v : IsPolyTime (fun s =>
        R (fstW s, [fstW (myField false true (myField false true s)), runRaw s])) :=
      (polyPairOf hx (polyConsOf hu (polyConsOf hrunRaw polyNilList))).comp hR
    have hbody : IsPolyTime (fun s =>
        decide ((runRaw s).length ≤ (List.replicate (p.eval (fstW s).length) false).length) &&
          R (fstW s, [fstW (myField false true (myField false true s)), runRaw s])) :=
      IsPolyTime.combine (· && ·) hv_le hR_v
    have hfull : IsPolyTime (fun s =>
        !(decide ((fstW (myField false true (myField false true s))).length ≤
            (List.replicate (p.eval (fstW s).length) false).length)) ||
          (decide ((runRaw s).length ≤ (List.replicate (p.eval (fstW s).length) false).length) &&
            R (fstW s, [fstW (myField false true (myField false true s)), runRaw s]))) :=
      IsPolyTime.combine (fun a b => !a || b) hu_le hbody
    apply polyFromRaw hfull
    rintro ⟨x, ws⟩
    have hfst : fstW (bitEncode (x, ws)) = x := fstW_pair x ws
    have hw_eq : fstW (myField false true (bitEncode (x, ws))) = ws.getD 0 [] := by
      rw [tail_pair]
      cases ws with
      | nil => rw [bitEncode_nil_list, fstW_nil]; rfl
      | cons w rest => rw [encode_cons, fstW_delimit]; rfl
    have hu_eq : fstW (myField false true (myField false true (bitEncode (x, ws)))) =
        ws.getD 1 [] := by
      rw [tail_pair]
      cases ws with
      | nil => rw [bitEncode_nil_list, myField_nil, fstW_nil]; rfl
      | cons w rest =>
        rw [tail_cons]
        cases rest with
        | nil => rw [bitEncode_nil_list, fstW_nil]; rfl
        | cons u rest' => rw [encode_cons, fstW_delimit]; rfl
    simp only [V_sigma, runRaw, hfst, hw_eq, hu_eq, List.length_replicate]
    by_cases hule : (ws.getD 1 []).length ≤ p.eval x.length
    · simp only [hule, decide_true, Bool.not_true, Bool.false_or, ↓reduceIte]
    · simp only [hule, decide_false, Bool.not_false, Bool.true_or, ↓reduceIte]
  -- Step 4: Prove `L ∈ SigmaK 2` with bound `P_bound` and verifier `V_sigma`.
  refine ⟨P_bound, V_sigma, hV_sigma, fun x => ?_⟩
  rw [hL x]
  simp only [AltQuant]
  constructor
  · intro hPi
    let b := List.replicate (p.eval x.length) false
    let N := qN.eval x.length
    have hN_eq : N = 2 * x.length + 6 * b.length + 5 := by
      simp [N, qN, b]
    refine ⟨advice N, ?_, fun u _ => ?_⟩
    · have h1 := hadv N
      have h2 : q.eval N ≤ P_bound.eval x.length := by
        simp [P_bound, N, Polynomial.eval_comp]
      exact h1.trans h2
    · simp only [V_sigma, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hule : u.length ≤ p.eval x.length
      · simp only [hule, ↓reduceIte]
        have ⟨v0, hv0_le, hRv0⟩ := hPi u hule
        have hD_ok : ∀ pref : Bits, pref.length ≤ b.length →
            (D (queryStr x b u pref, advice N) = true ↔
              ∃ suf : Bits, (pref ++ suf).length ≤ b.length ∧ R (x, [u, pref ++ suf]) = true) := by
          intro pref hple
          have hq := queryStr_spec (x := x) (by simpa [b] using hule) hple
          have hlen_eq : (queryStr x b u pref).length = N := by rw [hq.1, hN_eq]
          rw [← hlen_eq, ← hL_pref_PPoly (queryStr x b u pref)]
          simp only [L_pref, decide_eq_true_eq, hq.2.1, hq.2.2.1, hq.2.2.2, b,
            List.length_replicate]
        have hsteps : b.length - ([] : Bits).length ≤
            (bitEncode (pack5 x b (advice N) u [])).length + 1 := by
          rw [length_encode]
          simp only [pack5, List.length_append, length_delimit_eq, List.length_nil]
          omega
        have ⟨v, hv_eq, hv_le, hRv⟩ := greedyStep_finds_witness (R := R) (D := D)
          hD_ok ((bitEncode (pack5 x b (advice N) u [])).length + 1)
          [] ⟨v0, by simpa [b] using hv0_le, by simpa using hRv0⟩ hsteps
        have hv_unp : f5_5 (findWitness R D (pack5 x b (advice N) u [])) = v := by
          unfold findWitness
          rw [hv_eq, (unpack_pack5 x b (advice N) u v).2.2.2.2]
        rw [hv_unp]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by simpa [b] using hv_le, hRv⟩
      · simp only [hule, ↓reduceIte]
  · rintro ⟨w, -, hSig⟩ u hule
    have huP : u.length ≤ P_bound.eval x.length := by
      have : p.eval x.length ≤ P_bound.eval x.length := by simp [P_bound]
      exact hule.trans this
    have hV := hSig u huP
    simp only [V_sigma, List.getD_cons_zero, List.getD_cons_succ, hule, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hV
    exact ⟨_, hV.1, hV.2⟩

private theorem altQuant_not (b : ℕ → ℕ) (x : Bits) :
    ∀ (k : ℕ) (ex : Bool) (R : Bits × List Bits → Bool),
      AltQuant b k ex (fun q => !R q) x ↔ ¬ AltQuant b k (!ex) R x
  | 0, _, R => by simp [AltQuant]
  | k + 1, true, R => by
      simp only [AltQuant, Bool.not_true, altQuant_not b x k false, Bool.not_false, not_forall,
        exists_prop]
  | k + 1, false, R => by
      simp only [AltQuant, Bool.not_false, altQuant_not b x k true, Bool.not_true, not_exists,
        not_and]

private theorem sigma2_subset_pi2_of_pi2_subset_sigma2 (h : PiK 2 ⊆ SigmaK 2) :
    SigmaK 2 ⊆ PiK 2 := by
  intro L hL
  obtain ⟨p, R, hR, hLx⟩ := hL
  have hnot_Pi : (fun x => !L x) ∈ PiK 2 := by
    refine ⟨p, fun q => !R q, hR.comp polyNot, fun x => ?_⟩
    rw [altQuant_not, Bool.not_false, ← hLx x]
    simp
  obtain ⟨p', R', hR', hnot_Sig⟩ := h hnot_Pi
  refine ⟨p', fun q => !R' q, hR'.comp polyNot, fun x => ?_⟩
  rw [altQuant_not, Bool.not_false, ← hnot_Sig x]
  simp

end Helpers

/-- **Karp-Lipton theorem: NP in P/poly collapses PH.** If every decision problem in NP belongs to
P/poly (polynomial time with polynomial advice), then the polynomial hierarchy PH equals its
second level $\Sigma_2^p$.

Source: R. M. Karp and R. J. Lipton,
"Some connections between nonuniform and uniform complexity classes", Proceedings of the
Twelfth Annual ACM Symposium on Theory of Computing (STOC 1980), 302-309. -/
public theorem karp_lipton :
    MetaMathlibExt.ComplexityTheory.NP ⊆ PPoly → PH = SigmaK 2 := by
  intro hNP
  have hPi : PiK 2 ⊆ SigmaK 2 := pi2_subset_sigma2 hNP
  have hSig : SigmaK 2 ⊆ PiK 2 := sigma2_subset_pi2_of_pi2_subset_sigma2 hPi
  exact Cslib.PolynomialHierarchyCollapseWanted.ph_eq_SigmaK_of_SigmaK_eq_PiK
    2 (by decide) (Set.Subset.antisymm hSig hPi)

end MetaMathlibExt.Complexity.KeyTheorems.KarpLipton
