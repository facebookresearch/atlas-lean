/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Binary order inside a stack program

A scan from low bits to high bits keeps the last unequal pair in finite
control. As in the comparator used by the densest-subgraph verifier, it
runs in the lengths of the words even when a number is large. This version
uses the shared stack-program exit convention and an arbitrary two-stack
placement in the caller's machine.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Recursive Computability
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Keep the order determined by the most significant unequal bits.**

Source: derived here. -/
def extendOrder (earlier later : Ordering) : Ordering := if later = .eq then earlier else later

/-- **Order of a pair of single binary digits.**

Source: derived here. -/
def bitOrder (a b : Bool) : Ordering :=
  if a = b then .eq else if a then .gt else .lt

private theorem extendOrder_assoc (a b c : Ordering) :
    extendOrder (extendOrder a b) c = extendOrder a (extendOrder b c) := by
  cases c <;> rfl

private theorem compare_bit_tail (a b : Bool) (x y : ℕ) :
    compare (a.toNat + 2 * x) (b.toNat + 2 * y) =
      extendOrder (bitOrder a b) (compare x y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have h' : a.toNat + 2 * x < b.toNat + 2 * y := by cases a <;> cases b <;> simp <;> omega
    rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr h']
    rfl
  · cases a <;> cases b <;> simp [bitOrder, extendOrder, Nat.compare_eq_lt, Nat.compare_eq_gt]
  · have h' : b.toNat + 2 * y < a.toNat + 2 * x := by cases a <;> cases b <;> simp <;> omega
    rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr h']
    rfl

private theorem bitsVal_head_tail (l : List Bool) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal, Nat.add_comm]

private theorem compare_words_tail (a b : List Bool) :
    compare (bitsVal a) (bitsVal b) =
      extendOrder (bitOrder (a.headD false) (b.headD false))
        (compare (bitsVal a.tail) (bitsVal b.tail)) := by
  conv_lhs => rw [bitsVal_head_tail a, bitsVal_head_tail b]
  exact compare_bit_tail _ _ _ _

/-- **Consume a pair of digits and update the finite-control result.** Missing bits are zero.

Source: derived here. -/
def digitStep {L : Type} (a b : K) (pc : Ordering → L) (s : Ordering) :
    TM2.Stmt (fun _ : K => Bool) L Bool :=
  .pop a (fun _ o => o.getD false) <| .branch id
    (.pop b (fun _ o => o.getD false) <| .goto fun y => pc (extendOrder s (bitOrder true y)))
    (.pop b (fun _ o => o.getD false) <| .goto fun y => pc (extendOrder s (bitOrder false y)))

/-- **Scan two binary stacks, returning at the caller's continuation.**

Source: derived here. -/
def digitScan {L : Type} (a b : K) (pc : Ordering → L) (ret : Option Ordering → L)
    (s : Ordering) : TM2.Stmt (fun _ : K => Bool) L Bool :=
  .peek a (fun _ o => o.isSome) <| .branch id (digitStep a b pc s)
    (.peek b (fun _ o => o.isSome) <| .branch id (digitStep a b pc s)
      (.goto fun _ => ret (some s)))

/-- **Destructively compare two little-endian words by bit value.** This interpretation agrees
with `decodeNat` on canonical words, not on every raw word.

Source: derived here. -/
def orderBits (a b : K) : Program K Ordering where
  Lab := Ordering
  fin := Fintype.ofList [.lt, .eq, .gt] (by intro s; cases s <;> decide)
  start := .eq
  prog pc ret s := digitScan a b pc ret s

private theorem scan_consume {L : Type} {M : L → TM2.Stmt (fun _ : K => Bool) L Bool}
    (a b : K) (hab : a ≠ b) (pc : Ordering → L) (ret : Option Ordering → L)
    (hm : ∀ s, M (pc s) = digitScan a b pc ret s) (s : Ordering)
    (S : Store K) (v : Bool) (h : S a ≠ [] ∨ S b ≠ []) :
    Run M 1 ⟨some (pc s), v, S⟩
      ⟨some (pc (extendOrder s (bitOrder ((S a).headD false) ((S b).headD false)))),
        (S b).headD false, setTwo S a b (S a).tail (S b).tail⟩ := by
  apply Run.single
  cases ha : S a with
  | nil =>
    cases hb : S b with
    | nil => simp [ha, hb] at h
    | cons y p => simp [hm, digitScan, digitStep, TM2.stepAux, setTwo, hab.symm, ha, hb]
  | cons x p =>
    cases x <;> simp [hm, digitScan, digitStep, TM2.stepAux, setTwo, hab.symm, ha]

private theorem scan_run {L : Type} (M : L → TM2.Stmt (fun _ : K => Bool) L Bool)
    (a b : K) (hab : a ≠ b) (pc : Ordering → L) (ret : Option Ordering → L)
    (hm : ∀ s, M (pc s) = digitScan a b pc ret s) (s : Ordering) (S : Store K) (v : Bool) :
    ∃ w, RunLe M ((S a).length + (S b).length + 1) ⟨some (pc s), v, S⟩
      ⟨some (ret (some (extendOrder s (compare (bitsVal (S a)) (bitsVal (S b)))))), w,
        setTwo S a b [] []⟩ := by
  by_cases hn : S a = [] ∧ S b = []
  · obtain ⟨ha, hb⟩ := hn
    have ea : update S a [] = S := by rw [← ha, update_eq_self]
    have eb : update S b [] = S := by rw [← hb, update_eq_self]
    have hs : setTwo S a b [] [] = S := by rw [setTwo, ea, eb]
    rw [hs]
    refine ⟨false, (Run.single ?_).le (by simp [ha, hb])⟩
    simp [hm, digitScan, TM2.stepAux, ha, hb, bitsVal, extendOrder]
  · have h : S a ≠ [] ∨ S b ≠ [] := not_and_or.mp hn
    let A := S a
    let B := S b
    let U := setTwo S a b A.tail B.tail
    let r := extendOrder s (bitOrder (A.headD false) (B.headD false))
    have hA : U a = A.tail := by simp [U, setTwo, hab]
    have hB : U b = B.tail := by simp [U, setTwo]
    have hlen : (U a).length + (U b).length < A.length + B.length := by
      have hpos : 0 < A.length ∨ 0 < B.length :=
        h.imp List.length_pos_iff.mpr List.length_pos_iff.mpr
      rw [hA, hB, List.length_tail, List.length_tail]
      omega
    have hstep : Run M 1 ⟨some (pc s), v, S⟩ ⟨some (pc r), B.headD false, U⟩ :=
      scan_consume a b hab pc ret hm s S v h
    obtain ⟨w, hr⟩ := scan_run M a b hab pc ret hm r U (B.headD false)
    have hcmp : extendOrder r (compare (bitsVal (U a)) (bitsVal (U b))) =
        extendOrder s (compare (bitsVal A) (bitsVal B)) := by
      rw [hA, hB, compare_words_tail A B, ← extendOrder_assoc]
    have hstate : setTwo U a b [] [] = setTwo S a b [] [] := by
      funext k
      by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [U, setTwo]
    rw [hcmp, hstate] at hr
    refine ⟨w, ((hstep.le le_rfl).trans hr).mono ?_⟩
    change 1 + ((U a).length + (U b).length + 1) ≤ A.length + B.length + 1
    omega
termination_by (S a).length + (S b).length

/-- **A linear actual TM2 step bound for the word-order program.**

Source: derived here. -/
theorem orderBits_run (a b : K) (hab : a ≠ b) (S : Store K) :
    Works (orderBits a b) ((S a).length + (S b).length + 1) S
      (some (compare (bitsVal (S a)) (bitsVal (S b)), setTwo S a b [] [])) := by
  intro L M pc ret hm v
  obtain ⟨w, hr⟩ := scan_run M a b hab pc ret hm .eq S v
  have h (s : Ordering) : extendOrder .eq s = s := by cases s <;> rfl
  rw [h] at hr
  exact ⟨some _, _, w, hr, rfl⟩

end Cslib.Complexity.PolynomialEncoding.StackWords
