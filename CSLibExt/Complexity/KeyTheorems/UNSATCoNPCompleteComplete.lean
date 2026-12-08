/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNSAT is coNP-complete

Source:
S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the Third Annual
ACM Symposium on Theory of Computing (STOC 1971), 151-158; L. A. Levin, "Universal search
problems", Problems of Information Transmission 9 (1973), 265-266.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# UNSAT is coNP-complete

UNSAT, the set of unsatisfiable CNF formulas, is `coNP`-complete: it is in `coNP` (its
complement, SAT, is in `NP`), and every `coNP` language polynomial-time many-one reduces to
it, by the Cook-Levin theorem applied to complements. TAUT, the set of tautologies, is
`coNP`-complete for the same reason: a formula is a tautology iff its negation is
unsatisfiable. The instance decodes to a variable count `n` and a CNF formula whose
variables are below `n`; malformed inputs are satisfiable (not in UNSAT).
-/

open Classical in
/-- **UNSAT as a decision problem.** The UNSAT decision problem accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding, to a pair $(n, \varphi)$ of a natural
number $n$ and a CNF formula $\varphi$ such that every variable occurring in $\varphi$ is less
than $n$ and, for every assignment $a$ of booleans to the variables $0, \dots, n - 1$, the
assignment that agrees with $a$ below $n$ and sends every variable $v \ge n$ to false does not
satisfy $\varphi$. -/
noncomputable def unsatDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × Cslib.Logic.LegacyPL.CNF) x with
  | some i => decide ((∀ clause ∈ i.2, ∀ l ∈ clause, l.1 < i.1) ∧
      ∀ assign : Fin i.1 → Bool,
        ¬ Cslib.Logic.LegacyPL.CNF.Satisfies
          (fun v => if h : v < i.1 then assign ⟨v, h⟩ else false) i.2)
  | none => false

namespace unsat_conp_complete_proof

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.CookLevin
open Cslib.Logic.LegacyPL

/-! ### Section 1: Polynomial-time combinators via `StreamScan` and `IsPolyTime.iterate` -/

private lemma length_bitEncode_bits (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change ([true, b, false] ++ bitEncode xs).length = 3 * (xs.length + 1)
    simp [ih]; omega

private lemma decodeNat_cons_of_last_ne_false {b : Bool} {bs : List Bool}
    (hlast : (b :: bs).getLast? ≠ some false) :
    Computability.decodeNat (b :: bs) =
      2 * Computability.decodeNat bs + if b then 1 else 0 := by
  cases bs with
  | nil =>
    cases b with
    | false => exact absurd rfl hlast
    | true => rfl
  | cons c cs =>
    cases b with
    | false =>
      simp only [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum,
        List.cons_ne_nil, ↓reduceIte, PosNum.cast_to_num, PosNum.cast_bit0, Bool.false_eq_true,
        Nat.add_zero]
      push_cast; ring
    | true =>
      simp only [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum,
        List.cons_ne_nil, ↓reduceIte, PosNum.cast_to_num, PosNum.cast_bit1]
      push_cast; ring

private lemma polyComp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => g (f x)) :=
  hf.comp hg

private lemma encodeNat_last_ne_false (n : ℕ) :
    (Computability.encodeNat n).getLast? ≠ some false := by
  intro h
  have hn := normalizeNat_encodeNat n
  unfold normalizeNat at hn
  simp [h] at hn

private lemma polyId : IsPolyTime (fun x : List Bool => x) := by
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () =
      fun x : List Bool => x := by
    funext x
    induction x with
    | nil => rfl
    | cons b xs ih => simpa [scan] using ih
  exact h ▸ polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) ()

private lemma polyConst (k : List Bool) : IsPolyTime (fun _ : List Bool => k) := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => k) () =
      fun _ => k := by
    funext x
    induction x with
    | nil => rfl
    | cons b xs ih => simpa [scan] using ih
  exact h ▸ polyScan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => k) ()

private lemma polyBoolToBits {c : List Bool → Bool} (hc : IsPolyTime c) :
    IsPolyTime (fun x => [c x]) := by
  have h1 : IsPolyTime (fun b : Bool => ([b] : List Bool)) := by
    apply polyEncoded (polyScan (fun (_ : Unit) b => ((), [true, b, false])) (fun _ => []) ())
    intro b
    rfl
  exact hc.comp h1

private lemma polyBitsToBool : IsPolyTime (fun x : List Bool => match x with
    | true :: _ => true | _ => false) := by
  let step : Fin 3 → Bool → Fin 3 × List Bool
    | 0, b => if b then (1, []) else (2, [])
    | 1, b => (2, [b])
    | 2, _ => (2, [])
  let fin : Fin 3 → List Bool
    | 0 => [false]
    | _ => []
  apply polyEncoded (polyScan step fin 0)
  intro x
  cases x with
  | nil => rfl
  | cons b xs =>
    have h2 : ∀ ys, scan step fin 2 ys = [] := by
      intro ys; induction ys with
      | nil => rfl
      | cons _ _ ih => simpa [scan, step] using ih
    have henc : bitEncode (b :: xs) = [true, b, false] ++ bitEncode xs := rfl
    rw [henc]
    cases b <;> simp [scan, step, h2] <;> rfl

private lemma polyScanBool {Q : Type} [Finite Q] (step : Q → Bool → Q × List Bool)
    (finish : Q → Bool) (init : Q) :
    IsPolyTime (fun x : List Bool => match scan step (fun q => [finish q]) init x with
      | true :: _ => true | _ => false) :=
  (polyScan step (fun q => [finish q]) init).comp polyBitsToBool

private def isEmptyFn (x : List Bool) : Bool := x.isEmpty

private lemma polyIsEmpty : IsPolyTime isEmptyFn := by
  let step : Bool → Bool → Bool × List Bool := fun _ _ => (false, [])
  have h : ∀ x : List Bool,
      (match scan step (fun q => [q]) true x with | true :: _ => true | _ => false) =
        x.isEmpty := by
    intro x
    cases x with
    | nil => rfl
    | cons b xs =>
      have hfalse : ∀ ys, scan step (fun q => [q]) false ys = [false] := by
        intro ys; induction ys with
        | nil => rfl
        | cons _ _ ih => simpa [scan, step] using ih
      simp [scan, step, hfalse]
  have heq : (fun x : List Bool => match scan step (fun q => [q]) true x with
      | true :: _ => true | _ => false) = isEmptyFn := funext h
  exact heq ▸ polyScanBool step id true

private def headBoolFn : List Bool → Bool
  | b :: _ => b
  | [] => false

private lemma polyHeadBool : IsPolyTime headBoolFn := by
  let step : Option Bool → Bool → Option Bool × List Bool
    | none, b => (some b, [])
    | some v, _ => (some v, [])
  have h : ∀ x : List Bool,
      (match scan step (fun q => [q.getD false]) none x with | true :: _ => true | _ => false) =
        headBoolFn x := by
    intro x
    cases x with
    | nil => rfl
    | cons b xs =>
      have hsome : ∀ ys, scan step (fun q => [q.getD false]) (some b) ys = [b] := by
        intro ys; induction ys with
        | nil => rfl
        | cons _ _ ih => simpa [scan, step] using ih
      simp only [scan, step, List.nil_append, hsome, headBoolFn]
      cases b <;> rfl
  exact (funext h) ▸ polyScanBool step (fun q => q.getD false) none

private def tailFn : List Bool → List Bool
  | _ :: xs => xs
  | [] => []

private lemma polyTail : IsPolyTime tailFn := by
  let step : Bool → Bool → Bool × List Bool
    | false, _ => (true, [])
    | true, b => (true, [b])
  have h : scan step (fun _ => []) false = tailFn := by
    funext x
    cases x with
    | nil => rfl
    | cons b xs =>
      have htrue : ∀ ys, scan step (fun _ => []) true ys = ys := by
        intro ys; induction ys with
        | nil => rfl
        | cons c ys ih => simpa [scan, step] using ih
      simp [scan, step, htrue, tailFn]
  exact h ▸ polyScan step (fun _ => []) false

private def lenEqOneFn : List Bool → Bool
  | [_] => true
  | _ => false

private lemma polyLenEqOne : IsPolyTime lenEqOneFn := by
  let step : Fin 3 → Bool → Fin 3 × List Bool
    | 0, _ => (1, [])
    | 1, _ => (2, [])
    | 2, _ => (2, [])
  have h : ∀ x : List Bool,
      (match scan step (fun q => [decide (q = 1)]) 0 x with | true :: _ => true | _ => false) =
        lenEqOneFn x := by
    intro x
    rcases x with _ | ⟨a, _ | ⟨b, xs⟩⟩
    · rfl
    · rfl
    · have h2 : ∀ ys, scan step (fun q => [decide (q = 1)]) 2 ys = [false] := by
        intro ys; induction ys with
        | nil => rfl
        | cons _ _ ih => simpa [scan, step] using ih
      simp [scan, step, h2, lenEqOneFn]
  exact (funext h) ▸ polyScanBool step (fun q => decide (q = 1)) 0

private def notFn (b : Bool) : Bool := !b

private lemma polyNot {c : List Bool → Bool} (hc : IsPolyTime c) :
    IsPolyTime (fun x => !(c x)) := by
  have h1 : IsPolyTime notFn := by
    apply polyEncoded (polyScan (fun (_ : Unit) b => ((), [!b])) (fun _ => []) ())
    intro b
    cases b <;> rfl
  exact hc.comp h1

private def selectStep : Fin 7 → Bool → Fin 7 × List Bool
  | 0, true => (1, [])
  | 0, false => (3, [])
  | 1, true => (2, [])
  | 1, false => (5, [])
  | 2, b => (1, [b])
  | 3, true => (4, [])
  | 3, false => (6, [])
  | 4, _ => (3, [])
  | 5, _ => (5, [])
  | 6, b => (6, [b])

private def selectBranch : List Bool → List Bool :=
  scan selectStep (fun _ => []) 0

private lemma selectBranch_spec (c : Bool) (a b : List Bool) :
    selectBranch (c :: delimit a ++ b) = if c then a else b := by
  have h5 : ∀ ys, scan selectStep (fun _ => []) 5 ys = [] := by
    intro ys; induction ys with
    | nil => rfl
    | cons _ _ ih => simpa [scan, selectStep] using ih
  have h6 : ∀ ys, scan selectStep (fun _ => []) 6 ys = ys := by
    intro ys; induction ys with
    | nil => rfl
    | cons d ys ih => simpa [scan, selectStep] using ih
  have h1 : ∀ xs ys, scan selectStep (fun _ => []) 1 (delimit xs ++ ys) = xs := by
    intro xs ys; induction xs with
    | nil => simpa [delimit, scan, selectStep] using h5 ys
    | cons d xs ih => simpa [delimit, scan, selectStep] using ih
  have h3 : ∀ xs ys, scan selectStep (fun _ => []) 3 (delimit xs ++ ys) = ys := by
    intro xs ys; induction xs with
    | nil => simpa [delimit, scan, selectStep] using h6 ys
    | cons d xs ih => simpa [delimit, scan, selectStep] using ih
  cases c
  · simpa [selectBranch, scan, selectStep] using h3 a b
  · simpa [selectBranch, scan, selectStep] using h1 a b

private lemma polyIf {c : List Bool → Bool} {f g : List Bool → List Bool}
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => if c x then f x else g x) := by
  have hcomb : IsPolyTime (fun x => [c x] ++ (delimit (f x) ++ g x)) :=
    polyAppend (polyBoolToBits hc) (polyAppend (hf.comp polyDelimit) hg)
  have heq : (fun x => selectBranch ([c x] ++ (delimit (f x) ++ g x))) =
      fun x => if c x then f x else g x := by
    funext x
    exact selectBranch_spec (c x) (f x) (g x)
  exact heq ▸ hcomb.comp (polyScan selectStep (fun _ => []) 0)

private lemma polyAnd {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) := by
  have h : (fun x => match (if f x then [g x] else [false]) with
      | true :: _ => true | _ => false) = fun x => f x && g x := by
    funext x
    cases f x <;> cases g x <;> rfl
  exact h ▸ (polyIf hf (polyBoolToBits hg) (polyConst [false])).comp polyBitsToBool

private lemma polyBoolEq {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x == g x) := by
  have h : (fun x => match (if f x then [g x] else [!(g x)]) with
      | true :: _ => true | _ => false) = fun x => f x == g x := by
    funext x
    cases f x <;> cases g x <;> rfl
  exact h ▸ (polyIf hf (polyBoolToBits hg) (polyBoolToBits (polyNot hg))).comp polyBitsToBool

private def fstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

private def sndStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [b])
  | some false, b => (if b then some true else none, [])
  | some true, _ => (some false, [])

private def fstF : List Bool → List Bool := scan fstStep (fun _ => []) (some false)
private def sndF : List Bool → List Bool := scan sndStep (fun _ => []) (some false)

private lemma polyFstF : IsPolyTime fstF := polyScan fstStep (fun _ => []) (some false)
private lemma polySndF : IsPolyTime sndF := polyScan sndStep (fun _ => []) (some false)

/-- Universal weight bound for `fstF` and `sndF`: for every bitstring `x`,
`2 * (fstF x).length + (sndF x).length ≤ x.length`. -/
private lemma field_weight_le (x : List Bool) :
    2 * (fstF x).length + (sndF x).length ≤ x.length := by
  have hgen : ∀ (q : Option Bool) (xs : List Bool),
      2 * (scan fstStep (fun _ => []) q xs).length +
        (scan sndStep (fun _ => []) q xs).length ≤
        xs.length + (if q = some true then 1 else 0) := by
    intro q xs
    induction xs generalizing q with
    | nil => cases q <;> simp [scan]
    | cons b xs ih =>
      rcases q with _ | _ | _
      · have h := ih none
        simp only [scan, fstStep, sndStep, List.nil_append, List.cons_append,
          List.length_cons, reduceCtorEq, ↓reduceIte, Nat.add_zero] at h ⊢
        omega
      · cases b
        · have h := ih none
          simp only [scan, fstStep, sndStep, List.nil_append, List.length_cons,
            Option.some.injEq, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Nat.add_zero] at h ⊢
          omega
        · have h := ih (some true)
          simp only [scan, fstStep, sndStep, List.nil_append, List.length_cons,
            Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h ⊢
          omega
      · have h := ih (some false)
        simp only [scan, fstStep, sndStep, List.nil_append, List.cons_append,
          List.length_cons, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h ⊢
        omega
  have h0 := hgen (some false) x
  simpa [fstF, sndF] using h0

@[simp] private lemma fstF_delimit (a b : List Bool) : fstF (delimit a ++ b) = a := by
  have hnone : ∀ ys, scan fstStep (fun _ => []) none ys = [] := by
    intro ys; induction ys with
    | nil => rfl
    | cons _ _ ih => simpa [scan, fstStep] using ih
  unfold fstF
  induction a with
  | nil => simpa [delimit, scan, fstStep] using hnone b
  | cons d a ih => simpa [delimit, scan, fstStep] using ih

@[simp] private lemma sndF_delimit (a b : List Bool) : sndF (delimit a ++ b) = b := by
  have hnone : ∀ ys, scan sndStep (fun _ => []) none ys = ys := by
    intro ys; induction ys with
    | nil => rfl
    | cons _ _ ih => simpa [scan, sndStep] using ih
  unfold sndF
  induction a with
  | nil => simpa [delimit, scan, sndStep] using hnone b
  | cons d a ih => simpa [delimit, scan, sndStep] using ih

private lemma length_delimit_eq (a : List Bool) : (delimit a).length = 2 * a.length + 1 := by
  induction a with
  | nil => rfl
  | cons _ xs ih => simp [delimit, ih]; omega

private def pack3 (a b c : List Bool) : List Bool := delimit a ++ delimit b ++ c

/-! ### Section 2: Polynomial-time comparison of normalized LSB-first binary naturals -/

private def ltStep (s : List Bool) : List Bool :=
  let a := fstF s
  let r := sndF s
  let b := fstF r
  let st := sndF r
  if isEmptyFn a && isEmptyFn b then s
  else if isEmptyFn a then pack3 [] [] [true]
  else if isEmptyFn b then pack3 [] [] []
  else
    let st' := if headBoolFn a == headBoolFn b then st else if headBoolFn b then [true] else []
    pack3 (tailFn a) (tailFn b) st'

private lemma polyLtStep : IsPolyTime ltStep := by
  have ha : IsPolyTime fstF := polyFstF
  have hr : IsPolyTime sndF := polySndF
  have hb : IsPolyTime (fun s => fstF (sndF s)) := hr.comp polyFstF
  have hst : IsPolyTime (fun s => sndF (sndF s)) := hr.comp polySndF
  have haE : IsPolyTime (fun s => isEmptyFn (fstF s)) := ha.comp polyIsEmpty
  have hbE : IsPolyTime (fun s => isEmptyFn (fstF (sndF s))) := hb.comp polyIsEmpty
  have haH : IsPolyTime (fun s => headBoolFn (fstF s)) := ha.comp polyHeadBool
  have hbH : IsPolyTime (fun s => headBoolFn (fstF (sndF s))) := hb.comp polyHeadBool
  have hst' : IsPolyTime (fun s =>
      if headBoolFn (fstF s) == headBoolFn (fstF (sndF s)) then sndF (sndF s)
      else if headBoolFn (fstF (sndF s)) then [true] else []) :=
    polyIf (polyBoolEq haH hbH) hst (polyIf hbH (polyConst [true]) (polyConst []))
  have hstep : IsPolyTime (fun s =>
      pack3 (tailFn (fstF s)) (tailFn (fstF (sndF s)))
        (if headBoolFn (fstF s) == headBoolFn (fstF (sndF s)) then sndF (sndF s)
          else if headBoolFn (fstF (sndF s)) then [true] else [])) := by
    unfold pack3
    exact polyAppend (polyAppend ((ha.comp polyTail).comp polyDelimit)
      ((hb.comp polyTail).comp polyDelimit)) hst'
  exact polyIf (polyAnd haE hbE) polyId
    (polyIf haE (polyConst (pack3 [] [] [true]))
      (polyIf hbE (polyConst (pack3 [] [] [])) hstep))

private lemma ltStep_length_le (s : List Bool) : (ltStep s).length ≤ s.length + 3 := by
  unfold ltStep
  dsimp only
  set a := fstF s
  set r := sndF s
  set b := fstF r
  set st := sndF r
  have hw1 : 2 * a.length + r.length ≤ s.length := field_weight_le s
  have hw2 : 2 * b.length + st.length ≤ r.length := field_weight_le r
  have hta : (tailFn a).length ≤ a.length - 1 := by cases a <;> simp [tailFn]
  have htb : (tailFn b).length ≤ b.length - 1 := by cases b <;> simp [tailFn]
  split_ifs
  · omega
  · simp [pack3, delimit]
  · simp [pack3, delimit]
  · simp only [pack3, List.length_append, length_delimit_eq]
    have ha_pos : 1 ≤ a.length := by
      cases ha : a with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    have hb_pos : 1 ≤ b.length := by
      cases hb : b with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    omega
  · simp only [pack3, List.length_append, length_delimit_eq, List.length_singleton]
    have ha_pos : 1 ≤ a.length := by
      cases ha : a with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    have hb_pos : 1 ≤ b.length := by
      cases hb : b with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    omega
  · simp only [pack3, List.length_append, length_delimit_eq, List.length_nil]
    have ha_pos : 1 ≤ a.length := by
      cases ha : a with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    have hb_pos : 1 ≤ b.length := by
      cases hb : b with | nil => simp_all [isEmptyFn] | cons _ _ => simp
    omega

private def ltNatBits (x : List Bool) : Bool :=
  let init := pack3 (fstF x) (sndF x) []
  let res := ltStep^[(bitEncode init).length + 1] init
  match sndF (sndF res) with
  | true :: _ => true
  | _ => false

private lemma polyLtNatBits : IsPolyTime ltNatBits := by
  have hinit : IsPolyTime (fun x : List Bool => pack3 (fstF x) (sndF x) []) := by
    unfold pack3
    exact polyAppend (polyAppend (polyFstF.comp polyDelimit) (polySndF.comp polyDelimit))
      (polyConst [])
  have hiter : IsPolyTime (fun s : List Bool => ltStep^[(bitEncode s).length + 1] s) :=
    IsPolyTime.iterate polyLtStep 9 fun s => by
      rw [length_bitEncode_bits, length_bitEncode_bits]
      have h := ltStep_length_le s
      omega
  exact ((hinit.comp hiter).comp (polySndF.comp polySndF)).comp polyBitsToBool

private lemma ltStep_iterate_spec : ∀ (k : ℕ) (a b st : List Bool),
    a.getLast? ≠ some false → b.getLast? ≠ some false →
    a.length + b.length ≤ k →
    ltStep^[k] (pack3 a b st) =
      pack3 [] [] (if a.length < b.length then [true]
        else if b.length < a.length then []
        else if Computability.decodeNat a < Computability.decodeNat b then [true]
        else if Computability.decodeNat b < Computability.decodeNat a then []
        else st) := by
  intro k
  induction k with
  | zero =>
    intro a b st _ _ hlen
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; subst hb
    simp [Computability.decodeNat]
  | succ k ih =>
    intro a b st ha_last hb_last hlen
    rw [Function.iterate_succ_apply]
    have hfst : fstF (pack3 a b st) = a := by
      unfold pack3; rw [List.append_assoc, fstF_delimit]
    have hsnd : sndF (pack3 a b st) = delimit b ++ st := by
      unfold pack3; rw [List.append_assoc, sndF_delimit]
    cases a with
    | nil =>
      cases b with
      | nil =>
        have hstep : ltStep (pack3 [] [] st) = pack3 [] [] st := by
          simp [ltStep, hfst, hsnd, isEmptyFn]
        rw [hstep]
        simpa [Computability.decodeNat] using ih [] [] st (by simp) (by simp) (by simp)
      | cons b0 bs =>
        have hstep : ltStep (pack3 [] (b0 :: bs) st) = pack3 [] [] [true] := by
          simp [ltStep, hfst, hsnd, isEmptyFn]
        rw [hstep]
        simpa [Computability.decodeNat] using ih [] [] [true] (by simp) (by simp) (by simp)
    | cons a0 as =>
      cases b with
      | nil =>
        have hstep : ltStep (pack3 (a0 :: as) [] st) = pack3 [] [] [] := by
          simp [ltStep, hfst, hsnd, isEmptyFn]
        rw [hstep]
        simpa [Computability.decodeNat] using ih [] [] [] (by simp) (by simp) (by simp)
      | cons b0 bs =>
        set st' := if a0 == b0 then st else if b0 then [true] else []
        have hstep : ltStep (pack3 (a0 :: as) (b0 :: bs) st) = pack3 as bs st' := by
          simp [ltStep, hfst, hsnd, isEmptyFn, headBoolFn, tailFn, st']
        have has_last : as.getLast? ≠ some false := by
          cases as with
          | nil => simp
          | cons c cs => simpa [List.getLast?_cons_cons] using ha_last
        have hbs_last : bs.getLast? ≠ some false := by
          cases bs with
          | nil => simp
          | cons c cs => simpa [List.getLast?_cons_cons] using hb_last
        rw [hstep, ih as bs st' has_last hbs_last (by simp at hlen; omega)]
        congr 1
        have hdecA := decodeNat_cons_of_last_ne_false ha_last
        have hdecB := decodeNat_cons_of_last_ne_false hb_last
        by_cases hlt1 : as.length < bs.length
        · simp [hlt1]
        · by_cases hlt2 : bs.length < as.length
          · simp [hlt1, hlt2]
          · have hlen_eq : as.length = bs.length := by omega
            have h1' : ¬ (a0 :: as).length < (b0 :: bs).length := by simp; omega
            have h2' : ¬ (b0 :: bs).length < (a0 :: as).length := by simp; omega
            simp only [hlt1, hlt2, h1', h2', ↓reduceIte, hdecA, hdecB]
            by_cases h1 : Computability.decodeNat as < Computability.decodeNat bs
            · have hlt : 2 * Computability.decodeNat as + (if a0 then 1 else 0) <
                  2 * Computability.decodeNat bs + (if b0 then 1 else 0) := by
                cases a0 <;> cases b0 <;> simp <;> omega
              simp [h1, hlt]
            · by_cases h2 : Computability.decodeNat bs < Computability.decodeNat as
              · have hgt : 2 * Computability.decodeNat bs + (if b0 then 1 else 0) <
                    2 * Computability.decodeNat as + (if a0 then 1 else 0) := by
                  cases a0 <;> cases b0 <;> simp <;> omega
                have hnotlt : ¬ (2 * Computability.decodeNat as + (if a0 then 1 else 0) <
                    2 * Computability.decodeNat bs + (if b0 then 1 else 0)) := by omega
                simp [h1, h2, hgt, hnotlt]
              · have heq : Computability.decodeNat as = Computability.decodeNat bs := by omega
                rw [heq]
                cases a0 <;> cases b0 <;> simp [st']

private lemma length_encodeNat_lt_iff {v n : ℕ}
    (hlt : (Computability.encodeNat v).length < (Computability.encodeNat n).length) :
    v < n := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hlt
  have hv : v < 2 ^ v.size := Nat.lt_size_self v
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hlt
  have hn : 2 ^ (n.size - 1) ≤ n := by
    have hns : 1 ≤ n.size := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hlt; simp at hlt)
    have h1 : n.size - 1 < n.size := by omega
    by_contra hlt'
    push Not at hlt'
    have hle : n.size ≤ n.size - 1 := Nat.size_le.mpr hlt'
    omega
  have hpow : 2 ^ v.size ≤ 2 ^ (n.size - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma ltNatBits_encodeNat (v n : ℕ) :
    ltNatBits (delimit (Computability.encodeNat v) ++ Computability.encodeNat n) =
      decide (v < n) := by
  unfold ltNatBits
  simp only [fstF_delimit, sndF_delimit]
  set a := Computability.encodeNat v
  set b := Computability.encodeNat n
  have hlen : a.length + b.length ≤ (bitEncode (pack3 a b [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [pack3, List.length_append, length_delimit_eq]
    omega
  rw [ltStep_iterate_spec _ a b [] (encodeNat_last_ne_false v) (encodeNat_last_ne_false n) hlen]
  have hsnd : sndF (sndF (pack3 [] [] (if a.length < b.length then [true]
      else if b.length < a.length then []
      else if Computability.decodeNat a < Computability.decodeNat b then [true]
      else if Computability.decodeNat b < Computability.decodeNat a then []
      else []))) =
      (if a.length < b.length then [true]
      else if b.length < a.length then []
      else if Computability.decodeNat a < Computability.decodeNat b then [true]
      else if Computability.decodeNat b < Computability.decodeNat a then []
      else []) := by
    unfold pack3; rw [List.append_assoc, sndF_delimit, sndF_delimit]
  rw [hsnd]
  have hda : Computability.decodeNat a = v := Computability.decode_encodeNat v
  have hdb : Computability.decodeNat b = n := Computability.decode_encodeNat n
  rw [hda, hdb]
  by_cases h1 : a.length < b.length
  · have hvn : v < n := length_encodeNat_lt_iff h1
    simp [h1, hvn]
  · by_cases h2 : b.length < a.length
    · have hnv : n < v := length_encodeNat_lt_iff h2
      have hnot : ¬ v < n := by omega
      simp [h1, h2, hnot]
    · by_cases h3 : v < n
      · simp [h1, h2, h3]
      · by_cases h4 : n < v
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

/-! ### Section 3: `satToUnsat` (polynomial-time reduction from `encodeCNF` to `bitEncode`) -/

private def stripUnaryStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [])
  | false, false => (true, [])
  | true, b => (true, [b])

private def stripUnary : List Bool → List Bool :=
  scan stripUnaryStep (fun _ => []) false

private lemma polyStripUnary : IsPolyTime stripUnary :=
  polyScan stripUnaryStep (fun _ => []) false

private lemma stripUnary_spec (m : ℕ) (rest : List Bool) :
    stripUnary (List.replicate m true ++ false :: rest) = rest := by
  have htrue : ∀ ys, scan stripUnaryStep (fun _ => []) true ys = ys := by
    intro ys; induction ys with
    | nil => rfl
    | cons b ys ih => simpa [scan, stripUnaryStep] using ih
  unfold stripUnary
  induction m with
  | zero => simpa [scan, stripUnaryStep] using htrue rest
  | succ m ih => simpa [List.replicate_succ, scan, stripUnaryStep] using ih

/-- Read the first literal after a unary count `1^(k+1) 0` (leaving `1^k 0 ++ rest`). -/
private def dropFirstLitStep : Fin 6 → Bool → Fin 6 × List Bool
  | 0, true => (1, [])
  | 0, false => (5, [false])
  | 1, true => (1, [true])
  | 1, false => (2, [false])
  | 2, true => (3, [])
  | 2, false => (4, [])
  | 3, _ => (2, [])
  | 4, _ => (5, [])
  | 5, b => (5, [b])

private def dropFirstLit : List Bool → List Bool :=
  scan dropFirstLitStep (fun _ => []) 0

private lemma polyDropFirstLit : IsPolyTime dropFirstLit :=
  polyScan dropFirstLitStep (fun _ => []) 0

private def takeFirstLitStep : Fin 6 → Bool → Fin 6 × List Bool
  | 0, true => (1, [])
  | 0, false => (5, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (3, [true])
  | 2, false => (4, [false])
  | 3, b => (2, [b])
  | 4, b => (5, [b])
  | 5, _ => (5, [])

private def takeFirstLit : List Bool → List Bool :=
  scan takeFirstLitStep (fun _ => []) 0

private lemma polyTakeFirstLit : IsPolyTime takeFirstLit :=
  polyScan takeFirstLitStep (fun _ => []) 0

private lemma drop_take_length_le (x : List Bool) :
    (dropFirstLit x).length + (takeFirstLit x).length ≤ x.length := by
  have hgen : ∀ (q : Fin 6) (xs : List Bool),
      (scan dropFirstLitStep (fun _ => []) q xs).length +
        (scan takeFirstLitStep (fun _ => []) q xs).length ≤ xs.length := by
    intro q xs
    induction xs generalizing q with
    | nil => simp [scan]
    | cons b xs ih =>
      fin_cases q <;> cases b <;>
        simp only [scan, dropFirstLitStep, takeFirstLitStep, List.length_cons,
          List.nil_append, List.cons_append]
      · have h := ih 5; omega
      · have h := ih 1; omega
      · have h := ih 2; omega
      · have h := ih 1; omega
      · have h := ih 4; omega
      · have h := ih 3; omega
      · have h := ih 2; omega
      · have h := ih 2; omega
      · have h := ih 5; omega
      · have h := ih 5; omega
      · have h := ih 5; omega
      · have h := ih 5; omega
  exact hgen 0 x

private lemma dropFirstLit_spec (k : ℕ) (l : ℕ × Bool) (rest : List Bool) :
    dropFirstLit (List.replicate (k + 1) true ++ false :: encodeLit l ++ rest) =
      List.replicate k true ++ false :: rest := by
  have h5 : ∀ ys, scan dropFirstLitStep (fun _ => []) 5 ys = ys := by
    intro ys; induction ys with
    | nil => rfl
    | cons b ys ih => simpa [scan, dropFirstLitStep] using ih
  have h2 : ∀ bits pol ys,
      scan dropFirstLitStep (fun _ => []) 2 (delimit bits ++ pol :: ys) = ys := by
    intro bits pol ys; induction bits with
    | nil => simpa [delimit, scan, dropFirstLitStep] using h5 ys
    | cons b bits ih => simpa [delimit, scan, dropFirstLitStep] using ih
  have h1 : ∀ m ys,
      scan dropFirstLitStep (fun _ => []) 1 (List.replicate m true ++ false :: encodeLit l ++ ys) =
        List.replicate m true ++ false :: ys := by
    intro m ys; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append, scan, dropFirstLitStep,
        encodeLit, encodeNatPrefix, List.append_assoc]
      congr 1
      simpa using h2 (Computability.encodeNat l.1) l.2 ys
    | succ m ih =>
      simpa [List.replicate_succ, scan, dropFirstLitStep] using ih
  simpa [dropFirstLit, List.replicate_succ, scan, dropFirstLitStep] using h1 k rest

private lemma takeFirstLit_spec (k : ℕ) (l : ℕ × Bool) (rest : List Bool) :
    takeFirstLit (List.replicate (k + 1) true ++ false :: encodeLit l ++ rest) =
      encodeLit l := by
  have h5 : ∀ ys, scan takeFirstLitStep (fun _ => []) 5 ys = [] := by
    intro ys; induction ys with
    | nil => rfl
    | cons b ys ih => simpa [scan, takeFirstLitStep] using ih
  have h2 : ∀ bits pol ys,
      scan takeFirstLitStep (fun _ => []) 2 (delimit bits ++ pol :: ys) =
        delimit bits ++ [pol] := by
    intro bits pol ys; induction bits with
    | nil => simpa [delimit, scan, takeFirstLitStep] using h5 ys
    | cons b bits ih => simpa [delimit, scan, takeFirstLitStep] using ih
  have h1 : ∀ m ys,
      scan takeFirstLitStep (fun _ => []) 1 (List.replicate m true ++ false :: encodeLit l ++ ys) =
        encodeLit l := by
    intro m ys; induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append, scan, takeFirstLitStep,
        encodeLit, encodeNatPrefix, List.append_assoc]
      simpa using h2 (Computability.encodeNat l.1) l.2 ys
    | succ m ih =>
      simpa [List.replicate_succ, scan, takeFirstLitStep] using ih
  simpa [takeFirstLit, List.replicate_succ, scan, takeFirstLitStep] using h1 k rest

private def cnfToBitStep (s : List Bool) : List Bool :=
  let rem := fstF (fstF s)
  let r := sndF s
  let cur := fstF r
  let acc := sndF r
  if isEmptyFn rem then s
  else if headBoolFn rem then
    pack3 (delimit (dropFirstLit rem)) (cur ++ delimit (takeFirstLit rem)) acc
  else
    pack3 (delimit (tailFn rem)) [] (acc ++ delimit cur)

private lemma polyCnfToBitStep : IsPolyTime cnfToBitStep := by
  have hrem : IsPolyTime (fun s => fstF (fstF s)) := polyFstF.comp polyFstF
  have hr : IsPolyTime sndF := polySndF
  have hcur : IsPolyTime (fun s => fstF (sndF s)) := hr.comp polyFstF
  have hacc : IsPolyTime (fun s => sndF (sndF s)) := hr.comp polySndF
  have hbr1 : IsPolyTime (fun s =>
      pack3 (delimit (dropFirstLit (fstF (fstF s))))
        (fstF (sndF s) ++ delimit (takeFirstLit (fstF (fstF s)))) (sndF (sndF s))) := by
    unfold pack3
    exact polyAppend (polyAppend (((hrem.comp polyDropFirstLit).comp polyDelimit).comp polyDelimit)
      ((polyAppend hcur ((hrem.comp polyTakeFirstLit).comp polyDelimit)).comp polyDelimit)) hacc
  have hbr2 : IsPolyTime (fun s =>
      pack3 (delimit (tailFn (fstF (fstF s)))) [] (sndF (sndF s) ++ delimit (fstF (sndF s)))) := by
    unfold pack3
    exact polyAppend (polyAppend (((hrem.comp polyTail).comp polyDelimit).comp polyDelimit)
      (polyConst (delimit []))) (polyAppend hacc (hcur.comp polyDelimit))
  exact polyIf (hrem.comp polyIsEmpty) polyId
    (polyIf (hrem.comp polyHeadBool) hbr1 hbr2)

private lemma cnfToBitStep_length_le (s : List Bool) :
    (cnfToBitStep s).length ≤ s.length + 6 := by
  unfold cnfToBitStep
  dsimp only
  set p1 := fstF s
  set rem := fstF p1
  set r := sndF s
  set cur := fstF r
  set acc := sndF r
  have hw1 : 2 * p1.length + r.length ≤ s.length := field_weight_le s
  have hw2 : 2 * cur.length + acc.length ≤ r.length := field_weight_le r
  have hw3 : 2 * rem.length + (sndF p1).length ≤ p1.length := field_weight_le p1
  split_ifs
  · omega
  · simp only [pack3, List.length_append, length_delimit_eq]
    have hdt := drop_take_length_le rem
    omega
  · simp only [pack3, List.length_append, length_delimit_eq, List.length_nil]
    have htr : (tailFn rem).length ≤ rem.length := by cases rem <;> simp [tailFn]
    omega

private lemma cnfToBitStep_clause (ls : CNFClause) (rest cur acc : List Bool) :
    ∀ k, ls.length + 1 ≤ k →
      cnfToBitStep^[k] (pack3 (delimit (encodeClause ls ++ rest)) cur acc) =
        cnfToBitStep^[k - (ls.length + 1)]
          (pack3 (delimit rest) [] (acc ++ delimit (cur ++ bitEncode ls))) := by
  induction ls generalizing cur with
  | nil =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply]
    have hstep : cnfToBitStep (pack3 (delimit (encodeClause [] ++ rest)) cur acc) =
        pack3 (delimit rest) [] (acc ++ delimit cur) := by
      have hfst : fstF (fstF (pack3 (delimit (encodeClause [] ++ rest)) cur acc)) =
          false :: rest := by
        unfold pack3
        rw [List.append_assoc, fstF_delimit, ← List.append_nil (delimit _), fstF_delimit]
        rfl
      have hsnd : sndF (pack3 (delimit (encodeClause [] ++ rest)) cur acc) =
          delimit cur ++ acc := by
        unfold pack3; rw [List.append_assoc, sndF_delimit]
      simp [cnfToBitStep, hfst, hsnd, isEmptyFn, headBoolFn, tailFn]
    rw [hstep]
    have hnil : bitEncode ([] : CNFClause) = [] := rfl
    rw [hnil, List.append_nil]
  | cons l ls ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have henc : encodeClause (l :: ls) ++ rest =
        List.replicate (ls.length + 1) true ++ false :: encodeLit l ++
          (ls.flatMap encodeLit ++ rest) := by
      simp [encodeClause, List.append_assoc]
    have hstep : cnfToBitStep (pack3 (delimit (encodeClause (l :: ls) ++ rest)) cur acc) =
        pack3 (delimit (encodeClause ls ++ rest)) (cur ++ delimit (encodeLit l)) acc := by
      have hfst : fstF (fstF (pack3 (delimit (encodeClause (l :: ls) ++ rest)) cur acc)) =
          encodeClause (l :: ls) ++ rest := by
        unfold pack3
        rw [List.append_assoc, fstF_delimit, ← List.append_nil (delimit _), fstF_delimit]
      have hsnd : sndF (pack3 (delimit (encodeClause (l :: ls) ++ rest)) cur acc) =
          delimit cur ++ acc := by
        unfold pack3; rw [List.append_assoc, sndF_delimit]
      have hnonempty : isEmptyFn (encodeClause (l :: ls) ++ rest) = false := by
        simp [encodeClause, List.replicate_succ, isEmptyFn]
      have hhead : headBoolFn (encodeClause (l :: ls) ++ rest) = true := by
        simp [encodeClause, List.replicate_succ, headBoolFn]
      simp only [cnfToBitStep, hfst, hsnd, fstF_delimit, sndF_delimit, hnonempty, hhead,
        Bool.false_eq_true, ↓reduceIte]
      rw [henc, dropFirstLit_spec, takeFirstLit_spec]
      simp [encodeClause, List.append_assoc]
    rw [hstep]
    have hrec := ih (cur ++ delimit (encodeLit l)) k' (by simp at hk; omega)
    rw [hrec]
    have hsub : k' + 1 - ((l :: ls).length + 1) = k' - (ls.length + 1) := by simp
    rw [hsub]
    have hbit : bitEncode (l :: ls) = delimit (encodeLit l) ++ bitEncode ls := by
      change delimit (delimit (Computability.encodeNat l.1) ++ [l.2]) ++ bitEncode ls = _
      rfl
    rw [hbit, List.append_assoc]

private lemma cnfToBitStep_cnf (φ : CNF) (acc : List Bool) :
    ∀ k, (φ.flatMap encodeClause).length ≤ k →
      cnfToBitStep^[k] (pack3 (delimit (φ.flatMap encodeClause)) [] acc) =
        pack3 (delimit []) [] (acc ++ bitEncode φ) := by
  induction φ generalizing acc with
  | nil =>
    intro k _
    have hidle : ∀ m, cnfToBitStep^[m] (pack3 (delimit []) [] acc) =
        pack3 (delimit []) [] acc := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        have hfst : fstF (fstF (pack3 (delimit []) [] acc)) = [] := by
          unfold pack3; rw [List.append_assoc, fstF_delimit, ← List.append_nil (delimit []),
            fstF_delimit]
        simp [cnfToBitStep, hfst, isEmptyFn]
    have hnil : bitEncode ([] : CNF) = [] := rfl
    simpa [hnil] using hidle k
  | cons c cs ih =>
    intro k hk
    have hlen_c : c.length + 1 ≤ (encodeClause c).length := by
      simp [encodeClause]
    have hlen_total : c.length + 1 ≤ k := by
      simp only [List.flatMap_cons, List.length_append] at hk
      omega
    rw [List.flatMap_cons, cnfToBitStep_clause c (cs.flatMap encodeClause) [] acc k hlen_total]
    simp only [List.nil_append]
    have hrem : (cs.flatMap encodeClause).length ≤ k - (c.length + 1) := by
      simp only [List.flatMap_cons, List.length_append] at hk
      omega
    rw [ih (acc ++ delimit (bitEncode c)) (k - (c.length + 1)) hrem]
    have hbit : bitEncode (c :: cs) = delimit (bitEncode c) ++ bitEncode cs := rfl
    rw [hbit, List.append_assoc]

private def powTwoEncodeStep (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [false])

private def encodePowTwo (x : List Bool) : List Bool :=
  scan powTwoEncodeStep (fun _ => [true]) () x

private lemma polyEncodePowTwo : IsPolyTime encodePowTwo :=
  polyScan powTwoEncodeStep (fun _ => [true]) ()

private lemma encodePowTwo_eq (x : List Bool) :
    encodePowTwo x = Computability.encodeNat (2 ^ x.length) := by
  have hrep : ∀ xs : List Bool, encodePowTwo xs = List.replicate xs.length false ++ [true] := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih => simpa [encodePowTwo, scan, powTwoEncodeStep, List.replicate_succ] using ih
  rw [hrep]
  have hnat : ∀ m : ℕ, List.replicate m false ++ [true] = Computability.encodeNat (2 ^ m) := by
    intro m
    have hdec : Computability.decodeNat (List.replicate m false ++ [true]) = 2 ^ m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have hl : (List.replicate (m + 1) false ++ [true]).getLast? ≠ some false := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)]
          intro h
          simp at h
        rw [List.replicate_succ, List.cons_append] at hl ⊢
        rw [decodeNat_cons_of_last_ne_false hl, ih, pow_succ]
        simp; ring
    have hlast : (List.replicate m false ++ [true]).getLast? = some true := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hnorm : normalizeNat (List.replicate m false ++ [true]) =
        List.replicate m false ++ [true] := by
      unfold normalizeNat; rw [hlast]; rfl
    rw [← hnorm, normalizeNat_eq_encode_decode, hdec]
  exact hnat x.length

private def satToUnsat (x : List Bool) : List Bool :=
  let init := pack3 (delimit (stripUnary x)) [] []
  let res := cnfToBitStep^[(bitEncode init).length + 1] init
  delimit (encodePowTwo x) ++ sndF (sndF res)

private lemma polySatToUnsat : IsPolyTime satToUnsat := by
  have hinit : IsPolyTime (fun x : List Bool => pack3 (delimit (stripUnary x)) [] []) := by
    unfold pack3
    exact polyAppend (polyAppend ((polyStripUnary.comp polyDelimit).comp polyDelimit)
      (polyConst (delimit []))) (polyConst [])
  have hiter : IsPolyTime (fun s : List Bool => cnfToBitStep^[(bitEncode s).length + 1] s) :=
    IsPolyTime.iterate polyCnfToBitStep 18 fun s => by
      rw [length_bitEncode_bits, length_bitEncode_bits]
      have h := cnfToBitStep_length_le s
      omega
  exact polyAppend (polyEncodePowTwo.comp polyDelimit)
    ((hinit.comp hiter).comp (polySndF.comp polySndF))

private lemma satToUnsat_encodeCNF (φ : CNF) :
    satToUnsat (encodeCNF φ) = bitEncode (2 ^ (encodeCNF φ).length, φ) := by
  unfold satToUnsat
  have hstrip : stripUnary (encodeCNF φ) = φ.flatMap encodeClause := by
    simpa [encodeCNF] using stripUnary_spec φ.length (φ.flatMap encodeClause)
  rw [hstrip]
  dsimp only
  set body := φ.flatMap encodeClause
  have hlen : body.length ≤ (bitEncode (pack3 (delimit body) [] [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [pack3, List.length_append, length_delimit_eq]
    omega
  rw [cnfToBitStep_cnf φ [] _ hlen]
  have hsnd : sndF (sndF (pack3 (delimit []) [] ([] ++ bitEncode φ))) = bitEncode φ := by
    unfold pack3; rw [List.append_assoc, sndF_delimit, sndF_delimit, List.nil_append]
  rw [hsnd, encodePowTwo_eq]
  rfl

private lemma var_lt_two_pow_encodeCNF (φ : CNF) {c : CNFClause} (hc : c ∈ φ)
    {l : ℕ × Bool} (hl : l ∈ c) :
    l.1 < 2 ^ (encodeCNF φ).length := by
  have h1 : l.1 < 2 ^ (Computability.encodeNat l.1).length := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    exact Nat.lt_size_self l.1
  have hlen1 : (Computability.encodeNat l.1).length ≤ (encodeLit l).length := by
    simp only [encodeLit, encodeNatPrefix, List.length_append, length_delimit_eq,
      List.length_singleton]
    omega
  have hlen2 : (encodeLit l).length ≤ (encodeClause c).length := by
    have hmem : ∀ (ls : CNFClause),
        l ∈ ls → (encodeLit l).length ≤ (ls.flatMap encodeLit).length := by
      intro ls hls
      induction ls with
      | nil => simp at hls
      | cons x xs ih =>
        rcases List.mem_cons.mp hls with rfl | hxs
        · simp
        · have := ih hxs; simp only [List.flatMap_cons, List.length_append]; omega
    have := hmem c hl
    simp only [encodeClause, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hlen3 : (encodeClause c).length ≤ (encodeCNF φ).length := by
    have hmem : ∀ (cs : CNF),
        c ∈ cs → (encodeClause c).length ≤ (cs.flatMap encodeClause).length := by
      intro cs hcs
      induction cs with
      | nil => simp at hcs
      | cons x xs ih =>
        rcases List.mem_cons.mp hcs with rfl | hxs
        · simp
        · have := ih hxs; simp only [List.flatMap_cons, List.length_append]; omega
    have := hmem φ hc
    simp only [encodeCNF, List.length_append, List.length_replicate, List.length_cons]
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

private lemma cnfSat_iff_bounded (n : ℕ) (φ : CNF)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    CNFSat φ ↔ ∃ assign : Fin n → Bool,
      CNF.Satisfies (fun v => if h : v < n then assign ⟨v, h⟩ else false) φ := by
  rw [cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i.val, ?_⟩
    rw [CNF.satisfies_def] at ha ⊢
    intro c hc
    have hca := ha c hc
    rw [CNFClause.satisfies_def] at hca ⊢
    obtain ⟨l, hl, hsat⟩ := hca
    refine ⟨l, hl, ?_⟩
    have hln : l.1 < n := hb c hc l hl
    simpa [CNFLiteral.Satisfies, hln] using hsat
  · rintro ⟨assign, ha⟩
    exact ⟨fun v => if h : v < n then assign ⟨v, h⟩ else false, ha⟩

open Classical in
private lemma unsatDec_satToUnsat_encodeCNF (φ : CNF) :
    unsatDec (satToUnsat (encodeCNF φ)) = !decide (CNFSat φ) := by
  rw [satToUnsat_encodeCNF, unsatDec, bitDecode_bitEncode]
  have hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 2 ^ (encodeCNF φ).length :=
    fun c hc l hl => var_lt_two_pow_encodeCNF φ hc hl
  have hiff : (∀ assign : Fin (2 ^ (encodeCNF φ).length) → Bool,
      ¬ CNF.Satisfies
        (fun v => if h : v < 2 ^ (encodeCNF φ).length then assign ⟨v, h⟩ else false) φ) ↔
      ¬ CNFSat φ := by
    rw [cnfSat_iff_bounded _ φ hb, not_exists]
  by_cases hsat : CNFSat φ
  · rw [decide_eq_true hsat, Bool.not_true, decide_eq_false_iff_not]
    intro h
    exact hiff.mp h.2 hsat
  · rw [decide_eq_false hsat, Bool.not_false, decide_eq_true_iff]
    exact ⟨hb, hiff.mpr hsat⟩

/-- Hardness half: every `L ∈ coNP` polynomial-time many-one reduces to `unsatDec`. -/
private lemma unsatDec_coNP_hard (L : DecisionProblem) (hL : L ∈ coNP) :
    Cslib.CookLevin.PolyManyOneRed L unsatDec := by
  have hLc : Lᶜ ∈ NP := hL
  obtain ⟨p, R, ⟨V₀⟩, hLR⟩ := hLc
  let V : Turing.TM2ComputableInPolyTime Cslib.Complexity.DenseSAT.Verifier.pairEncode
      (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable Cslib.Complexity.DenseSAT.ToCanonical.computable V₀
  refine ⟨satToUnsat ∘ Cslib.Complexity.DenseSAT.ToBinary.binConv ∘
      Cslib.Complexity.CookLevin.Hardness.red V p,
    ((Cslib.Complexity.CookLevin.Hardness.isPolyTime_red V p).comp
      Cslib.Complexity.CookLevin.Hardness.isPolyTime_binConv).comp polySatToUnsat,
    fun x => ?_⟩
  have h := Cslib.Complexity.CookLevin.Hardness.v_correct V
    (R := fun a y => R (a, y) = true) (L' := fun a => (Lᶜ) a = true)
    (fun _ => Iff.rfl) hLR x
  have hnot : (L x = true) ↔ ¬ (Lᶜ x = true) := by
    change L x = true ↔ ¬ ((!L x) = true)
    cases L x <;> simp
  rw [Bool.eq_iff_iff, hnot, h]
  change (¬ Cslib.Complexity.DenseSAT.SAT
    (Cslib.Complexity.CookLevin.Hardness.red V p x)) ↔
    unsatDec (satToUnsat (Cslib.Complexity.DenseSAT.ToBinary.binConv
      (Cslib.Complexity.CookLevin.Hardness.red V p x))) = true
  unfold Cslib.Complexity.CookLevin.Hardness.red Cslib.Complexity.CookLevin.Package.fR
    Cslib.Complexity.CookLevin.Package.phiOf Cslib.Complexity.DenseSAT.ToBinary.binConv
  dsimp only
  rw [Cslib.Complexity.DenseSAT.ToBinary.conv_encodeCNF, unsatDec_satToUnsat_encodeCNF,
    Cslib.Complexity.DenseSAT.SAT, Cslib.Complexity.DenseSAT.decodeCNF_encodeCNF,
    Bool.not_eq_true', decide_eq_false_iff_not,
    Cslib.Complexity.DenseSAT.ToBinary.cnfSat_binCNF_iff
      (Cslib.Complexity.CookLevin.Hardness.Phi_length _ _ _ _ _ _)]

/-! ### Section 4: `unsatToSat` (polynomial-time reduction from `unsatDecᶜ` to `satDec`) -/

private def pack8 (a1 a2 a3 a4 a5 a6 a7 a8 : List Bool) : List Bool :=
  delimit a1 ++ delimit a2 ++ delimit a3 ++ delimit a4 ++
    delimit a5 ++ delimit a6 ++ delimit a7 ++ a8

private def f1 (s : List Bool) : List Bool := fstF s
private def f2 (s : List Bool) : List Bool := fstF (sndF s)
private def f3 (s : List Bool) : List Bool := fstF (sndF (sndF s))
private def f4 (s : List Bool) : List Bool := fstF (sndF (sndF (sndF s)))
private def f5 (s : List Bool) : List Bool := fstF (sndF (sndF (sndF (sndF s))))
private def f6 (s : List Bool) : List Bool := fstF (sndF (sndF (sndF (sndF (sndF s)))))
private def f7 (s : List Bool) : List Bool := fstF (sndF (sndF (sndF (sndF (sndF (sndF s))))))
private def f8 (s : List Bool) : List Bool := sndF (sndF (sndF (sndF (sndF (sndF (sndF s))))))

private lemma polyF1 : IsPolyTime f1 := polyFstF
private lemma polyF2 : IsPolyTime f2 := polySndF.comp polyFstF
private lemma polyF3 : IsPolyTime f3 := (polySndF.comp polySndF).comp polyFstF
private lemma polyF4 : IsPolyTime f4 := ((polySndF.comp polySndF).comp polySndF).comp polyFstF
private lemma polyF5 : IsPolyTime f5 :=
  (((polySndF.comp polySndF).comp polySndF).comp polySndF).comp polyFstF
private lemma polyF6 : IsPolyTime f6 :=
  ((((polySndF.comp polySndF).comp polySndF).comp polySndF).comp polySndF).comp polyFstF
private lemma polyF7 : IsPolyTime f7 :=
  (((((polySndF.comp polySndF).comp polySndF).comp polySndF).comp polySndF).comp polySndF).comp
    polyFstF
private lemma polyF8 : IsPolyTime f8 :=
  (((((polySndF.comp polySndF).comp polySndF).comp polySndF).comp polySndF).comp polySndF).comp
    polySndF

private lemma pack8_fields (a1 a2 a3 a4 a5 a6 a7 a8 : List Bool) :
    f1 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a1 ∧
    f2 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a2 ∧
    f3 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a3 ∧
    f4 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a4 ∧
    f5 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a5 ∧
    f6 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a6 ∧
    f7 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a7 ∧
    f8 (pack8 a1 a2 a3 a4 a5 a6 a7 a8) = a8 := by
  simp [pack8, f1, f2, f3, f4, f5, f6, f7, f8, List.append_assoc]

private lemma pack8_weight_le (s : List Bool) :
    2 * (f1 s).length + 2 * (f2 s).length + 2 * (f3 s).length + 2 * (f4 s).length +
      2 * (f5 s).length + 2 * (f6 s).length + 2 * (f7 s).length + (f8 s).length ≤ s.length := by
  have h1 := field_weight_le s
  have h2 := field_weight_le (sndF s)
  have h3 := field_weight_le (sndF (sndF s))
  have h4 := field_weight_le (sndF (sndF (sndF s)))
  have h5 := field_weight_le (sndF (sndF (sndF (sndF s))))
  have h6 := field_weight_le (sndF (sndF (sndF (sndF (sndF s)))))
  have h7 := field_weight_le (sndF (sndF (sndF (sndF (sndF (sndF s))))))
  simp only [f1, f2, f3, f4, f5, f6, f7, f8]
  omega

/-- One step of validating and converting `bitEncode (n, φ)` to `encodeCNF φ`.
Fields:
- `f1`: mode (`[]` = error, `[false]` = between clauses, `[true]` = inside a clause)
- `f2`: `n_norm` (`encodeNat n`)
- `f3`: `delimit remClauses`
- `f4`: `delimit curClause`
- `f5`: `clauseUnary`
- `f6`: `clauseLits`
- `f7`: `cnfUnary`
- `f8`: `cnfBody` -/
private def bitToCnfErr : List Bool :=
  pack8 [] [] (delimit []) (delimit []) [] [] [] []

private def bitToCnfFlush (s : List Bool) : List Bool :=
  pack8 [false] (f2 s) (delimit (fstF (f3 s))) (delimit []) [] []
    (true :: f7 s) (f8 s ++ f5 s ++ false :: f6 s)

private def bitToCnfPopLit (s : List Bool) : List Bool :=
  pack8 [true] (f2 s) (delimit (fstF (f3 s))) (delimit (sndF (fstF (f4 s))))
    (true :: f5 s)
    (f6 s ++ delimit (normalizeNat (fstF (fstF (fstF (f4 s))))) ++ sndF (fstF (fstF (f4 s))))
    (f7 s) (f8 s)

private def bitToCnfPopCl (s : List Bool) : List Bool :=
  pack8 [true] (f2 s) (delimit (sndF (fstF (f3 s)))) (delimit (fstF (fstF (f3 s))))
    [] [] (f7 s) (f8 s)

private def bitToCnfOkLit (s : List Bool) : Bool :=
  let cur := fstF (f4 s)
  let lit := fstF cur
  (undelimit cur).isSome && (undelimit lit).isSome &&
    lenEqOneFn (sndF lit) && ltNatBits (delimit (normalizeNat (fstF lit)) ++ f2 s)

private def bitToCnfOkCl (s : List Bool) : Bool :=
  let rem := fstF (f3 s)
  (undelimit rem).isSome && (undelimitBlocks (fstF rem)).isSome

private def bitToCnfStep (s : List Bool) : List Bool :=
  if isEmptyFn (f1 s) then s
  else if headBoolFn (f1 s) then
    if isEmptyFn (fstF (f4 s)) then bitToCnfFlush s
    else if bitToCnfOkLit s then bitToCnfPopLit s
    else bitToCnfErr
  else
    if isEmptyFn (fstF (f3 s)) then s
    else if bitToCnfOkCl s then bitToCnfPopCl s
    else bitToCnfErr

private lemma polyPack8 {g1 g2 g3 g4 g5 g6 g7 g8 : List Bool → List Bool}
    (h1 : IsPolyTime g1) (h2 : IsPolyTime g2) (h3 : IsPolyTime g3) (h4 : IsPolyTime g4)
    (h5 : IsPolyTime g5) (h6 : IsPolyTime g6) (h7 : IsPolyTime g7) (h8 : IsPolyTime g8) :
    IsPolyTime (fun s => pack8 (g1 s) (g2 s) (g3 s) (g4 s) (g5 s) (g6 s) (g7 s) (g8 s)) := by
  unfold pack8
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (polyAppend (h1.comp polyDelimit) (h2.comp polyDelimit))
    (h3.comp polyDelimit)) (h4.comp polyDelimit)) (h5.comp polyDelimit))
    (h6.comp polyDelimit)) (h7.comp polyDelimit)) h8

private lemma polyBitToCnfFlush : IsPolyTime bitToCnfFlush := by
  unfold bitToCnfFlush
  exact polyPack8 (polyConst [false]) polyF2 ((polyF3.comp polyFstF).comp polyDelimit)
    (polyConst (delimit [])) (polyConst []) (polyConst [])
    (polyAppend (polyConst [true]) polyF7)
    (polyAppend (polyAppend polyF8 polyF5) (polyAppend (polyConst [false]) polyF6))

private lemma polyBitToCnfPopLit : IsPolyTime bitToCnfPopLit := by
  unfold bitToCnfPopLit
  have hcur : IsPolyTime (fun s => fstF (f4 s)) := polyF4.comp polyFstF
  have hlit : IsPolyTime (fun s => fstF (fstF (f4 s))) := hcur.comp polyFstF
  have hvNorm : IsPolyTime (fun s => normalizeNat (fstF (fstF (fstF (f4 s))))) :=
    (hlit.comp polyFstF).comp NormalizeMachine.isPolyTime_normalizeNat
  exact polyPack8 (polyConst [true]) polyF2 ((polyF3.comp polyFstF).comp polyDelimit)
    ((hcur.comp polySndF).comp polyDelimit) (polyAppend (polyConst [true]) polyF5)
    (polyAppend (polyAppend polyF6 (hvNorm.comp polyDelimit)) (hlit.comp polySndF)) polyF7 polyF8

private lemma polyBitToCnfPopCl : IsPolyTime bitToCnfPopCl := by
  unfold bitToCnfPopCl
  have hrem : IsPolyTime (fun s => fstF (f3 s)) := polyF3.comp polyFstF
  exact polyPack8 (polyConst [true]) polyF2 ((hrem.comp polySndF).comp polyDelimit)
    ((hrem.comp polyFstF).comp polyDelimit) (polyConst []) (polyConst []) polyF7 polyF8

private lemma polyBitToCnfOkLit : IsPolyTime bitToCnfOkLit := by
  unfold bitToCnfOkLit
  have hcur : IsPolyTime (fun s => fstF (f4 s)) := polyComp polyF4 polyFstF
  have hlit : IsPolyTime (fun s => fstF (fstF (f4 s))) := polyComp hcur polyFstF
  have hvNorm : IsPolyTime (fun s => normalizeNat (fstF (fstF (fstF (f4 s))))) :=
    polyComp (polyComp hlit polyFstF) NormalizeMachine.isPolyTime_normalizeNat
  exact polyAnd (polyAnd (polyAnd (hcur.comp polyUndelimitIsSome)
      (hlit.comp polyUndelimitIsSome))
      ((hlit.comp polySndF).comp polyLenEqOne))
    (polyComp (polyAppend (hvNorm.comp polyDelimit) polyF2) polyLtNatBits)

private lemma polyBitToCnfOkCl : IsPolyTime bitToCnfOkCl := by
  unfold bitToCnfOkCl
  have hrem : IsPolyTime (fun s => fstF (f3 s)) := polyF3.comp polyFstF
  exact polyAnd (hrem.comp polyUndelimitIsSome)
    ((hrem.comp polyFstF).comp polyUndelimitBlocksIsSome)

private lemma polyBitToCnfStep : IsPolyTime bitToCnfStep := by
  unfold bitToCnfStep
  exact polyIf (polyF1.comp polyIsEmpty) polyId
    (polyIf (polyF1.comp polyHeadBool)
      (polyIf ((polyF4.comp polyFstF).comp polyIsEmpty) polyBitToCnfFlush
        (polyIf polyBitToCnfOkLit polyBitToCnfPopLit (polyConst bitToCnfErr)))
      (polyIf ((polyF3.comp polyFstF).comp polyIsEmpty) polyId
        (polyIf polyBitToCnfOkCl polyBitToCnfPopCl (polyConst bitToCnfErr))))

private lemma bitToCnfStep_length_le (s : List Bool) :
    (bitToCnfStep s).length ≤ s.length + 22 := by
  unfold bitToCnfStep
  have hw := pack8_weight_le s
  have hrem_w : 2 * (fstF (f3 s)).length ≤ (f3 s).length := by
    have := field_weight_le (f3 s); omega
  have hcur_w : 2 * (fstF (f4 s)).length ≤ (f4 s).length := by
    have := field_weight_le (f4 s); omega
  split_ifs
  · omega
  · unfold bitToCnfFlush pack8
    simp only [List.length_append, length_delimit_eq, List.length_cons, List.length_nil]
    omega
  · unfold bitToCnfPopLit pack8
    simp only [List.length_append, length_delimit_eq, List.length_cons, List.length_nil]
    have hc1 := field_weight_le (fstF (f4 s))
    have hl1 := field_weight_le (fstF (fstF (f4 s)))
    have hvn := length_normalizeNat_le (fstF (fstF (fstF (f4 s))))
    omega
  · unfold bitToCnfErr pack8
    simp only [List.length_append, length_delimit_eq, List.length_nil]
    omega
  · omega
  · unfold bitToCnfPopCl pack8
    simp only [List.length_append, length_delimit_eq, List.length_cons, List.length_nil]
    have hr1 := field_weight_le (fstF (f3 s))
    omega
  · unfold bitToCnfErr pack8
    simp only [List.length_append, length_delimit_eq, List.length_nil]
    omega

private lemma bitToCnfStep_err_idle (k : ℕ) :
    bitToCnfStep^[k] (pack8 [] [] (delimit []) (delimit []) [] [] [] []) =
      pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hf := pack8_fields [] [] (delimit []) (delimit []) [] [] [] []
    simp [bitToCnfStep, hf.1, isEmptyFn]

private lemma bitToCnfStep_mode_true {s : List Bool} (hf1 : f1 s = [true])
    (hne : isEmptyFn (fstF (f4 s)) = false) :
    bitToCnfStep s = if bitToCnfOkLit s then bitToCnfPopLit s else bitToCnfErr := by
  unfold bitToCnfStep
  rw [hf1, hne]
  rfl

private lemma bitToCnfStep_mode_false {s : List Bool} (hf1 : f1 s = [false])
    (hne : isEmptyFn (fstF (f3 s)) = false) :
    bitToCnfStep s = if bitToCnfOkCl s then bitToCnfPopCl s else bitToCnfErr := by
  unfold bitToCnfStep
  rw [hf1, hne]
  rfl

private lemma bitDecode_prod_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
        match bitDecode (α := α) block, bitDecode (α := β) rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

private lemma bitDecode_list_eq {α : Type} [BitstringEncoding α] (x : List Bool) :
    bitDecode (α := List α) x = (undelimitBlocks x).bind (·.mapM bitDecode) := rfl

private lemma bitDecode_lit_iff (lit : List Bool) (l : ℕ × Bool) :
    bitDecode (α := ℕ × Bool) lit = some l ↔
      ∃ vBits : List Bool, lit = delimit vBits ++ [l.2] ∧ Computability.decodeNat vBits = l.1 := by
  rw [bitDecode_prod_eq]
  constructor
  · intro h
    cases hu : undelimit lit with
    | none => rw [hu] at h; simp at h
    | some pr =>
      rw [hu] at h
      rcases pr with ⟨vBits, bBits⟩
      have hlit : lit = delimit vBits ++ bBits := (undelimit_eq_some_iff lit vBits bBits).mp hu
      have hnat : bitDecode (α := ℕ) vBits = some (Computability.decodeNat vBits) := rfl
      dsimp only at h
      rw [hnat] at h
      cases hb : bBits with
      | nil =>
        rw [hb] at h
        have hnone : bitDecode (α := Bool) [] = none := rfl
        rw [hnone] at h; simp at h
      | cons b rest =>
        cases rest with
        | nil =>
          rw [hb] at h
          have hsome : bitDecode (α := Bool) [b] = some b := rfl
          rw [hsome] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨vBits, hlit.trans (by rw [hb]), rfl⟩
        | cons b2 rest2 =>
          rw [hb] at h
          have hnone : bitDecode (α := Bool) (b :: b2 :: rest2) = none := rfl
          rw [hnone] at h; simp at h
  · rintro ⟨vBits, rfl, hv⟩
    rw [undelimit_delimit]
    have hnat : bitDecode (α := ℕ) vBits = some (Computability.decodeNat vBits) := rfl
    have hbool : bitDecode (α := Bool) [l.2] = some l.2 := rfl
    dsimp only
    rw [hnat, hbool, hv]

private lemma undelimitBlocksAux_eq_of_le (x : List Bool) :
    ∀ f1 f2, x.length ≤ f1 → x.length ≤ f2 →
      undelimitBlocksAux f1 x = undelimitBlocksAux f2 x := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    intro f1 f2 hf1 hf2
    cases x with
    | nil =>
      cases f1 <;> cases f2 <;> rfl
    | cons b xs =>
      cases f1 with
      | zero => simp [← hn] at hf1
      | succ f1 =>
        cases f2 with
        | zero => simp [← hn] at hf2
        | succ f2 =>
          simp only [undelimitBlocksAux]
          cases hu : undelimit (b :: xs) with
          | none => rfl
          | some pr =>
            rcases pr with ⟨p, r⟩
            have hdecomp := (undelimit_eq_some_iff (b :: xs) p r).mp hu
            have hr_lt : r.length < m := by
              have hlen : (b :: xs).length = (delimit p).length + r.length := by
                rw [hdecomp, List.length_append]
              rw [length_delimit_eq] at hlen
              omega
            simp only [Option.bind_some]
            congr 1
            exact ih r.length hr_lt r rfl f1 f2 (by omega) (by omega)

private lemma undelimitBlocks_delimit (p r : List Bool) :
    undelimitBlocks (delimit p ++ r) = (undelimitBlocks r).map (p :: ·) := by
  unfold undelimitBlocks
  cases hdp : delimit p with
  | nil => cases p <;> simp [delimit] at hdp
  | cons b bs =>
    simp only [List.cons_append, List.length_cons, undelimitBlocksAux]
    rw [← List.cons_append, ← hdp, undelimit_delimit]
    simp only [Option.bind_some]
    congr 1
    have hr_le : r.length ≤ (bs ++ r).length := by simp
    exact undelimitBlocksAux_eq_of_le r (bs ++ r).length r.length hr_le le_rfl

private lemma bitDecode_list_delimit {α : Type} [BitstringEncoding α] (p r : List Bool) :
    bitDecode (α := List α) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a =>
        (bitDecode (α := List α) r).map (a :: ·) := by
  rw [bitDecode_list_eq, bitDecode_list_eq, undelimitBlocks_delimit]
  cases hb : undelimitBlocks r with
  | none =>
    cases hpa : bitDecode (α := α) p <;> rfl
  | some bs =>
    simp only [Option.map_some, Option.bind_some, List.mapM_cons]
    cases hpa : bitDecode (α := α) p with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases bs.mapM (bitDecode (α := α)) <;> rfl

private lemma bitDecode_list_of_undelimit_none {α : Type} [BitstringEncoding α]
    {x : List Bool} (hne : x ≠ []) (hu : undelimit x = none) :
    bitDecode (α := List α) x = none := by
  cases x with
  | nil => exact absurd rfl hne
  | cons b xs =>
    rw [bitDecode_list_eq]
    have h1 : undelimitBlocks (b :: xs) = none := by
      unfold undelimitBlocks
      simp only [List.length_cons, undelimitBlocksAux, hu]
      rfl
    rw [h1]; rfl

private lemma bitToCnfStep_clause_spec (n : ℕ) (cur : List Bool) :
    ∀ (rem : List Bool) (rU : ℕ) (cL : List Bool) (u body : List Bool) (k : ℕ),
      cur.length + 1 ≤ k →
      (match bitDecode (α := CNFClause) cur with
      | some c =>
        if ∀ l ∈ c, l.1 < n then
          bitToCnfStep^[k] (pack8 [true] (Computability.encodeNat n) (delimit rem)
              (delimit cur) (List.replicate rU true) cL u body) =
            bitToCnfStep^[k - (c.length + 1)]
              (pack8 [false] (Computability.encodeNat n) (delimit rem) (delimit []) [] []
                (true :: u) (body ++ List.replicate (rU + c.length) true ++
                  false :: (cL ++ c.flatMap encodeLit)))
        else
          bitToCnfStep^[k] (pack8 [true] (Computability.encodeNat n) (delimit rem)
              (delimit cur) (List.replicate rU true) cL u body) =
            pack8 [] [] (delimit []) (delimit []) [] [] [] []
      | none =>
        bitToCnfStep^[k] (pack8 [true] (Computability.encodeNat n) (delimit rem)
            (delimit cur) (List.replicate rU true) cL u body) =
          pack8 [] [] (delimit []) (delimit []) [] [] [] []) := by
  induction hn : cur.length using Nat.strong_induction_on generalizing cur with
  | ind m ih =>
    intro rem rU cL u body k hk
    have hf := pack8_fields [true] (Computability.encodeNat n) (delimit rem)
      (delimit cur) (List.replicate rU true) cL u body
    have hrem_f : fstF (delimit rem) = rem := by simpa using fstF_delimit rem []
    have hcur_f : fstF (delimit cur) = cur := by simpa using fstF_delimit cur []
    cases cur with
    | nil =>
      have hdec : bitDecode (α := CNFClause) [] = some [] := rfl
      rw [hdec]
      simp only [List.not_mem_nil, false_implies, implies_true, ↓reduceIte, List.length_nil,
        Nat.zero_add, Nat.add_zero, List.flatMap_nil, List.append_nil]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [show k' + 1 - 1 = k' by omega, Function.iterate_succ_apply]
      have hstep : bitToCnfStep (pack8 [true] (Computability.encodeNat n) (delimit rem)
          (delimit []) (List.replicate rU true) cL u body) =
          pack8 [false] (Computability.encodeNat n) (delimit rem) (delimit []) [] []
            (true :: u) (body ++ List.replicate rU true ++ false :: cL) := by
        simp [bitToCnfStep, bitToCnfFlush, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
          hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, hrem_f, hcur_f, isEmptyFn,
          headBoolFn]
      rw [hstep]
    | cons b bs =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases hu : undelimit (b :: bs) with
      | none =>
        have hdec : bitDecode (α := CNFClause) (b :: bs) = none :=
          bitDecode_list_of_undelimit_none (by simp) hu
        rw [hdec]
        rw [Function.iterate_succ_apply]
        have hstep : bitToCnfStep (pack8 [true] (Computability.encodeNat n) (delimit rem)
            (delimit (b :: bs)) (List.replicate rU true) cL u body) =
            pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
          simp [bitToCnfStep, bitToCnfOkLit, bitToCnfErr, hf.1, hf.2.2.2.1, hcur_f, isEmptyFn,
            headBoolFn, hu]
        rw [hstep, bitToCnfStep_err_idle]
      | some pr =>
        rcases pr with ⟨lit, cur'⟩
        have hdecomp : b :: bs = delimit lit ++ cur' := (undelimit_eq_some_iff _ lit cur').mp hu
        have hcur'_lt : cur'.length < m := by
          have hlen : (b :: bs).length = (delimit lit).length + cur'.length := by
            rw [hdecomp, List.length_append]
          rw [length_delimit_eq] at hlen
          omega
        rw [hdecomp] at hf hcur_f ⊢
        rw [bitDecode_list_delimit]
        cases hlit_dec : bitDecode (α := ℕ × Bool) lit with
        | none =>
          simp only [Option.bind_none]
          rw [Function.iterate_succ_apply]
          have hok_false : ((undelimit (delimit lit ++ cur')).isSome && (undelimit lit).isSome &&
              lenEqOneFn (sndF lit) &&
              ltNatBits (delimit (normalizeNat (fstF lit)) ++ Computability.encodeNat n)) =
              false := by
            cases hul : undelimit lit with
            | none => simp
            | some lpr =>
              rcases lpr with ⟨vBits, bBits⟩
              have hlit_eq := (undelimit_eq_some_iff lit vBits bBits).mp hul
              have hlen_ne : lenEqOneFn bBits = false := by
                cases hb : bBits with
                | nil => rfl
                | cons pol rest =>
                  cases rest with
                  | nil =>
                    exfalso
                    have hsome := (bitDecode_lit_iff lit (Computability.decodeNat vBits, pol)).mpr
                      ⟨vBits, hlit_eq.trans (by rw [hb]), rfl⟩
                    rw [hsome] at hlit_dec
                    simp at hlit_dec
                  | cons _ _ => rfl
              rw [hlit_eq, sndF_delimit, hlen_ne]
              simp
          have hstep : bitToCnfStep (pack8 [true] (Computability.encodeNat n) (delimit rem)
              (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) =
              pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
            have hne : isEmptyFn (delimit lit ++ cur') = false := by
              rw [← hdecomp]; rfl
            rw [bitToCnfStep_mode_true hf.1 (by rw [hf.2.2.2.1, hcur_f, hne])]
            have hok : bitToCnfOkLit (pack8 [true] (Computability.encodeNat n) (delimit rem)
                (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) = false := by
              unfold bitToCnfOkLit
              dsimp only
              rw [hf.2.1, hf.2.2.2.1, hcur_f, fstF_delimit]
              exact hok_false
            rw [hok]; rfl
          rw [hstep, bitToCnfStep_err_idle]
        | some l =>
          obtain ⟨vBits, hlit_eq, hv_dec⟩ := (bitDecode_lit_iff lit l).mp hlit_dec
          have hv_norm : normalizeNat vBits = Computability.encodeNat l.1 := by
            rw [normalizeNat_eq_encode_decode, hv_dec]
          have hlt_eq : ltNatBits (delimit (normalizeNat vBits) ++ Computability.encodeNat n) =
              decide (l.1 < n) := by
            rw [hv_norm, ltNatBits_encodeNat]
          have hne : isEmptyFn (delimit lit ++ cur') = false := by
            rw [← hdecomp]; rfl
          by_cases hln : l.1 < n
          · have hstep : bitToCnfStep (pack8 [true] (Computability.encodeNat n) (delimit rem)
                (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) =
                pack8 [true] (Computability.encodeNat n) (delimit rem) (delimit cur')
                  (List.replicate (rU + 1) true) (cL ++ encodeLit l) u body := by
              have hu1 : (undelimit (delimit lit ++ cur')).isSome = true := by
                rw [undelimit_delimit]; rfl
              have hu2 : (undelimit lit).isSome = true := by
                rw [hlit_eq, undelimit_delimit]; rfl
              rw [bitToCnfStep_mode_true hf.1 (by rw [hf.2.2.2.1, hcur_f, hne])]
              have hok : bitToCnfOkLit (pack8 [true] (Computability.encodeNat n) (delimit rem)
                  (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) = true := by
                unfold bitToCnfOkLit
                dsimp only
                rw [hf.2.1, hf.2.2.2.1, hcur_f, fstF_delimit, hu1, hu2, hlit_eq, fstF_delimit,
                  sndF_delimit, hlt_eq, decide_eq_true hln]
                rfl
              rw [hok]
              simp only [↓reduceIte]
              unfold bitToCnfPopLit
              rw [hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2, hrem_f, hcur_f, fstF_delimit, sndF_delimit, hlit_eq,
                fstF_delimit, sndF_delimit, hv_norm]
              simp [encodeLit, encodeNatPrefix, List.replicate_succ, List.append_assoc]
            have hrec := ih cur'.length hcur'_lt cur' rfl rem (rU + 1) (cL ++ encodeLit l)
              u body k' (by omega)
            cases hcur'_dec : bitDecode (α := CNFClause) cur' with
            | none =>
              simp only [Option.bind_some, Option.map_none]
              rw [Function.iterate_succ_apply, hstep]
              simpa [hcur'_dec] using hrec
            | some ls =>
              simp only [Option.bind_some, Option.map_some]
              rw [Function.iterate_succ_apply, hstep]
              rw [hcur'_dec] at hrec
              dsimp only at hrec
              by_cases hls : ∀ x ∈ ls, x.1 < n
              · have hall : ∀ x ∈ l :: ls, x.1 < n := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hxs
                  · exact hln
                  · exact hls x hxs
                split_ifs at hrec
                split_ifs with h1
                · rw [hrec]
                  have hsub : k' + 1 - ((l :: ls).length + 1) = k' - (ls.length + 1) := by simp
                  have hadd : rU + 1 + ls.length = rU + (l :: ls).length := by simp; omega
                  rw [hsub, hadd]
                  simp [List.flatMap_cons, List.append_assoc]
                · exact absurd hall h1
              · have hnotall : ¬ ∀ x ∈ l :: ls, x.1 < n := fun h =>
                  hls fun x hx => h x (List.mem_cons_of_mem l hx)
                split_ifs at hrec
                split_ifs with h1
                · exact absurd h1 hnotall
                · exact hrec
          · have hstep : bitToCnfStep (pack8 [true] (Computability.encodeNat n) (delimit rem)
                (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) =
                pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
              rw [bitToCnfStep_mode_true hf.1 (by rw [hf.2.2.2.1, hcur_f, hne])]
              have hok : bitToCnfOkLit (pack8 [true] (Computability.encodeNat n) (delimit rem)
                  (delimit (delimit lit ++ cur')) (List.replicate rU true) cL u body) = false := by
                unfold bitToCnfOkLit
                dsimp only
                rw [hf.2.1, hf.2.2.2.1, hcur_f, fstF_delimit, hlit_eq, fstF_delimit, sndF_delimit,
                  hlt_eq, decide_eq_false hln]
                simp
              rw [hok]; rfl
            cases hcur'_dec : bitDecode (α := CNFClause) cur' with
            | none =>
              simp only [Option.bind_some, Option.map_none]
              rw [Function.iterate_succ_apply, hstep, bitToCnfStep_err_idle]
            | some ls =>
              simp only [Option.bind_some, Option.map_some]
              have hnotall : ¬ ∀ x ∈ l :: ls, x.1 < n := fun h => hln (h l (List.mem_cons_self ..))
              simp only [hnotall, ↓reduceIte]
              rw [Function.iterate_succ_apply, hstep, bitToCnfStep_err_idle]

private lemma bitToCnfStep_cnf_spec (n : ℕ) (rem : List Bool) :
    ∀ (rM : ℕ) (body : List Bool) (k : ℕ),
      2 * rem.length ≤ k →
      (match bitDecode (α := CNF) rem with
      | some φ =>
        if ∀ c ∈ φ, ∀ l ∈ c, l.1 < n then
          bitToCnfStep^[k] (pack8 [false] (Computability.encodeNat n) (delimit rem)
              (delimit []) [] [] (List.replicate rM true) body) =
            pack8 [false] (Computability.encodeNat n) (delimit []) (delimit []) [] []
              (List.replicate (rM + φ.length) true) (body ++ φ.flatMap encodeClause)
        else
          bitToCnfStep^[k] (pack8 [false] (Computability.encodeNat n) (delimit rem)
              (delimit []) [] [] (List.replicate rM true) body) =
            pack8 [] [] (delimit []) (delimit []) [] [] [] []
      | none =>
        bitToCnfStep^[k] (pack8 [false] (Computability.encodeNat n) (delimit rem)
            (delimit []) [] [] (List.replicate rM true) body) =
          pack8 [] [] (delimit []) (delimit []) [] [] [] []) := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind m ih =>
    intro rM body k hk
    have hf := pack8_fields [false] (Computability.encodeNat n) (delimit rem)
      (delimit []) [] [] (List.replicate rM true) body
    have hrem_f : fstF (delimit rem) = rem := by simpa using fstF_delimit rem []
    cases rem with
    | nil =>
      have hdec : bitDecode (α := CNF) [] = some [] := rfl
      rw [hdec]
      simp only [List.not_mem_nil, false_implies, implies_true, ↓reduceIte, List.length_nil,
        Nat.add_zero, List.flatMap_nil, List.append_nil]
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', ihk (by simp [← hn])]
        simp [bitToCnfStep, hf.1, hf.2.2.1, hrem_f, isEmptyFn, headBoolFn]
    | cons b bs =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hn; omega⟩
      cases hu : undelimit (b :: bs) with
      | none =>
        have hdec : bitDecode (α := CNF) (b :: bs) = none :=
          bitDecode_list_of_undelimit_none (by simp) hu
        rw [hdec, Function.iterate_succ_apply]
        have hstep : bitToCnfStep (pack8 [false] (Computability.encodeNat n) (delimit (b :: bs))
            (delimit []) [] [] (List.replicate rM true) body) =
            pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
          simp [bitToCnfStep, bitToCnfOkCl, bitToCnfErr, hf.1, hf.2.2.1, hrem_f, isEmptyFn,
            headBoolFn, hu]
        rw [hstep, bitToCnfStep_err_idle]
      | some pr =>
        rcases pr with ⟨cl, rem'⟩
        have hdecomp : b :: bs = delimit cl ++ rem' := (undelimit_eq_some_iff _ cl rem').mp hu
        have hlen_sum : m = 2 * cl.length + 1 + rem'.length := by
          have h1 : (b :: bs).length = (delimit cl).length + rem'.length := by
            rw [hdecomp, List.length_append]
          rw [length_delimit_eq] at h1
          omega
        have hrem'_lt : rem'.length < m := by omega
        rw [hdecomp] at hf hrem_f ⊢
        rw [bitDecode_list_delimit]
        have hne : isEmptyFn (delimit cl ++ rem') = false := by rw [← hdecomp]; rfl
        cases hbl : undelimitBlocks cl with
        | none =>
          have hcl_none : bitDecode (α := CNFClause) cl = none := by
            rw [bitDecode_list_eq, hbl]; rfl
          rw [hcl_none]
          simp only [Option.bind_none]
          rw [Function.iterate_succ_apply]
          have hstep : bitToCnfStep (pack8 [false] (Computability.encodeNat n)
              (delimit (delimit cl ++ rem')) (delimit []) [] [] (List.replicate rM true) body) =
              pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
            rw [bitToCnfStep_mode_false hf.1 (by rw [hf.2.2.1, hrem_f, hne])]
            have hok : bitToCnfOkCl (pack8 [false] (Computability.encodeNat n)
                (delimit (delimit cl ++ rem')) (delimit []) [] [] (List.replicate rM true) body) =
                false := by
              unfold bitToCnfOkCl
              dsimp only
              rw [hf.2.2.1, hrem_f, fstF_delimit, hbl]
              simp
            rw [hok]; rfl
          rw [hstep, bitToCnfStep_err_idle]
        | some bls =>
          have hstep : bitToCnfStep (pack8 [false] (Computability.encodeNat n)
              (delimit (delimit cl ++ rem')) (delimit []) [] [] (List.replicate rM true) body) =
              pack8 [true] (Computability.encodeNat n) (delimit rem') (delimit cl)
                [] [] (List.replicate rM true) body := by
            have hu1 : (undelimit (delimit cl ++ rem')).isSome = true := by
              rw [undelimit_delimit]; rfl
            rw [bitToCnfStep_mode_false hf.1 (by rw [hf.2.2.1, hrem_f, hne])]
            have hok : bitToCnfOkCl (pack8 [false] (Computability.encodeNat n)
                (delimit (delimit cl ++ rem')) (delimit []) [] [] (List.replicate rM true) body) =
                true := by
              unfold bitToCnfOkCl
              dsimp only
              rw [hf.2.2.1, hrem_f, fstF_delimit, hu1, hbl]
              rfl
            rw [hok]
            simp only [↓reduceIte]
            unfold bitToCnfPopCl
            rw [hf.2.1, hf.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, hrem_f, fstF_delimit,
              sndF_delimit]
          have hcl_spec := bitToCnfStep_clause_spec n cl rem' 0 [] (List.replicate rM true)
            body k' (by omega)
          cases hcl_dec : bitDecode (α := CNFClause) cl with
          | none =>
            simp only [Option.bind_none]
            rw [Function.iterate_succ_apply, hstep]
            simpa [hcl_dec] using hcl_spec
          | some c =>
            rw [hcl_dec] at hcl_spec
            dsimp only at hcl_spec
            have hc_len : c.length ≤ cl.length := by
              have hlen_bl : ∀ (x : List Bool) (xs : CNFClause),
                  bitDecode (α := CNFClause) x = some xs → xs.length ≤ x.length := by
                intro x
                induction hn' : x.length using Nat.strong_induction_on generalizing x with
                | ind p ihp =>
                  intro xs hxs
                  cases x with
                  | nil =>
                    have : xs = [] := Option.some.inj hxs.symm
                    simp [this]
                  | cons y ys =>
                    cases huy : undelimit (y :: ys) with
                    | none =>
                      rw [bitDecode_list_of_undelimit_none (by simp) huy] at hxs
                      simp at hxs
                    | some ypr =>
                      rcases ypr with ⟨yp, yr⟩
                      have hydec := (undelimit_eq_some_iff _ yp yr).mp huy
                      rw [hydec, bitDecode_list_delimit] at hxs
                      obtain ⟨a, ha, hrest⟩ := Option.bind_eq_some_iff.mp hxs
                      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp hrest
                      have hyr_lt : yr.length < p := by
                        have : (y :: ys).length = (delimit yp).length + yr.length := by
                          rw [hydec, List.length_append]
                        rw [length_delimit_eq] at this; omega
                      have h1 := ihp yr.length hyr_lt yr rfl rest hr
                      have : (y :: ys).length = (delimit yp).length + yr.length := by
                        rw [hydec, List.length_append]
                      rw [length_delimit_eq] at this
                      simp; omega
              exact hlen_bl cl c hcl_dec
            by_cases hcb : ∀ l ∈ c, l.1 < n
            · split_ifs at hcl_spec
              have hk'_rem : 2 * rem'.length ≤ k' - (c.length + 1) := by omega
              have hrec := ih rem'.length hrem'_lt rem' rfl (rM + 1)
                (body ++ encodeClause c) (k' - (c.length + 1)) hk'_rem
              have hcl_eq : body ++ List.replicate (0 + c.length) true ++
                  false :: ([] ++ c.flatMap encodeLit) = body ++ encodeClause c := by
                simp [encodeClause, List.append_assoc]
              have hrep_succ : true :: List.replicate rM true = List.replicate (rM + 1) true :=
                List.replicate_succ.symm
              have hcl_spec' : bitToCnfStep^[k'] (pack8 [true] (Computability.encodeNat n)
                  (delimit rem') (delimit cl) [] [] (List.replicate rM true) body) =
                  bitToCnfStep^[k' - (c.length + 1)] (pack8 [false] (Computability.encodeNat n)
                    (delimit rem') (delimit []) [] [] (List.replicate (rM + 1) true)
                    (body ++ encodeClause c)) := by
                rw [hcl_eq, hrep_succ] at hcl_spec
                exact hcl_spec
              cases hrem'_dec : bitDecode (α := CNF) rem' with
              | none =>
                simp only [Option.bind_some, Option.map_none]
                rw [Function.iterate_succ_apply, hstep, hcl_spec']
                simpa [hrem'_dec] using hrec
              | some cs =>
                simp only [Option.bind_some, Option.map_some]
                rw [hrem'_dec] at hrec
                dsimp only at hrec
                rw [Function.iterate_succ_apply, hstep, hcl_spec']
                by_cases hcsb : ∀ c' ∈ cs, ∀ l ∈ c', l.1 < n
                · have hall : ∀ c' ∈ c :: cs, ∀ l ∈ c', l.1 < n := fun c' hc' l hl => by
                    rcases List.mem_cons.mp hc' with rfl | hmem
                    · exact hcb l hl
                    · exact hcsb c' hmem l hl
                  split_ifs at hrec
                  split_ifs with h1
                  · rw [hrec]
                    have hadd : rM + 1 + cs.length = rM + (c :: cs).length := by simp; omega
                    rw [hadd]
                    simp [List.flatMap_cons, List.append_assoc]
                  · exact absurd hall h1
                · have hnotall : ¬ ∀ c' ∈ c :: cs, ∀ l ∈ c', l.1 < n := fun h =>
                    hcsb fun c' hc' l hl => h c' (List.mem_cons_of_mem c hc') l hl
                  split_ifs at hrec
                  split_ifs with h1
                  · exact absurd h1 hnotall
                  · exact hrec
            · split_ifs at hcl_spec
              cases hrem'_dec : bitDecode (α := CNF) rem' with
              | none =>
                simp only [Option.bind_some, Option.map_none]
                rw [Function.iterate_succ_apply, hstep]
                exact hcl_spec
              | some cs =>
                simp only [Option.bind_some, Option.map_some]
                have hnotall : ¬ ∀ c' ∈ c :: cs, ∀ l ∈ c', l.1 < n := fun h =>
                  hcb (h c (List.mem_cons_self ..))
                split_ifs with h1
                · exact absurd h1 hnotall
                · rw [Function.iterate_succ_apply, hstep]
                  exact hcl_spec

private def unsatInit (x : List Bool) : List Bool :=
  pack8 [false] (normalizeNat (fstF x)) (delimit (sndF x)) (delimit []) [] [] [] []

private def unsatIter (s : List Bool) : List Bool :=
  bitToCnfStep^[(bitEncode s).length + 1] s

private def unsatOut (res : List Bool) : List Bool :=
  if isEmptyFn (f1 res) then [false] else f7 res ++ false :: f8 res

private def unsatToSat (x : List Bool) : List Bool :=
  if (undelimit x).isSome then unsatOut (unsatIter (unsatInit x)) else [false]

private lemma polyUnsatInit : IsPolyTime unsatInit := by
  unfold unsatInit
  exact polyPack8 (polyConst [false]) (polyFstF.comp NormalizeMachine.isPolyTime_normalizeNat)
    (polySndF.comp polyDelimit) (polyConst (delimit []))
    (polyConst []) (polyConst []) (polyConst []) (polyConst [])

private lemma polyUnsatIter : IsPolyTime unsatIter :=
  IsPolyTime.iterate polyBitToCnfStep 66 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h := bitToCnfStep_length_le s
    omega

private lemma polyUnsatOut : IsPolyTime unsatOut := by
  unfold unsatOut
  exact polyIf (polyF1.comp polyIsEmpty) (polyConst [false])
    (polyAppend polyF7 (polyAppend (polyConst [false]) polyF8))

private lemma polyUnsatToSat : IsPolyTime unsatToSat := by
  unfold unsatToSat
  exact polyIf polyUndelimitIsSome (polyComp (polyComp polyUnsatInit polyUnsatIter) polyUnsatOut)
    (polyConst [false])

open Classical in
private lemma satDec_unsatToSat (x : List Bool) :
    satDec (unsatToSat x) = !unsatDec x := by
  have hnil_sat : satDec [false] = true := by
    have h1 : ([false] : List Bool) = encodeCNF [] := rfl
    rw [h1]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF []).mpr
      (cnfSat_iff_exists_satisfies.mpr ⟨fun _ => false, by simp [CNF.satisfies_def]⟩)
  unfold unsatToSat unsatDec
  cases hu : undelimit x with
  | none =>
    have hdec : bitDecode (α := ℕ × CNF) x = none := by
      rw [bitDecode_prod_eq, hu]
    simp [hdec, hnil_sat]
  | some pr =>
    rcases pr with ⟨nBits, rem⟩
    have hx_eq : x = delimit nBits ++ rem := (undelimit_eq_some_iff x nBits rem).mp hu
    set n := Computability.decodeNat nBits
    have hn_norm : normalizeNat nBits = Computability.encodeNat n :=
      normalizeNat_eq_encode_decode nBits
    have hdec_pair : bitDecode (α := ℕ × CNF) x =
        (bitDecode (α := CNF) rem).map (fun φ => (n, φ)) := by
      rw [bitDecode_prod_eq, hu]
      have hnat : bitDecode (α := ℕ) nBits = some n := rfl
      dsimp only
      rw [hnat]
      cases bitDecode (α := CNF) rem <;> rfl
    have hinit_eq : unsatInit x =
        pack8 [false] (Computability.encodeNat n) (delimit rem) (delimit []) [] [] [] [] := by
      unfold unsatInit
      rw [hx_eq, fstF_delimit, sndF_delimit, hn_norm]
    simp only [Option.isSome_some, ↓reduceIte, hinit_eq]
    set init := pack8 [false] (Computability.encodeNat n) (delimit rem) (delimit []) [] [] [] []
    have hk : 2 * rem.length ≤ (bitEncode init).length + 1 := by
      rw [length_bitEncode_bits]
      simp only [init, pack8, List.length_append, length_delimit_eq, List.length_cons,
        List.length_nil]
      omega
    have hspec := bitToCnfStep_cnf_spec n rem 0 [] ((bitEncode init).length + 1) hk
    cases hrem_dec : bitDecode (α := CNF) rem with
    | none =>
      rw [hrem_dec] at hspec hdec_pair
      rw [hdec_pair]
      have herr : unsatIter init = pack8 [] [] (delimit []) (delimit []) [] [] [] [] := hspec
      rw [herr, unsatOut, (pack8_fields [] [] (delimit []) (delimit []) [] [] [] []).1]
      simp [isEmptyFn, hnil_sat]
    | some φ =>
      rw [hrem_dec] at hspec hdec_pair
      dsimp only at hspec
      rw [hdec_pair]
      simp only [Option.map_some]
      by_cases hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n
      · split_ifs at hspec
        have hres : unsatIter init =
            pack8 [false] (Computability.encodeNat n) (delimit []) (delimit []) [] []
              (List.replicate φ.length true) (φ.flatMap encodeClause) := by
          simpa [unsatIter, init] using hspec
        have hfn : unsatOut (unsatIter init) = encodeCNF φ := by
          rw [hres, unsatOut]
          have hf := pack8_fields [false] (Computability.encodeNat n) (delimit []) (delimit [])
            [] [] (List.replicate φ.length true) (φ.flatMap encodeClause)
          rw [hf.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2]
          rfl
        rw [hfn]
        have hsat_iff : (∀ assign : Fin n → Bool,
            ¬ CNF.Satisfies (fun v => if h : v < n then assign ⟨v, h⟩ else false) φ) ↔
            ¬ CNFSat φ := by
          rw [cnfSat_iff_bounded n φ hb, not_exists]
        rw [Bool.eq_iff_iff, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
        by_cases hsat : CNFSat φ
        · have hfalse : decide ((∀ c ∈ φ, ∀ l ∈ c, l.1 < n) ∧
              ∀ assign : Fin n → Bool,
                ¬ CNF.Satisfies
                  (fun v => if h : v < n then assign ⟨v, h⟩ else false) φ) = false := by
            rw [decide_eq_false_iff_not]; intro h; exact hsat_iff.mp h.2 hsat
          rw [hfalse]; simp [hsat]
        · have htrue : decide ((∀ c ∈ φ, ∀ l ∈ c, l.1 < n) ∧
              ∀ assign : Fin n → Bool,
                ¬ CNF.Satisfies
                  (fun v => if h : v < n then assign ⟨v, h⟩ else false) φ) = true := by
            rw [decide_eq_true_iff]; exact ⟨hb, hsat_iff.mpr hsat⟩
          rw [htrue]; simp [hsat]
      · split_ifs at hspec
        have herr : unsatIter init = pack8 [] [] (delimit []) (delimit []) [] [] [] [] := by
          simpa [unsatIter, init] using hspec
        rw [herr, unsatOut, (pack8_fields [] [] (delimit []) (delimit []) [] [] [] []).1]
        have hfalse : decide ((∀ c ∈ φ, ∀ l ∈ c, l.1 < n) ∧
            ∀ assign : Fin n → Bool,
              ¬ CNF.Satisfies
                (fun v => if h : v < n then assign ⟨v, h⟩ else false) φ) = false := by
          rw [decide_eq_false_iff_not]; intro h; exact hb h.1
        rw [hfalse]
        simp [isEmptyFn, hnil_sat]

/-- Membership half: `unsatDec ∈ coNP`. -/
private lemma unsatDec_mem_coNP : unsatDec ∈ coNP := by
  change unsatDecᶜ ∈ NP
  have heq : unsatDecᶜ = satDec ∘ unsatToSat := funext fun x => (satDec_unsatToSat x).symm
  rw [heq]
  exact satDec_comp_mem_NP polyUnsatToSat

end unsat_conp_complete_proof

/-- **UNSAT is coNP-complete.** The UNSAT decision problem lies in coNP, and every decision
problem in coNP has a polynomial-time many-one reduction to it.

Source: S. A. Cook, "The complexity of theorem-proving
procedures", Proceedings of the Third Annual ACM Symposium on Theory of Computing (STOC
1971), 151-158; L. A. Levin, "Universal search problems", Problems of Information
Transmission 9 (1973), 265-266. -/
public theorem unsat_conp_complete :
    unsatDec ∈ MetaMathlibExt.ComplexityTheory.coNP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.coNP →
          Cslib.CookLevin.PolyManyOneRed L unsatDec :=
  ⟨unsat_conp_complete_proof.unsatDec_mem_coNP, unsat_conp_complete_proof.unsatDec_coNP_hard⟩

end MetaMathlibExt.Complexity.KeyTheorems.UNSATCoNPComplete
