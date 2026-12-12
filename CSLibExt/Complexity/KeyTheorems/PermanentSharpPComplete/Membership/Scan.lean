/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Symbol scans

Finite-state transducers over symbols `some b` (a payload bit) and `none` (a separator), and their
raw form on bit strings, where `some b` is written `true, b` and `none` is written `false`. A
symbol transducer runs on raw bit strings as a finite-state scan (`lift`), so it is
polynomial-time; on the raw form of a symbol list it computes the raw form of its symbol output
(`lift_enc`). A potential bounds the output length (`lift_length_le`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan)

/-! ### Symbols -/

/-- **Raw form of a symbol list.** For a list of symbols, each a bit $b$ written `some b` or a
separator written `none`, the raw form is the bit string obtained by replacing, in order, each
`some b` by the two bits `true, b` and each `none` by the bit `false`. -/
def enc : List (Option Bool) → List Bool
  | [] => []
  | some b :: l => true :: b :: enc l
  | none :: l => false :: enc l

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons_some (b : Bool) (l : List (Option Bool)) :
    enc (some b :: l) = true :: b :: enc l := rfl
@[simp] theorem enc_cons_none (l : List (Option Bool)) : enc (none :: l) = false :: enc l := rfl

@[simp] theorem enc_append (a b : List (Option Bool)) : enc (a ++ b) = enc a ++ enc b := by
  induction a with
  | nil => rfl
  | cons s a ih => cases s <;> simp [ih]

/-- **Raw length of a symbol.** The raw length of a bit symbol `some b` is $2$ and that of the
separator `none` is $1$. -/
def rl : Option Bool → ℕ
  | some _ => 2
  | none => 1

/-- The raw form of a symbol list is as long as the sum of the raw lengths of its symbols. -/
theorem length_enc (l : List (Option Bool)) : (enc l).length = (l.map rl).sum := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih, rl] <;> omega

/-- **Output of a symbol transducer.** For a transition function `step`, sending a state and a
symbol to a new state and a list of output symbols, a state $q$ and a list of symbols
$s_1, \dots, s_k$, this is the concatenation of the output lists of the $k$ transitions taken from
$q$ when reading $s_1, \dots, s_k$ in order. -/
def sout {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) :
    Q → List (Option Bool) → List (Option Bool)
  | _, [] => []
  | q, s :: l => (step q s).2 ++ sout step (step q s).1 l

/-- **Final state of a symbol transducer.** For a transition function `step`, a state $q$ and a
list of symbols $s_1, \dots, s_k$, this is the state reached from $q$ by the transitions of `step`
when reading $s_1, \dots, s_k$ in order. -/
def sfin {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) :
    Q → List (Option Bool) → Q
  | q, [] => q
  | q, s :: l => sfin step (step q s).1 l

@[simp] theorem sout_nil {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q) :
    sout step q [] = [] := rfl
@[simp] theorem sfin_nil {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q) :
    sfin step q [] = q := rfl
@[simp] theorem sout_cons {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q)
    (s : Option Bool) (l : List (Option Bool)) :
    sout step q (s :: l) = (step q s).2 ++ sout step (step q s).1 l := rfl
@[simp] theorem sfin_cons {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q)
    (s : Option Bool) (l : List (Option Bool)) :
    sfin step q (s :: l) = sfin step (step q s).1 l := rfl

theorem sout_append {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q)
    (a b : List (Option Bool)) :
    sout step q (a ++ b) = sout step q a ++ sout step (sfin step q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons s a ih => simp [ih]

theorem sfin_append {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (q : Q)
    (a b : List (Option Bool)) :
    sfin step q (a ++ b) = sfin step (sfin step q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons s a ih => simp [ih]

/-- If a state $q$ goes back to $q$ on every bit symbol `some b` and outputs `some b`, then from
$q$ a list of bit symbols is output unchanged and the final state is $q$. -/
theorem sout_copy {Q : Type} {step : Q → Option Bool → Q × List (Option Bool)} {q : Q}
    (h : ∀ b, step q (some b) = (q, [some b])) (l : List Bool) :
    sout step q (l.map some) = l.map some ∧ sfin step q (l.map some) = q := by
  induction l with
  | nil => simp
  | cons b l ih => simp [h, ih]

/-! ### Raw lift -/

/-- **Raw transition of a symbol transducer.** The transition function, on pairs $(q, f)$ of a
state $q$ of `step` and a flag $f$ marking a pending `true`, of the bit-string scan that runs
`step` on raw forms. From $(q, \mathrm{false})$, the bit `true` leads to $(q, \mathrm{true})$
with no output, and the bit `false` takes the transition of `step` from $q$ on `none`. From
$(q, \mathrm{true})$, a bit $b$ takes the transition of `step` from $q$ on `some b`. A transition
of `step` to a state $q'$ with output list $o$ leads to $(q', \mathrm{false})$ and emits the raw
form of $o$. -/
def rstep {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) :
    Q × Bool → Bool → (Q × Bool) × List Bool
  | (q, false), true => ((q, true), [])
  | (q, false), false => (((step q none).1, false), enc (step q none).2)
  | (q, true), b => (((step q (some b)).1, false), enc (step q (some b)).2)

/-- **Raw scan of a symbol transducer.** For a transition function `step`, a function `fin` from
states to bit strings and a state $q$, this is the finite-state scan on bit strings with the raw
transitions of `step`, started from $q$ with no pending `true`, which at the end of the input
emits `fin` of the state of `step` it has reached. -/
def lift {Q : Type} (step : Q → Option Bool → Q × List (Option Bool)) (fin : Q → List Bool)
    (q : Q) : List Bool → List Bool :=
  scan (rstep step) (fun p => fin p.1) (q, false)

/-- On the raw form of a symbol list $l$, the raw scan of `step` from $q$ outputs the raw form of
the symbol output of `step` on $l$ from $q$, followed by `fin` of the final state. -/
theorem lift_enc {Q : Type} (step : Q → Option Bool → Q × List (Option Bool))
    (fin : Q → List Bool) (q : Q) (l : List (Option Bool)) :
    lift step fin q (enc l) = enc (sout step q l) ++ fin (sfin step q l) := by
  induction l generalizing q with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | none => simp [lift, scan, rstep, ← ih]
    | some b => simp [lift, scan, rstep, ← ih]

/-! ### Length bounds -/

/-- **Length bound for a finite-state scan.** If a potential $P$ on states satisfies
$|o| + P(q') \le 1 + P(q)$ for every transition from $q$ to $q'$ with output $o$, and every final
output from a state $q$ has length at most $P(q) + C$, then the output of the scan from $q$ on a
bit string $x$ has length at most $|x| + P(q) + C$. -/
theorem scan_length_le {Q : Type} (step : Q → Bool → Q × List Bool) (finish : Q → List Bool)
    (P : Q → ℕ) (C : ℕ) (hs : ∀ q b, (step q b).2.length + P (step q b).1 ≤ 1 + P q)
    (hf : ∀ q, (finish q).length ≤ P q + C) (q : Q) (x : List Bool) :
    (scan step finish q x).length ≤ x.length + P q + C := by
  induction x generalizing q with
  | nil => simpa [scan] using hf q
  | cons b x ih =>
    have h1 := hs q b
    have h2 := ih (step q b).1
    simp only [scan, List.length_append, List.length_cons]
    omega

/-- **Length bound for the raw scan of a symbol transducer.** If a potential `pot` on states
satisfies $|\mathrm{raw}(o)| + \mathrm{pot}(q') \le \mathrm{rl}(s) + \mathrm{pot}(q)$ for every
transition from $q$ on a symbol $s$ to $q'$ with output $o$, and `fin` has outputs of length at
most $C$, then the raw scan from $q$ on a bit string $x$ outputs at most
$|x| + \mathrm{pot}(q) + C$ bits. -/
theorem lift_length_le {Q : Type} (step : Q → Option Bool → Q × List (Option Bool))
    (fin : Q → List Bool) (pot : Q → ℕ) (C : ℕ)
    (hs : ∀ q s, (enc (step q s).2).length + pot (step q s).1 ≤ rl s + pot q)
    (hf : ∀ q, (fin q).length ≤ C) (q : Q) (x : List Bool) :
    (lift step fin q x).length ≤ x.length + pot q + C := by
  have := scan_length_le (rstep step) (fun p => fin p.1)
    (fun p => pot p.1 + if p.2 then 1 else 0) C ?_ ?_ (q, false) x
  · simpa [lift] using this
  · rintro ⟨q, f⟩ b
    cases f
    · cases b
      · have := hs q none
        simp only [rstep, rl] at this ⊢
        simp only [Bool.false_eq_true, ite_false]
        omega
      · simp only [rstep, List.length_nil, ite_true]
        omega
    · have := hs q (some b)
      simp only [rstep, rl] at this ⊢
      simp only [Bool.false_eq_true, ite_false, ite_true]
      omega
  · rintro ⟨q, f⟩
    have := hf q
    simp only
    split <;> omega

/-! ### Components -/

/-- **Symbol form of a list of components.** For a list of bit strings $c_1, \dots, c_k$, the list
of symbols made of the bits of $c_1$ as bit symbols followed by the separator `none`, then the same
for $c_2$, and so on up to $c_k$. -/
def encC (cs : List (List Bool)) : List (Option Bool) :=
  (cs.map fun c => c.map some ++ [none]).flatten

@[simp] theorem encC_nil : encC [] = [] := rfl
@[simp] theorem encC_cons (c : List Bool) (cs : List (List Bool)) :
    encC (c :: cs) = c.map some ++ none :: encC cs := by
  simp [encC]

open MetaMathlibExt.ComplexityTheory in
/-- A symbol transducer with finitely many states runs in polynomial time on raw bit strings. -/
theorem isPolyTime_lift {Q : Type} [Finite Q] (step : Q → Option Bool → Q × List (Option Bool))
    (fin : Q → List Bool) (q : Q) : IsPolyTime (lift step fin q) :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan _ _ _

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
