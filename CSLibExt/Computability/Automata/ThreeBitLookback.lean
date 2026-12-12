/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-! # A shift-register detector and its guessing automaton -/

@[expose] public section

namespace LookbackBit

/-- **Deterministic register for a specified bit counted from the right.**
For natural $d$, keep $d+1$ bits initially zero. A new bit enters slot zero, every older slot
moves one place toward slot $d$, and its previous occupant drops out. Accept when slot $d$
is one. The register holds newest bits first; short words have zero in unfilled slots.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2.3, p. 30, displays the eight-state, three-bit machine with zero padding.
Here the slot order is reversed for indexing and the width is any positive integer. -/
def register (d : ℕ) : DFA Bool (Fin (d + 1) → Bool) where
  start := fun _ => false
  step q b := Fin.cases b (fun i => q i.castSucc)
  accept := {q | q (Fin.last d) = true}

/-- **Guess the tested one and then consume exactly the remaining letters.**
The waiting state can stay on every bit and can also guess on one. The state indexed $i$
means the guess has been followed by $i$ letters. Each later letter advances it by one, and
there is no next step from the final index $d$. The only accepting state is index $d$.
For $d=0$ the successful guess is on the last bit itself.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.2, pp. 37–38, displays this waiting state and three-stage guessing chain
for the third bit from the right. The chain length here is $d+1$. -/
def guess (d : ℕ) : NFA Bool (Option (Fin (d + 1))) where
  start := {none}
  accept := {some (Fin.last d)}
  step s b := {t | match t with
    | none => s = none
    | some i => Fin.cases (s = none ∧ b = true) (fun j => s = some j.castSucc) i}

private def subset {d : ℕ} (q : Fin (d + 1) → Bool) : Set (Option (Fin (d + 1))) :=
  {t | match t with | none => True | some i => q i = true}

private theorem subset_step (d : ℕ) (q : Fin (d + 1) → Bool) (b : Bool) :
    (guess d).stepSet (subset q) b = subset ((register d).step q b) := by
  ext t
  rw [NFA.mem_stepSet]
  cases t with
  | none => exact ⟨fun _ => trivial,fun _ => ⟨none,trivial,rfl⟩⟩
  | some i =>
    cases i using Fin.cases with
    | zero =>
      change (∃ t, t ∈ subset q ∧ t = none ∧ b = true) ↔ b = true
      exact ⟨fun ⟨_,_,_,ht⟩ => ht,fun ht => ⟨none,trivial,rfl,ht⟩⟩
    | succ j =>
      change (∃ t, t ∈ subset q ∧ t = some j.castSucc) ↔ q j.castSucc = true
      exact ⟨fun ⟨_,ht,rfl⟩ => ht,fun ht => ⟨_,ht,rfl⟩⟩

/-- **The live guesses are exactly the one bits of the deterministic register.**
At any input prefix, the waiting state is still reachable. Index $i$ of the nondeterministic
chain is reachable precisely when slot $i$ of the zero-padded register contains a one. This is
the bit at index $i$ in the reversed prefix, using zero for missing entries. Thus, for every
natural $d$, both machines accept exactly the words whose $(d + 1)$st bit from the right is one.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §§2.2.3 and 2.4.2, pp. 30, 37–38, gives the two concrete diagrams and asserts
they accept the same language. Here the full prefix-by-prefix correspondence is proved for
arbitrary positive width, including words shorter than the tested position. -/
theorem correspondence (d : ℕ) (w : List Bool) :
    (∀ i : Fin (d + 1), (register d).eval w i = (w.reverse[i.val]?).getD false) ∧
    none ∈ (guess d).eval w ∧
    (∀ i : Fin (d + 1), some i ∈ (guess d).eval w ↔ (register d).eval w i = true) ∧
    (w ∈ (guess d).accepts ↔ w ∈ (register d).accepts) := by
  have bits (v : List Bool) (i : Fin (d + 1)) :
      (register d).eval v i = (v.reverse[i.val]?).getD false := by
    induction v using List.reverseRecOn generalizing i with
    | nil => simp [DFA.eval,register]
    | append_singleton v b ih =>
      rw [DFA.eval_append_singleton]
      cases i using Fin.cases with
      | zero => simp [register]
      | succ j => simpa [register] using ih j.castSucc
  have run (v : List Bool) : (guess d).eval v = subset ((register d).eval v) := by
    induction v using List.reverseRecOn with
    | nil => ext t; cases t <;> simp [subset,guess,register,DFA.eval]
    | append_singleton v b ih =>
      rw [NFA.eval_append_singleton,ih,subset_step,DFA.eval_append_singleton]
  refine ⟨bits w, run w ▸ trivial, fun i => ?_, ?_⟩
  · rw [run]; rfl
  · change (∃ q ∈ ({some (Fin.last d)} : Set _), q ∈ (guess d).eval w) ↔
        (register d).eval w (Fin.last d) = true
    simp only [Set.mem_singleton_iff,exists_eq_left,run]
    rfl

/-- **All bit histories force distinct deterministic states.**
For each $d\ge0$, any finite deterministic recognizer of the guessing machine's language needs
at least $2^{d+1}$ states. The shift register attains that count, whereas the displayed guessing
chain uses $d+2$ states including its waiting state. The lower bound concerns deterministic
states, not nondeterministic minimality.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §§2.2.3 and 2.4.2, pp. 30, 37–38, contrasts eight deterministic states with
four nondeterministic ones for a three-bit window. The general sharp deterministic lower bound
is supplied here by distinguishing histories with common zero continuations. -/
theorem state_comparison {σ : Type*} [Fintype σ] (d : ℕ) (D : DFA Bool σ)
    (hD : D.accepts = (guess d).accepts) :
    2^(d + 1) ≤ Fintype.card σ ∧ Fintype.card (Fin (d + 1) → Bool) = 2^(d + 1) ∧
      Fintype.card (Option (Fin (d + 1))) = d+2 := by
  let history (v : Fin (d + 1) → Bool) := (List.ofFn v).reverse
  have probe (v : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
      history v ++ List.replicate (d-i.val) false ∈ D.accepts ↔ v i = true := by
    let w := history v ++ List.replicate (d-i.val) false
    rw [hD, (correspondence d w).2.2.2]
    change (register d).eval w (Fin.last d) = true ↔ _
    rw [(correspondence d w).1]
    have hle : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    simp only [w,history,Fin.val_last,List.reverse_append,List.reverse_replicate,
      List.reverse_reverse]
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_sub_self hle,
      List.getElem?_ofFn, dite_eq_left i.isLt]
    rfl
  have inj : Function.Injective (fun v => D.eval (history v)) := by
    intro v z he
    funext i
    let u := List.replicate (d-i.val) false
    have hr : D.eval (history v ++ u) = D.eval (history z ++ u) := by
      change D.evalFrom D.start _ = D.evalFrom D.start _
      simp only [DFA.evalFrom_of_append]
      exact congrArg (fun q => D.evalFrom q u) he
    have iff' : history v ++ u ∈ D.accepts ↔ history z ++ u ∈ D.accepts := by
      simp only [DFA.mem_accepts,hr]
    rw [probe,probe] at iff'
    exact Bool.eq_iff_iff.mpr iff'
  refine ⟨?_,by simp,by simp⟩
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective _ inj

end LookbackBit
