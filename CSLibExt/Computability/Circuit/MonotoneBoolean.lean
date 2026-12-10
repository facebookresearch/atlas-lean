/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Circuit.Synthesis
import Mathlib.Data.Fintype.Pi

/-!
# Expressive power of the positive Boolean basis

**Order preservation.** Every wire in a straight-line circuit over conjunction, disjunction and
literals is nondecreasing in the input tuple. Conversely, for each accepting assignment $a$ of
a monotone output, conjoin the variables set in $a$. Disjoining these terms recognizes exactly
the upward closure of the accepting assignments, which is the accepting set itself. The two
literals implement the empty conjunction and empty disjunction.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(order preservation and the failure of universality; the synthesis converse is additional).
-/

@[expose] public section

namespace Cslib.Circuits.MonotoneBoolean

/-- **Positive Boolean signature.** Remove negation from the De Morgan signature. The remaining
symbols are binary conjunction, binary disjunction and the two nullary literals.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(choice of allowed operations; the subtype is a CSLib encoding). -/
abbrev signature : Signature where
  Op := {op : Boolean.Op // op ≠ .not}
  Arity op := Boolean.signature.Arity op.val

/-- **Positive gate evaluation.** Each allowed operation keeps its De Morgan truth table; in
particular a literal produces its fixed bit without consulting an input.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(semantics of the positive basis). -/
abbrev interpretation : Interpretation signature Bool := fun op => Boolean.interpretation op.val

variable {n m g : ℕ}

private theorem gate_monotone (op : signature.Op) : Monotone (interpretation op) := by
  rcases op with ⟨op, h⟩
  cases op with
  | not => exact (h rfl).elim
  | const b => exact monotone_const
  | and => intro x y hxy; exact inf_le_inf (hxy 0) (hxy 1)
  | or => intro x y hxy; exact sup_le_sup (hxy 0) (hxy 1)

private theorem gates_le (p : Program signature n g) {x y : Fin n → Bool} (h : x ≤ y) :
    p.eval interpretation x ≤ p.eval interpretation y := by
  induction p with
  | empty => exact fun i => i.elim0
  | gate p l ih =>
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Program.eval_gate_last, Program.eval_gate_last]
      apply gate_monotone l.op
      intro a
      simp only [Function.comp_apply]
      cases l.wires a with
      | input i => exact h i
      | gate k => exact ih k
    · simpa only [Program.eval_gate_castSucc] using ih k

/-- **Circuit outputs preserve order.** Increasing any subset of input bits cannot lower any
selected output bit of a positive Boolean circuit. Both tuples use the coordinatewise order.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(monotonicity, stated here for the whole output tuple). -/
theorem monotone_eval (c : Circuit signature n m) : Monotone (c.eval interpretation) := by
  intro x y h j
  change Wire.elim x (c.program.eval interpretation x) (c.outputs j) ≤
    Wire.elim y (c.program.eval interpretation y) (c.outputs j)
  cases c.outputs j with
  | input i => exact h i
  | gate k => exact gates_le c.program h k

private abbrev Builds (f : (Fin n → Bool) → Bool) :=
  ∃ cost, Synthesis interpretation (inputs n) {f} cost

private theorem builds_literal (b : Bool) : Builds (n := n) (fun _ => b) :=
  ⟨1, Synthesis.nullary (I := interpretation) ⟨.const b, by simp⟩ rfl⟩

private theorem builds_and {f g : (Fin n → Bool) → Bool} (hf : Builds f) (hg : Builds g) :
    Builds (fun x => f x && g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, ha.binary hb ⟨.and, by decide⟩⟩

private theorem builds_or {f g : (Fin n → Bool) → Bool} (hf : Builds f) (hg : Builds g) :
    Builds (fun x => f x || g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, ha.binary hb ⟨.or, by decide⟩⟩

-- The term for a row checks just its true coordinates, not equality to the entire row.
private theorem builds_upperCone (a : Fin n → Bool) : Builds (fun x => decide (a ≤ x)) := by
  classical
  have checks (s : Finset (Fin n)) : Builds (fun x => decide (∀ i ∈ s, a i ≤ x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using builds_literal (n := n) true
    | insert i s hi ih =>
      have bit : Builds (fun x => decide (a i ≤ x i)) := by
        cases hai : a i with
        | false => simpa [hai] using builds_literal (n := n) true
        | true =>
          have proj : Builds (fun x => x i) := ⟨0, Synthesis.of_mem ⟨i, rfl⟩⟩
          simpa [hai, Bool.le_iff_imp] using proj
      simpa using builds_and bit ih
  simpa [Pi.le_def] using checks Finset.univ

private theorem builds_of_monotone (f : (Fin n → Bool) → Bool) (hf : Monotone f) : Builds f := by
  classical
  have union (rows : Finset (Fin n → Bool)) : Builds (fun x => decide (∃ a ∈ rows, a ≤ x)) := by
    induction rows using Finset.induction_on with
    | empty => simpa using builds_literal (n := n) false
    | insert a rows ha ih => simpa using builds_or (builds_upperCone a) ih
  let accepting := Finset.univ.filter fun a => f a = true
  have eqn : (fun x => decide (∃ a ∈ accepting, a ≤ x)) = f := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, accepting, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hax⟩ => Bool.le_iff_imp.mp (hf hax) ha, fun hx => ⟨x, hx, le_rfl⟩⟩
  exact eqn ▸ union accepting

/-- **Exact expressive power of positive circuits.** A map from $n$ input bits to $m$ output
bits has a circuit using binary meets, binary joins and the two literals exactly when it is
monotone. The input and output counts may independently be zero.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(the necessary condition; sufficiency by positive disjunctive normal form and the empty-arity
cases are proved here). -/
theorem exists_computes_iff_monotone (f : (Fin n → Bool) → Fin m → Bool) :
    (∃ c : Circuit signature n m, c.Computes interpretation f) ↔ Monotone f := by
  constructor
  · rintro ⟨c, hc⟩
    rw [← funext hc]
    exact monotone_eval c
  · intro hf
    choose cost h using fun j : Fin m => builds_of_monotone (fun x => f x j) (fun _ _ h => hf h j)
    obtain ⟨c, hc, -⟩ := (Synthesis.family (fun j x => f x j) cost h).exists_circuit_outputs
    exact ⟨c, hc⟩

/-- **Negation witnesses nonuniversality.** No one-input positive circuit with one output can
realize the bit flip $b\mapsto\neg b$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.4, printed p. 155, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(nonuniversality, witnessed here by the order reversal on a single bit). -/
theorem not_computes_not : ¬ ∃ c : Circuit signature 1 1,
    c.Computes interpretation (single fun x => !x 0) := by
  intro h
  have mono := (exists_computes_iff_monotone _).1 h
  have bad := mono (show (fun _ : Fin 1 => false) ≤ (fun _ => true) from fun _ => Bool.false_le _) 0
  contradiction

end Cslib.Circuits.MonotoneBoolean
