/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# Testing word equality using NAND

The two constructions share a conjunction of nonempty lists of bit tests. A comparison of two
variable bits needs five gates here. A prescribed bit instead selects a wire or its negation;
the prescribed word affects the wiring but is not an extra circuit input.
-/

namespace Cslib.Circuits

-- A single operation, always binary; in particular there are no nullary gates.
local notation "NandBasis" => Signature.mk Unit (fun _ => 2)
local notation "nandSem" => (fun (_ : Unit) (b : Fin 2 → Bool) => !(b 0 && b 1))

variable {m g : ℕ}

private def pairLine (u v : Wire m g) : Line NandBasis m g := ⟨(), ![u, v]⟩

private def meet : Circuit NandBasis 2 1 :=
  let p : Program NandBasis 2 1 := .gate .empty (pairLine (.input 0) (.input 1))
  ⟨p.gate (pairLine (.gate 0) (.gate 0)), fun _ => .gate 1⟩

private theorem eval_meet (x : Fin 2 → Bool) : meet.eval nandSem x 0 = (x 0 && x 1) := by
  change (!(!(x 0 && x 1) && !(x 0 && x 1))) = _
  simp

-- Form a disjunction from the two complemented bits, and NAND it with the NAND of the bits.
private def agree : Circuit NandBasis 2 1 :=
  let p : Program NandBasis 2 1 := .gate .empty (pairLine (.input 0) (.input 0))
  let q := p.gate (pairLine (.input 1) (.input 1))
  let r := q.gate (pairLine (.gate 0) (.gate 1))
  let s := r.gate (pairLine (.input 0) (.input 1))
  ⟨s.gate (pairLine (.gate 2) (.gate 3)), fun _ => .gate 4⟩

private theorem eval_agree (x : Fin 2 → Bool) : agree.eval nandSem x 0 = decide (x 0 = x 1) := by
  change (!(!(!(x 0 && x 0) && !(x 1 && x 1)) && !(x 0 && x 1))) = _
  cases x 0 <;> cases x 1 <;> rfl

private def literal (i : Fin m) (b : Bool) : Circuit NandBasis m 1 :=
  if b then .wiring _ (fun _ => i)
  else ⟨.gate .empty (pairLine (.input i) (.input i)), fun _ => .gate 0⟩

private theorem eval_literal (i : Fin m) (b : Bool) (x : Fin m → Bool) :
    (literal i b).eval nandSem x 0 = decide (x i = b) := by
  cases b with
  | false => change (!(x i && x i)) = _; cases x i <;> rfl
  | true => change x i = _; cases x i <;> rfl

-- All component circuits see the same input; their designated output wires feed `meet`.
private def conjoin : (k : ℕ) → (Fin (k + 1) → Circuit NandBasis m 1) → Circuit NandBasis m 1
  | 0, tests => tests 0
  | k + 1, tests => meet.comp ((tests 0).append (conjoin k (tests ∘ Fin.succ)))

private theorem size_conjoin (k : ℕ) (t : Fin (k + 1) → Circuit NandBasis m 1) :
    (conjoin k t).size = 2 * k + ∑ i, (t i).size := by
  induction k with
  | zero => simp [conjoin]
  | succ k ih =>
    rw [conjoin, Circuit.size_comp, Circuit.size_append, ih,
      Fin.sum_univ_succ (fun i => (t i).size)]
    change _ + 2 = _
    simp only [Function.comp_apply, Nat.mul_succ]
    omega

private theorem eval_conjoin (k : ℕ) (t : Fin (k + 1) → Circuit NandBasis m 1) (x : Fin m → Bool) :
    (conjoin k t).eval nandSem x 0 = true ↔ ∀ i, (t i).eval nandSem x 0 = true := by
  induction k with
  | zero => simp [conjoin, Fin.forall_fin_one]
  | succ k ih =>
    rw [conjoin, Circuit.eval_comp, eval_meet, Circuit.eval_append, Fin.forall_fin_succ]
    change (_ && (conjoin k (t ∘ Fin.succ)).eval nandSem x 0) = true ↔ _
    rw [Bool.and_eq_true, ih]
    rfl

/-- **Equality with both words on input wires.** For width $k+1$, put one word in each of two
consecutive input blocks. The circuit tests corresponding bit pairs and joins the results using
only binary NAND operations.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.2, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The gate layout is one realization for positive widths. -/
public def Circuit.nandWordEquality (k : ℕ) : Circuit NandBasis ((k + 1) + (k + 1)) 1 :=
  conjoin k fun i => agree.mapInputs ![i.castAdd (k + 1), i.natAdd (k + 1)]

/-- **A linear NAND count for two variable words.** At width $k+1$, the comparison returns true
exactly when the two input blocks agree. Its gate count is $7k+5$, charging five gates for each
bit pair and two for each conjunction that combines pairs.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.2, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise gives the asymptotic target; the exact count belongs to this implementation. -/
public theorem Circuit.nandWordEquality_spec (k : ℕ) :
    (nandWordEquality k).size = 7 * k + 5 ∧ (nandWordEquality k).Computes nandSem
      (single fun x => decide (x ∘ Fin.castAdd (k + 1) = x ∘ Fin.natAdd (k + 1))) := by
  constructor
  · rw [nandWordEquality, size_conjoin]
    simp only [Circuit.mapInputs_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change 2 * k + (k + 1) * 5 = _
    omega
  · intro x
    funext j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    apply Bool.eq_iff_iff.mpr
    rw [nandWordEquality, eval_conjoin]
    simp only [Circuit.eval_mapInputs, eval_agree, decide_eq_true_eq, single_apply, funext_iff,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp

/-- **Hardwiring a comparison pattern.** Fix a nonempty word of width $k+1$. For each one in
the pattern, pass the corresponding input bit through; for each zero, negate it by connecting
both ports of one NAND gate to that input. Combine the resulting literals by conjunction. For
the one-bit pattern $1$, copy the input through two inversions so a gate supplies the output.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.3, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The pattern chooses the circuit; its bits are not supplied as constant gates. -/
public def Circuit.nandPatternEquality {k : ℕ} (pattern : Fin (k + 1) → Bool) :
    Circuit NandBasis (k + 1) 1 :=
  if k = 0 ∧ pattern 0 = true then meet.mapInputs (fun _ => 0)
  else conjoin k fun i => literal i (pattern i)

/-- **A linear NAND count for a prescribed word.** For a pattern of width $k+1$, the circuit
accepts exactly that pattern and uses at most $3k+2$ gates. No truth-value constants are
available as input wires or operations.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.3, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The stated coefficient is a construction bound rather than a minimum. -/
public theorem Circuit.nandPatternEquality_spec {k : ℕ} (pattern : Fin (k + 1) → Bool) :
    (nandPatternEquality pattern).size ≤ 3 * k + 2 ∧ (nandPatternEquality pattern).Computes nandSem
      (single fun x => decide (x = pattern)) := by
  unfold nandPatternEquality
  split
  · next h =>
      obtain ⟨rfl, hp⟩ := h
      refine ⟨Nat.le_refl 2, ?_⟩
      intro x
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      rw [Circuit.eval_mapInputs, eval_meet]
      simp [single, funext_iff, Fin.forall_fin_one, hp]
  constructor
  · rw [size_conjoin]
    have hl (i : Fin (k + 1)) : (literal i (pattern i)).size ≤ 1 := by
      cases pattern i with
      | false => exact Nat.le_refl 1
      | true => exact Nat.zero_le 1
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one] at hs
    omega
  · intro x
    funext j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    apply Bool.eq_iff_iff.mpr
    rw [eval_conjoin]
    simp only [eval_literal, single_apply, decide_eq_true_eq, funext_iff]

-- At the all-zero input, one zero input wire, if present, fixes a NAND line to true.
-- A line fed only by gates needs no additional input once its earlier gates are fixed.
private theorem line_zero_certificate (l : Line NandBasis m g) :
    ∃ t : Finset (Fin m), t.card ≤ 1 ∧ ∀ (x : Fin m → Bool), (∀ i ∈ t, x i = false) →
      ∀ v : Fin g → Bool, l.eval nandSem x v = l.eval nandSem (fun _ => false) v := by
  cases ha : l.wires 0 with
  | input i =>
    refine ⟨{i}, by simp, fun x hx v => ?_⟩
    simp [Line.eval, ha, hx i (by simp)]
  | gate a =>
    cases hb : l.wires 1 with
    | input i =>
      refine ⟨{i}, by simp, fun x hx v => ?_⟩
      simp [Line.eval, hb, hx i (by simp)]
    | gate b => exact ⟨∅, by simp, fun x _ v => by simp [Line.eval, ha, hb]⟩

private theorem program_zero_certificate (p : Program NandBasis m g) :
    ∃ s : Finset (Fin m), s.card ≤ g ∧ ∀ (x : Fin m → Bool), (∀ i ∈ s, x i = false) →
      p.eval nandSem x = p.eval nandSem (fun _ => false) := by
  induction p with
  | empty => exact ⟨∅, le_rfl, fun _ _ => rfl⟩
  | gate p l ih =>
    obtain ⟨s, hs, old⟩ := ih
    obtain ⟨t, ht, line⟩ := line_zero_certificate l
    refine ⟨s ∪ t, (Finset.card_union_le s t).trans (Nat.add_le_add hs ht), fun x hx => ?_⟩
    have hp := old x fun i hi => hx i (Finset.mem_union_left _ hi)
    have hl := line x fun i hi => hx i (Finset.mem_union_right _ hi)
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Program.eval_gate_last, hp] using hl (p.eval nandSem (fun _ => false))
    · simp only [Program.eval_gate_castSucc, hp]

/-- **Every input bit costs a gate in a NAND equality test.** Suppose a single-output binary NAND
circuit accepts exactly the equal pairs of $k$-bit words. Its number of gates is at least $2k$,
regardless of how its intermediate wires are shared.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercise 5.2, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The lower bound is an additional consequence for the pure NAND basis, not part of the exercise. -/
public theorem Circuit.size_ge_of_nandWordEquality {k : ℕ} (c : Circuit NandBasis (k + k) 1)
    (hc : c.Computes nandSem (single fun x => decide (x ∘ Fin.castAdd k = x ∘ Fin.natAdd k))) :
    2 * k ≤ c.size := by
  let z : Fin (k + k) → Bool := fun _ => false
  have hz : c.eval nandSem z 0 = true := by rw [hc]; simp [single, z, Function.comp_def]
  obtain ⟨j, hj⟩ : ∃ j, c.outputs 0 = .gate j := by
    cases h : c.outputs 0 with
    | gate j => exact ⟨j, rfl⟩
    | input i => simp [Circuit.eval, h, z] at hz
  obtain ⟨s, hs, cert⟩ := program_zero_certificate c.program
  have hall (u : Fin (k + k)) : u ∈ s := by
    by_contra hn
    let x := fun i : Fin (k + k) => decide (i = u)
    have stable := cert x (fun i hi => by
      have hne : i ≠ u := fun e => hn (e ▸ hi)
      simp [x, hne])
    have hx : c.eval nandSem x 0 = true := by
      rw [← hz]
      simpa only [Circuit.eval, Function.comp_apply, hj, Program.trace, Wire.elim_gate] using
        congrFun stable j
    rw [hc] at hx
    have hequal : x ∘ Fin.castAdd k = x ∘ Fin.natAdd k := of_decide_eq_true hx
    have sep (i : Fin k) : i.castAdd k ≠ Fin.natAdd k i := by
      intro eq
      have hv := congrArg Fin.val eq
      simp at hv
      omega
    revert hequal
    refine Fin.addCases (motive := fun u =>
      ((fun i => decide (Fin.castAdd k i = u)) = (fun i => decide (Fin.natAdd k i = u))) → False)
      (fun i e => ?_) (fun i e => ?_) u
    · exact (sep i).symm (by simpa using congrFun e i)
    · exact sep i (by simpa using congrFun e i)
  rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_fin] at hs
  omega

private theorem noSource {g : ℕ} (p : Program NandBasis 0 g) (w : Wire 0 g) : False := by
  induction p with
  | empty => cases w with | input i => exact i.elim0 | gate j => exact j.elim0
  | gate p l ih => exact ih (l.wires 0)

/-- **No output wire exists at width zero in the pure NAND model.** With no external wires,
a first NAND gate cannot obtain its two arguments. Thus no one-output circuit exists, even
though equality of two empty words is true.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Exercises 5.2–5.3, p. 211, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This boundary follows from the convention excluding free constant wires. -/
public theorem Circuit.no_nullary_nand_output : ¬ Nonempty (Circuit NandBasis 0 1) :=
  fun ⟨c⟩ => noSource c.program (c.outputs 0)

end Cslib.Circuits
