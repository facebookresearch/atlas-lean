/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Simulation

/-!
# NAND simulation of Boolean circuits

Inputs, fan-out, and the choice of output wires cost no gates.

`Boolean.constantFreeSignature` restricts the usual De Morgan basis to its positive-arity
operations, and `Boolean.constantFreeInterpretation` is their original Boolean evaluation.
`nandSignature` has one binary operation; `nandInterpretation` evaluates it as NAND.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 web draft, §6.1, p. 102, paragraph following
Definition 6.1, <https://theory.cs.princeton.edu/complexity/book.pdf>. The authors state
universality of AND, OR and NOT for Boolean maps. The constant-free NAND simulation and its gate
bound are proved here.
-/

@[expose] public section

namespace Cslib.Circuits

abbrev nandSignature : Signature := ⟨Unit, fun _ => 2⟩

abbrev nandInterpretation : Interpretation nandSignature Bool := fun _ x => !(x 0 && x 1)

abbrev Boolean.constantFreeSignature : Signature where
  Op := {op : Boolean.Op // 0 < Boolean.signature.Arity op}
  Arity op := Boolean.signature.Arity op.1

abbrev Boolean.constantFreeInterpretation : Interpretation Boolean.constantFreeSignature Bool :=
  fun op => Boolean.interpretation op.1

private def nandLine {n g : ℕ} (a b : Wire n g) : Line nandSignature n g :=
  ⟨(), fun i => if i = 0 then a else b⟩

private theorem exists_nand_not_and_or :
    (∃ c : Circuit nandSignature 1 1, c.Computes nandInterpretation (single fun x => !x 0) ∧
      c.size = 1) ∧
    (∃ c : Circuit nandSignature 2 1, c.Computes nandInterpretation (single fun x => x 0 && x 1) ∧
      c.size = 2) ∧
    (∃ c : Circuit nandSignature 2 1, c.Computes nandInterpretation (single fun x => x 0 || x 1) ∧
      c.size = 3) := by
  constructor
  · refine ⟨⟨.gate .empty (nandLine (.input 0) (.input 0)), fun _ => .gate 0⟩, ?_, rfl⟩
    intro x
    funext j
    change (!(x 0 && x 0)) = !x 0
    simp
  constructor
  · let p : Program nandSignature 2 1 := .gate .empty (nandLine (.input 0) (.input 1))
    refine ⟨⟨p.gate (nandLine (.gate 0) (.gate 0)), fun _ => .gate 1⟩, ?_, rfl⟩
    intro x
    funext j
    change (!((!(x 0 && x 1)) && (!(x 0 && x 1)))) = (x 0 && x 1)
    simp
  · let p : Program nandSignature 2 1 := .gate .empty (nandLine (.input 0) (.input 0))
    let q := p.gate (nandLine (.input 1) (.input 1))
    refine ⟨⟨q.gate (nandLine (.gate 0) (.gate 1)), fun _ => .gate 2⟩, ?_, rfl⟩
    intro x
    funext j
    change (!((!(x 0 && x 0)) && (!(x 1 && x 1)))) = (x 0 || x 1)
    simp

private theorem exists_nand_simulation_le {n m : ℕ}
    (c : Circuit Boolean.constantFreeSignature n m) :
    ∃ d : Circuit nandSignature n m,
      d.eval nandInterpretation = c.eval Boolean.constantFreeInterpretation ∧
      d.size ≤ 3 * c.size := by
  apply c.exists_simulation_le
  obtain ⟨⟨cn, hn, sn⟩, ⟨ca, ha, sa⟩, co, ho, so⟩ := exists_nand_not_and_or
  rintro ⟨op, h⟩
  cases op with
  | const b => exact False.elim (Nat.not_lt_zero _ h)
  | not => exact ⟨cn, hn, sn.le.trans (by decide : 1 ≤ 3)⟩
  | and => exact ⟨ca, ha, sa.le.trans (by decide : 2 ≤ 3)⟩
  | or => exact ⟨co, ho, so.le⟩

-- Split on the first remaining variable. Keeping the ambient input set fixed lets the
-- constant leaves use a real input even when there are no variables left to inspect.
private theorem exists_constantFree_synthesis {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n)
    (f : (Fin k → Bool) → Bool) :
    ∃ cost, Synthesis Boolean.constantFreeInterpretation (inputs n) {fun x => f (x ∘ v)} cost := by
  have proj (i : Fin n) : Synthesis Boolean.constantFreeInterpretation (inputs n)
      {fun x => x i} 0 := Synthesis.of_mem ⟨i, rfl⟩
  induction k with
  | zero =>
    have heq (x : Fin n → Bool) : x ∘ v = Fin.elim0 := Subsingleton.elim _ _
    simp only [heq]
    have hx := proj ⟨0, hn⟩
    have hnx := hx.unary ⟨.not, by decide⟩
    cases f Fin.elim0 with
    | false =>
      refine ⟨2, ?_⟩
      simpa [Boolean.constantFreeInterpretation, Boolean.interpretation] using
        hx.binary hnx ⟨.and, by decide⟩
    | true =>
      refine ⟨2, ?_⟩
      simpa [Boolean.constantFreeInterpretation, Boolean.interpretation] using
        hx.binary hnx ⟨.or, by decide⟩
  | succ k ih =>
    obtain ⟨a, hf⟩ := ih (v ∘ Fin.succ) (fun y => f (Fin.cons false y))
    obtain ⟨b, ht⟩ := ih (v ∘ Fin.succ) (fun y => f (Fin.cons true y))
    have hx := proj (v 0)
    have lo := (hx.unary ⟨.not, by decide⟩).binary hf ⟨.and, by decide⟩
    have hi := hx.binary ht ⟨.and, by decide⟩
    refine ⟨(1 + a + 1) + (0 + b + 1) + 1, ?_⟩
    convert lo.binary hi ⟨.or, by decide⟩ using 2
    funext x
    have heq := Fin.cons_self_tail (x ∘ v)
    change Fin.cons (x (v 0)) (x ∘ v ∘ Fin.succ) = x ∘ v at heq
    cases hb : x (v 0) <;> rw [hb] at heq <;>
      simp [Boolean.constantFreeInterpretation, Boolean.interpretation, heq]

private theorem exists_nand_computes_of_pos {n m : ℕ} (hn : 0 < n)
    (f : (Fin n → Bool) → Fin m → Bool) :
    ∃ c : Circuit nandSignature n m, c.Computes nandInterpretation f := by
  choose cost h using fun j : Fin m => exists_constantFree_synthesis hn id (fun x => f x j)
  obtain ⟨c, hc, -⟩ := (Synthesis.family _ cost h).exists_circuit_outputs
  obtain ⟨d, hd, -⟩ := exists_nand_simulation_le c
  exact ⟨d, fun x => (congrFun hd x).trans (hc x)⟩

/-- **NAND universality.** Binary NAND realizes NOT, AND and OR using one, two and three
NAND gates, respectively. Every circuit of $s$ such NOT, AND and OR gates has a NAND
circuit with the same input-output map and at most $3s$ gates. Every Boolean map with at
least one input bit and finitely many output bits is computed by a NAND circuit. Wires,
fan-out and output selections are free; there are no primitive constant gates.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 web draft, §6.1, p. 102, paragraph following
Definition 6.1, <https://theory.cs.princeton.edu/complexity/book.pdf>. The authors state
universality of AND, OR and NOT for Boolean maps. The one-, two- and three-gate NAND
simulations, their size bound and the empty-output case are proved here. -/
theorem nand_universality :
    ((∃ c : Circuit nandSignature 1 1, c.Computes nandInterpretation (single fun x => !x 0) ∧
        c.size = 1) ∧
      (∃ c : Circuit nandSignature 2 1, c.Computes nandInterpretation (single fun x => x 0 && x 1) ∧
        c.size = 2) ∧
      (∃ c : Circuit nandSignature 2 1, c.Computes nandInterpretation (single fun x => x 0 || x 1) ∧
        c.size = 3)) ∧
    (∀ {n m : ℕ} (c : Circuit Boolean.constantFreeSignature n m), ∃ d : Circuit nandSignature n m,
      d.eval nandInterpretation = c.eval Boolean.constantFreeInterpretation ∧ d.size ≤ 3 * c.size) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ f : (Fin n → Bool) → Fin m → Bool,
      ∃ c : Circuit nandSignature n m, c.Computes nandInterpretation f :=
  ⟨exists_nand_not_and_or, fun c => exists_nand_simulation_le c,
    fun hn f => exists_nand_computes_of_pos hn f⟩

end Cslib.Circuits
