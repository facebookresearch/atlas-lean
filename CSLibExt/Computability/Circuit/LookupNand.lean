/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Synthesis
public import MathlibExt.Data.BitEncoding

/-!
# NAND circuits for table lookup

The first `2 ^ k` inputs are a table of bits. The last `k` inputs form a big-endian address:
its first bit chooses the lower or upper half of the table. A one-entry table needs no gates;
each internal node of the selection tree uses four binary NAND gates.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The lookup construction and its binary
NAND gate bound are proved here.
-/

@[expose] public section

namespace Cslib.Circuits

/-- **Table lookup.** In a list of $2^k+k$ input bits, the last $k$ bits give a binary
address, most significant bit first. The value at that address in the first $2^k$ bits is
the lookup result.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The big-endian table address and its
input layout are defined here. -/
def lookupBit (k : ℕ) (x : Fin (2 ^ k + k) → Bool) : Bool :=
  let bits := List.ofFn fun i : Fin k => x (Fin.natAdd (2 ^ k) i)
  let index := (Nat.bitsBEEquiv k).symm ⟨bits, List.length_ofFn⟩
  x (index.castAdd k)

private abbrev nand : Interpretation ⟨Unit, fun _ => 2⟩ Bool := fun _ v => !(v 0 && v 1)

/-- Select between two synthesized functions. Only the selector needs to be an available wire. -/
private theorem synthesis_cond {n a b : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {sel lo hi : (Fin n → Bool) → Bool} (hs : sel ∈ s)
    (hl : Synthesis nand s {lo} a) (hh : Synthesis nand s {hi} b) :
    Synthesis nand s {fun x => if sel x then hi x else lo x} (a + b + 4) := by
  have select := Synthesis.of_mem (I := nand) hs
  convert (hl.binary (select.unary ()) ()).binary (hh.binary select ()) () using 1
  · congr 1
    funext x
    change (if sel x then hi x else lo x) = !(!(lo x && !(sel x && sel x)) && !(hi x && sel x))
    cases sel x <;> simp
  · omega

/-- Build the selection tree for any assignment of data and address wires. Fixing the first
address bit gives two smaller tables on the same ambient inputs. -/
private theorem synthesis_selectWire {n k : ℕ} (addr : Fin k → Fin n)
    (wire : (Fin k → Bool) → Fin n) :
    Synthesis nand (inputs n) {fun x => x (wire (x ∘ addr))} (4 * (2 ^ k - 1)) := by
  induction k with
  | zero =>
    apply Synthesis.of_mem
    refine ⟨wire Fin.elim0, funext fun x => ?_⟩
    exact congrArg (fun a => x (wire a)) (Subsingleton.elim _ _)
  | succ k ih =>
    let branch (b : Bool) (tail : Fin k → Bool) := wire (Fin.cons b tail)
    have step := synthesis_cond (s := inputs n) (sel := fun x => x (addr 0)) ⟨addr 0, rfl⟩
      (ih (Fin.tail addr) (branch false)) (ih (Fin.tail addr) (branch true))
    have splitTable : (fun x => x (wire (x ∘ addr))) = fun x : Fin n → Bool =>
        if x (addr 0) then x (branch true (x ∘ Fin.tail addr))
        else x (branch false (x ∘ Fin.tail addr)) := by
      funext x
      have ht := (Fin.cons_self_tail (x ∘ addr)).symm
      cases h : x (addr 0) <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        apply congrArg (fun a => x (wire a)) <;>
        simpa only [Function.comp_apply, h, Fin.comp_tail] using ht
    rw [splitTable, pow_succ]
    convert step using 1
    have : 0 < 2 ^ k := pow_pos (by decide) _
    omega

/-- **Gate bound for a binary lookup tree.** A table of $2^k$ data bits indexed by $k$ address
bits can be read with at most $4(2^k-1)$ binary NAND gates. At $k=0$ this takes no gates.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The bound for the binary NAND selection
tree, including the zero-gate base case, is proved here. -/
theorem exists_lookupBit_nand_circuit_tree_bound (k : ℕ) :
    ∃ c : Circuit ⟨Unit, fun _ => 2⟩ (2 ^ k + k) 1,
      c.Computes (fun _ v => !(v 0 && v 1)) (single (lookupBit k)) ∧ c.size ≤ 4 * (2 ^ k - 1) := by
  let wire (a : Fin k → Bool) :=
    ((Nat.bitsBEEquiv k).symm ⟨List.ofFn a, List.length_ofFn⟩).castAdd k
  exact (synthesis_selectWire (Fin.natAdd (2 ^ k)) wire).exists_circuit

/-- **NAND circuit size of lookup.** Given $k>0$, lookup on $2^k$ data bits and $k$
address bits can be computed by a circuit of at most $4\cdot 2^k$ binary NAND gates.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The stated gate bound for positive
address widths is proved here. -/
theorem exists_lookupBit_nand_circuit (k : ℕ) (_hk : 0 < k) :
    ∃ c : Circuit ⟨Unit, fun _ => 2⟩ (2 ^ k + k) 1,
      c.Computes (fun _ v => !(v 0 && v 1)) (single (lookupBit k)) ∧ c.size ≤ 4 * 2 ^ k := by
  obtain ⟨c, hc, hsize⟩ := exists_lookupBit_nand_circuit_tree_bound k
  exact ⟨c, hc, by omega⟩

end Cslib.Circuits
