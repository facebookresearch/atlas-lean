/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition

/-!
# Conditional composition of NAND circuits

The branch circuits share their data inputs. The last input is a separate selector bit;
input wires, fan-out and the designation of an output wire cost no gates.
-/

@[expose] public section

namespace Cslib.Circuits.Circuit

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))

variable {n : ℕ}

/-- **Conditional composition of two NAND circuits.** Two one-output circuits on the same $n$
inputs give a one-output circuit on $n+1$ inputs. Its last bit selects the first circuit at $0$
and the second at $1$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 4.4(2), printed p. 181, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise asks for overhead $+10$; the construction here uses $+4$. -/
def nandConditional (c d : Circuit Nand n 1) : Circuit Nand (n + 1) 1 :=
  let branches := (c.append d).mapInputs Fin.castSucc
  let selector : Circuit Nand (n + 1) 1 := wiring Nand (fun _ => Fin.last n)
  -- The three wires fed to the selector circuit are the two branch outputs and the last bit.
  let line {k : ℕ} (a b : Wire 3 k) : Line Nand 3 k := ⟨(), fun i => if i = 0 then a else b⟩
  let neg : Program Nand 3 1 := .gate .empty (line (.input 2) (.input 2))
  let low := neg.gate (line (.input 0) (.gate 0))
  let high := low.gate (line (.input 1) (.input 2))
  let mux : Circuit Nand 3 1 := ⟨high.gate (line (.gate 1) (.gate 2)), fun _ => .gate 3⟩
  mux.comp (branches.append selector)

/-- **Gate count of conditional composition.** For two one-output NAND circuits of sizes $s$
and $t$ on the same $n$ inputs, the conditional circuit has exactly $s+t+4$ gates.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 4.4(2), printed p. 181, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise asks for overhead $+10$; the overhead $+4$ is proved here. -/
@[simp] theorem size_nandConditional (c d : Circuit Nand n 1) :
    (c.nandConditional d).size = c.size + d.size + 4 := rfl

/-- **Value of conditional composition.** On any $n+1$ input bits, the conditional of two
one-output NAND circuits returns the first branch's value if the last bit is $0$, and the second
branch's value if it is $1$. Both branch values are taken on the first $n$ bits.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 4.4(2), printed p. 181, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise asks for overhead $+10$; the construction here uses $+4$. -/
theorem eval_nandConditional (c d : Circuit Nand n 1) (x : Fin (n + 1) → Bool) (i : Fin 1) :
    (c.nandConditional d).eval evalNand x i =
      if x (Fin.last n) then d.eval evalNand (x ∘ Fin.castSucc) 0
      else c.eval evalNand (x ∘ Fin.castSucc) 0 := by
  have mux (a b sel : Bool) : (!(!(a && !(sel && sel)) && !(b && sel))) =
      (if sel then b else a) := by cases sel <;> simp
  simp only [nandConditional, eval_comp, eval_append, eval_mapInputs, eval_wiring]
  exact mux _ _ _

/-- **Conditional NAND circuit size bound.** If $f$ and $g$ on $n$ bits have one-output NAND
circuits of sizes at most $s$ and $t$, a one-output NAND circuit of size at most $s+t+10$ on
$n+1$ bits returns $f$ of the first $n$ bits when the last bit is $0$ and $g$ of those bits
when it is $1$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 4.4(2), printed p. 181, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The exercise asks for overhead $+10$; the stronger overhead $+4$ is proved here. -/
theorem exists_nandConditional_le {s t : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : ∃ c : Circuit Nand n 1, c.Computes evalNand (single f) ∧ c.size ≤ s)
    (hg : ∃ d : Circuit Nand n 1, d.Computes evalNand (single g) ∧ d.size ≤ t) :
    ∃ e : Circuit Nand (n + 1) 1,
      e.Computes evalNand (single fun x =>
        if x (Fin.last n) then g (x ∘ Fin.castSucc) else f (x ∘ Fin.castSucc)) ∧
      e.size ≤ s + t + 10 := by
  obtain ⟨c, hc, hs⟩ := hf
  obtain ⟨d, hd, ht⟩ := hg
  refine ⟨c.nandConditional d, fun x => funext fun i => ?_, ?_⟩
  · rw [eval_nandConditional, hc _, hd _]
    rfl
  · rw [size_nandConditional]
    omega

end Cslib.Circuits.Circuit
