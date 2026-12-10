/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandSizeBound
import Cslib.Computability.Circuit.Composition

open Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ v => !(v 0 && v 1)) : Interpretation Nand Bool)

-- Exercise 4.9(1): the upstream append construction gives both outputs in the specified
-- order, with exactly the sum of the original gate counts.
example {n : ℕ} {f g : (Fin n → Bool) → Bool} (c d : Circuit Nand n 1)
    (hc : c.Computes evalNand (single f)) (hd : d.Computes evalNand (single g)) :
    ∃ e : Circuit Nand n 2,
      e.Computes evalNand (fun x i => if i = 0 then f x else g x) ∧ e.size = c.size + d.size := by
  refine ⟨c.append d, ?_, Circuit.size_append ..⟩
  intro x
  rw [Circuit.eval_append, hc x, hd x]
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  obtain rfl := Subsingleton.elim j 0
  rfl

-- One positive constant, no larger than the exercise's 10, works for every truth table.
example : ∃ K : ℕ, 0 < K ∧ K ≤ 10 ∧ ∀ n m : ℕ, 0 < n → 0 < m →
    ∀ f : (Fin n → Bool) → Fin m → Bool, ∃ c : Circuit Nand n m,
      c.Computes evalNand f ∧ c.size ≤ K * m * 2 ^ n :=
  ⟨4, by decide, by decide, fun _ _ => exists_nand_circuit_size_le⟩

-- With no input and no nullary gate, even one designated output wire is impossible.
example {m : ℕ} (hm : 0 < m) : IsEmpty (Circuit Nand 0 m) := by
  have noWire {g : ℕ} (p : Program Nand 0 g) : Wire 0 g → False := by
    induction p with
    | empty => rintro (i | i) <;> exact i.elim0
    | gate _ line ih => exact fun _ => ih (line.wires 0)
  exact ⟨fun c => noWire c.program (c.outputs ⟨0, hm⟩)⟩
