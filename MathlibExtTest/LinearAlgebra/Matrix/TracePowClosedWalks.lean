/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for closed walks and traces of matrix powers

Two counts of cyclic words are computed directly and through the trace of a matrix power: the
proper colourings of a triangle with three colours ($6$, the trace of $(J - I)^3$ for the
all-ones matrix $J$ of size $3$), and the binary cyclic words of length $5$ with no two
cyclically adjacent zeros ($11$, the Lucas number $L_5$, the trace of the fifth power of the
Fibonacci matrix).
-/

open Finset Matrix

-- The zero-one matrix of `≠` on three colours.
private def neMatrix : Matrix (Fin 3) (Fin 3) ℕ := of fun a b => if a ≠ b then 1 else 0

-- Proper colourings of a triangle with three colours, counted directly and by the trace.
example : #{f : Fin 3 → Fin 3 | ∀ j : Fin 3, f j ≠ f (j + 1)} = 6 := by decide

example : (neMatrix ^ 3).trace = 6 := by decide

example : #{f : Fin 3 → Fin 3 | ∀ j : Fin 3, f j ≠ f (j + 1)} = (neMatrix ^ 3).trace :=
  card_cyclic_rel_eq_trace_pow (fun a b : Fin 3 => a ≠ b) 3

-- The zero-one matrix of "not both zero" on `Fin 2`: the Fibonacci matrix.
private def fibMatrix : Matrix (Fin 2) (Fin 2) ℕ := of fun a b => if a = 1 ∨ b = 1 then 1 else 0

example : fibMatrix = !![0, 1; 1, 1] := by decide

-- Binary cyclic words of length `5` with no two cyclically adjacent zeros: the Lucas number `11`.
example : #{f : Fin 5 → Fin 2 | ∀ j : Fin 5, f j = 1 ∨ f (j + 1) = 1} = 11 := by decide

example : (fibMatrix ^ 5).trace = 11 := by decide

example : #{f : Fin 5 → Fin 2 | ∀ j : Fin 5, f j = 1 ∨ f (j + 1) = 1} = (fibMatrix ^ 5).trace :=
  card_cyclic_rel_eq_trace_pow (fun a b : Fin 2 => a = 1 ∨ b = 1) 5

-- For a cycle of length one the closed walks are the loops, and the sum is the trace itself.
example (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (A ^ 1).trace = ∑ f : Fin 1 → Fin 2, ∏ j : Fin 1, A (f j) (f (j + 1)) :=
  trace_pow_eq_sum_prod_cyclic A 1

-- The entries of a square as sums over one intermediate vertex.
example (A : Matrix (Fin 2) (Fin 2) ℤ) (a b : Fin 2) :
    (A ^ 2) a b = ∑ f : Fin 1 → Fin 2, ∏ i : Fin 2,
      A (Fin.cons (α := fun _ => Fin 2) a f i) (Fin.snoc (α := fun _ => Fin 2) f b i) :=
  pow_succ_apply_eq_sum_prod_cons_snoc A 1 a b

-- With two colours, the relation `≠` has two cyclic words of length `2` and none of length `3`
-- (an odd cycle has no proper two-colouring): the traces of the square and the cube of the
-- zero-one matrix of `≠` on `Fin 2`, computed through the lemma.
example : #{f : Fin 3 → Fin 2 | ∀ j : Fin 3, f j ≠ f (j + 1)} = 0 := by
  rw [card_cyclic_rel_eq_trace_pow (fun a b : Fin 2 => a ≠ b) 3]
  decide

example : #{f : Fin 2 → Fin 2 | ∀ j : Fin 2, f j ≠ f (j + 1)} = 2 := by
  rw [card_cyclic_rel_eq_trace_pow (fun a b : Fin 2 => a ≠ b) 2]
  decide
