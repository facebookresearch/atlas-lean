/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Packaging the canonical turning-cost tuple on stacks

The three field stacks receive the raw encodings of the vertex count, edge list and cost list.
Emit their frames in input order, add the fixed zero-budget tail, and reverse the accumulator
once. The resulting word is the canonical encoding of the full instance, not an alternate
stream format.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Turing Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The last two fields of the tuple encode the budget `0 / 1`. -/
def budgetTail : List Bool := delimit (bitEncode (0 : ℕ)) ++ bitEncode (1 : ℕ)

/-- The bytes of a turning-cost instance, given the raw encodings of its first three fields. -/
def tupleWord (v e c : List Bool) : List Bool :=
  delimit v ++ delimit e ++ delimit c ++ budgetTail

/-- The tuple emitter uses exactly the target decider's encoding. -/
theorem bitEncode_turningCostTuple (n : ℕ) (es : List (ℕ × ℕ))
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    bitEncode ((n, es, cs, 0, 1) : TurningCostInstance) =
      tupleWord (bitEncode n) (bitEncode es) (bitEncode cs) := by
  change delimit (bitEncode n) ++ (delimit (bitEncode es) ++
    (delimit (bitEncode cs) ++ budgetTail)) = _
  simp only [tupleWord, List.append_assoc]

/-- Assemble the three raw fields on stacks 0–2, using stack 3 as the reverse accumulator and
stack 4 as the output. The five positions must name distinct stacks. -/
noncomputable def assembleTuple (l : Fin 5 ↪ K) : Program K Unit :=
  bind (frame (l 0) (l 3)) fun _ =>
    bind (frame (l 1) (l 3)) fun _ =>
      bind (frame (l 2) (l 3)) fun _ =>
        bind (pushWord (l 3) budgetTail.reverse) fun _ => move (l 3) (l 4)

/-- The assembled canonical tuple is written by actual machine steps, with a bound linear
in the size of the already-produced fields and the fixed budget tail. -/
theorem assembleTuple_run (l : Fin 5 ↪ K) (S : Store K) (ha : S (l 3) = [])
    (ho : S (l 4) = []) :
    ∃ T, Works (assembleTuple l)
        (3 * ((S (l 0)).length + (S (l 1)).length + (S (l 2)).length) + budgetTail.length + 8)
        S (some ((), T)) ∧
      T (l 4) = tupleWord (S (l 0)) (S (l 1)) (S (l 2)) := by
  let v := S (l 0)
  let e := S (l 1)
  let c := S (l 2)
  let s₁ := setTwo S (l 0) (l 3) [] ((delimit v).reverse ++ S (l 3))
  let s₂ := setTwo s₁ (l 1) (l 3) [] ((delimit (s₁ (l 1))).reverse ++ s₁ (l 3))
  let s₃ := setTwo s₂ (l 2) (l 3) [] ((delimit (s₂ (l 2))).reverse ++ s₂ (l 3))
  let s₄ := update s₃ (l 3) (budgetTail.reverse ++ s₃ (l 3))
  let T := setTwo s₄ (l 3) (l 4) [] ((s₄ (l 3)).reverse ++ s₄ (l 4))
  have d {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have d03 : l 0 ≠ l 3 := d (by decide)
  have d13 : l 1 ≠ l 3 := d (by decide)
  have d23 : l 2 ≠ l 3 := d (by decide)
  have d34 : l 3 ≠ l 4 := d (by decide)
  have he : s₁ (l 1) = e := by
    simp [s₁, setTwo, e, d (show (1 : Fin 5) ≠ 3 by decide), d (show (1 : Fin 5) ≠ 0 by decide)]
  have hc : s₂ (l 2) = c := by
    simp [s₂, s₁, setTwo, c, d (show (2 : Fin 5) ≠ 3 by decide),
      d (show (2 : Fin 5) ≠ 1 by decide), d (show (2 : Fin 5) ≠ 0 by decide)]
  have ht₄ : s₄ (l 4) = [] := by
    simp [s₄, s₃, s₂, s₁, setTwo, ho, d34.symm, d (show (4 : Fin 5) ≠ 2 by decide),
      d (show (4 : Fin 5) ≠ 1 by decide), d (show (4 : Fin 5) ≠ 0 by decide)]
  have hrev : s₄ (l 3) = (tupleWord v e c).reverse := by
    simp only [s₄, update_self, s₃, setTwo, ← hc, s₂, ← he, s₁, ha, List.append_nil,
      tupleWord, List.reverse_append, List.append_assoc]
  have hr₀ := frame_run (l 0) (l 3) d03 S
  have hr₁ := frame_run (l 1) (l 3) d13 s₁
  have hr₂ := frame_run (l 2) (l 3) d23 s₂
  have hr₃ := pushWord_run (l 3) budgetTail.reverse s₃
  have hr₄ := move_run (l 3) (l 4) d34 s₄
  refine ⟨T, ?_, ?_⟩
  · unfold assembleTuple
    refine (bind_some hr₀ (bind_some hr₁ (bind_some hr₂ (bind_some hr₃ hr₄)))).mono ?_
    rw [he, hc, hrev, List.length_reverse]
    simp only [tupleWord, List.length_append, length_delimit]
    dsimp only [v, e, c]
    omega
  · simp [T, setTwo, hrev, ht₄, v, e, c]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
