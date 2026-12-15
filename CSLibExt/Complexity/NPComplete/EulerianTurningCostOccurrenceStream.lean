/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLabelOccurrence

/-!
# Traversing literals while accumulating the earlier-name word

Each literal produces a two-field unary endpoint word. The encountered list is stored in reverse
encounter order, so inserting the current raw name prepends one frame. Counting matches is
independent of that reversal. The read-only name and size tables are the same at every visit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Slot 1 is the payload, slots 4–6 are the two tables and the encountered list. -/
def labelStreamIndices : Fin 24 ↪ Fin 27 where
  toFun i := match i.val with
    | 0 => 1
    | 1 => 7
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | _ => ⟨i.val + 3, by have := i.isLt; omega⟩
  inj' := by decide

/-- One logical visit to a literal. The lookup data in the complete graph satisfies the in-range
condition, so this semantic use of `getD 0` does not change its size. -/
def labeledLiteralWord (keys before : List (List Bool)) (sizes : List ℕ) (lit : ℕ × Bool) :
    List Bool :=
  let k := keys.idxOf (encodeNat lit.1)
  occurrenceWord (3 * (sizes.take k).sum) (sizes[k]?.getD 0)
    (numWordMatches (encodeNat lit.1) before) lit.2

/-- The ordered endpoint word for a sequence of literals. -/
def labeledStreamWord (keys : List (List Bool)) (sizes : List ℕ) :
    List (List Bool) → List (ℕ × Bool) → List Bool
  | _, [] => []
  | before, lit :: ls => labeledLiteralWord keys before sizes lit ++
      labeledStreamWord keys sizes (encodeNat lit.1 :: before) ls

/-- Use the framed-loop code, with a single nonlocal mutation: the earlier-name accumulator. -/
noncomputable def labelLiteralStream (l : Fin 27 ↪ K) : Program K Unit :=
  mapFrames ((Fin.castLEEmb (by decide : 4 ≤ 27)).trans l)
    (labelOccurrence (labelStreamIndices.trans l))

/-- The accumulated earlier-name word after visiting a complete literal list. -/
def visitedNameWord (before : List (List Bool)) (ls : List (ℕ × Bool)) : List Bool :=
  (((ls.map fun lit => encodeNat lit.1).reverse) ++ before).flatMap delimit

/-- The exact literal-stream scan bound per visit, before the outer iteration count. -/
def labelLiteralStepBound (N M : ℕ) : ℕ := labelOccurrenceBound N M + 33 * N + 16 * M + 28

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
