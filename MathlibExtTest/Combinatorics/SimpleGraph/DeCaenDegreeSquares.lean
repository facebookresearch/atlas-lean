/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DeCaenDegreeSquares

namespace DeCaenDegreeSquaresTest
open SimpleGraph SimpleGraph.DeCaen

-- The star and its complement have different degree-square sums but the same zero slack.
example : squares (starGraph (0 : Fin 5)) = 20 ∧ squares (starGraph (0 : Fin 5))ᶜ = 36 := by
  decide +kernel
example : defect (starGraph (0 : Fin 5)) = 0 ∧ defect (starGraph (0 : Fin 5))ᶜ = 0 := by
  decide +kernel
example : defect (⊥ : SimpleGraph (Fin 5)) = 0 ∧ defect (⊤ : SimpleGraph (Fin 5)) = 0 := by
  decide +kernel

-- A four-cycle and two independent edges: the degree sequences are (2,2,2,2)
-- and (1,1,1,1). The four-label obstruction compares opposite with consecutive pairs.
private def cycle : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun i j => j = i + 1)
private instance : DecidableRel cycle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
example : squares cycle = 16 ∧ defect cycle = 8 ∧ squares cycleᶜ = 4 ∧ defect cycleᶜ = 8 := by
  decide +kernel
example : ¬ Extremal cycle := by
  intro h
  have := (equality_iff cycle (by decide)).mpr h
  exact (by decide +kernel : defect cycle ≠ 0) this
example : ¬ FourPoint cycle := by
  intro h
  have bad := h 0 1 2 3 (by decide)
  revert bad
  decide +kernel
example : residual (fun a b => if cycle.Adj a b then 1 else 0) 0 1 = 2 ∧
    residual (fun a b => if cycle.Adj a b then 1 else 0) 0 2 = -4 := by decide +kernel

-- For order two the multiplier of the residual vanishes, but both graphs attain the bound.
example (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] : defect G = 0 := by
  apply (equality_iff_four G (by decide)).mpr
  intro a b c d hd
  have h : 4 ≤ Fintype.card (Fin 2) := hd.length_le_card
  exact (by decide : ¬ 4 ≤ Fintype.card (Fin 2)) h |>.elim

-- For m = 0 on four vertices the change in the degree-square sum under complementation
-- is +36, not -36: all four complement degrees are three.
example : (squares (⊥ : SimpleGraph (Fin 4)) : ℤ) = 0 ∧
    (squares (⊥ : SimpleGraph (Fin 4))ᶜ : ℤ) - (squares (⊥ : SimpleGraph (Fin 4)) : ℤ) = 36 := by
  decide +kernel

end DeCaenDegreeSquaresTest
