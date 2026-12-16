/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.MaxSAT.Johnson
import Mathlib.Tactic.NormNum

/-! # Tests for Johnson's conditional-expectation algorithm -/

namespace Cslib.Algorithms.SAT.MaxSAT.Johnson

private def positive : Finset (Lit 1) := {(0, true)}
private def negative : Finset (Lit 1) := {(0, false)}
private def tautology : Finset (Lit 1) := {(0, false), (0, true)}

-- A one-variable tautology must not be scored as two independent literals.
example : clausePotential tautology (fun _ => none) = 1 := by decide +kernel
example : clausePotential positive (fun _ => none) = 1 / 2 := by decide +kernel
example : clausePotential (∅ : Finset (Lit 0)) (fun _ => none) = 0 := by decide +kernel

-- The factor counts misses rather than hits, at both fixed values and at the fair bit.
example : factor positive (fun _ => some true) 0 = 0 ∧
    factor positive (fun _ => some false) 0 = 1 ∧
    factor positive (fun _ => none) 0 = 1 / 2 := by decide +kernel

-- Decide both ways, and favor true on a tie. Multiplicity can break the tie.
example : assign [positive] 0 = true := by decide +kernel
example : assign [negative] 0 = false := by decide +kernel
example : assign [positive, negative] 0 = true := by decide +kernel
example : assign [positive, negative, negative] 0 = false := by decide +kernel
example : satCount [positive, negative, negative] (assign [positive, negative, negative]) = 2 :=
  by decide +kernel

-- Fixed bits are not reconsidered, and an already assigned position uses no evaluations.
example : (step [positive] (fun _ => some false) 0).1 0 = some false ∧
    (step [positive] (fun _ => some false) 0).2 = 0 := by decide +kernel
example : (sweep [positive] [0, 0] (fun _ => none)).2 = 2 := by decide +kernel
example : (sweep ([] : Formula 0) (List.finRange 0) (fun _ => none)).2 = 0 := by decide +kernel

private def both : Finset (Lit 2) := {(0, true), (1, true)}

example : clausePotential both (fun _ => none) = 3 / 4 := by decide +kernel
example : clausePotential both (setBit (fun _ => none) 0 false) = 1 / 2 := by decide +kernel
example : clausePotential both (setBit (fun _ => none) 0 true) = 1 := by decide +kernel

-- Setting variable 0 to false satisfies the clause immediately. The resulting tie sets
-- variable 1 to true. Reversing the order would instead give the bits true, false.
private def twoNegative : Finset (Lit 2) := {(0, false), (1, false)}

example : assign [twoNegative] 0 = false ∧ assign [twoNegative] 1 = true := by decide +kernel

-- Every three-bit assignment falsifies exactly one clause of the eight sign patterns.
private def e3 : Formula 3 :=
  [[(0, false), (1, false), (2, false)].toFinset,
   [(0, false), (1, false), (2, true)].toFinset,
   [(0, false), (1, true), (2, false)].toFinset,
   [(0, false), (1, true), (2, true)].toFinset,
   [(0, true), (1, false), (2, false)].toFinset,
   [(0, true), (1, false), (2, true)].toFinset,
   [(0, true), (1, true), (2, false)].toFinset,
   [(0, true), (1, true), (2, true)].toFinset]

example : satCount e3 (assign e3) = 7 := by decide +kernel
example : (sweep e3 (List.finRange 3) (fun _ => none)).2 = 6 := by decide +kernel

example (x : Fin 3 → Bool) : (7 / 8 : ℚ) * satCount e3 x ≤ satCount e3 (assign e3) := by
  have hw : ∀ C ∈ e3, 3 ≤ C.card := by decide +kernel
  have hcoeff : 1 - (1 / 2 : ℚ) ^ 3 = 7 / 8 := by decide +kernel
  simpa only [hcoeff] using assign_approximation e3 3 hw x

end Cslib.Algorithms.SAT.MaxSAT.Johnson
