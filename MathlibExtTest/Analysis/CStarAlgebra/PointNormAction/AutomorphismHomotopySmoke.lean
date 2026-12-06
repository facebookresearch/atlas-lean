/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.PointNormAction.AutomorphismHomotopy
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Tactic.NormNum

noncomputable section
open scoped CStarAlgebra

namespace MathlibExtTest.AutomorphismHomotopy

private abbrev Pair := ℂ × ℂ
private def swap : Pair ≃⋆ₐ[ℂ] Pair :=
  { (RingEquiv.prodComm : Pair ≃+* Pair) with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }
private def sample : Pair := (Complex.I, 2)
private def swapPath : AutomorphismHomotopy swap swap := AutomorphismHomotopy.refl swap

-- The constant path contains a genuinely nonidentity automorphism.
example : swapPath.aut 0 sample = (2, Complex.I) ∧ swapPath.aut 0 sample ≠ sample := by
  constructor
  · rfl
  · intro h
    have hz : Complex.I.im = (2 : ℂ).im := congrArg (fun p : Pair => p.2.im) h
    norm_num at hz

example : swapPath.symm.aut 0 sample = (2, Complex.I) ∧
    swapPath.symm.aut 1 sample = (2, Complex.I) := by
  constructor
  · rw [AutomorphismHomotopy.aut_zero]
    rfl
  · rw [AutomorphismHomotopy.aut_one]
    rfl

example : (swapPath.trans swapPath).aut 0 sample = (2, Complex.I) ∧
    (swapPath.trans swapPath).aut 1 sample = (2, Complex.I) := by
  constructor
  · rw [AutomorphismHomotopy.trans_aut_zero]
    rfl
  · rw [AutomorphismHomotopy.trans_aut_one]
    rfl

example : swapPath.toHomotopyMap sample 0 = (2, Complex.I) ∧
    swapPath.toHomotopyMap sample 1 = (2, Complex.I) := by
  constructor <;> rfl

example (t : unitInterval) : (swapPath.compLeft swap).aut t sample = sample := by
  rw [AutomorphismHomotopy.compLeft_aut_apply]
  change swap (swap sample) = sample
  rfl

example {A : Type*} [NonUnitalCStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) :
    (AutomorphismHomotopy.refl α).toHomotopyMap 0 = 0 :=
  map_zero _

end MathlibExtTest.AutomorphismHomotopy
