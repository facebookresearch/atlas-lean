/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.FrobeniusSchurIndicator

/-! # Tests for the Frobenius–Schur indicator -/

namespace Representation

section Characterizations

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

example : ρ.frobeniusSchurIndicator = 0 ↔ ¬ Nonempty (Equiv ρ ρ.dual) := by
  simpa only [IsComplexType] using frobeniusSchurIndicator_eq_zero_iff ρ

example : ρ.frobeniusSchurIndicator = 1 ↔
    ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = e y x := by
  simpa only [IsRealType] using frobeniusSchurIndicator_eq_one_iff ρ

example : ρ.frobeniusSchurIndicator = -1 ↔
    ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = -(e y x) := by
  simpa only [IsQuaternionicType] using frobeniusSchurIndicator_eq_neg_one_iff ρ

end Characterizations

private def multiplicationForm : LinearMap.BilinForm ℂ ℂ where
  toFun z :=
    { toFun := fun w => w * z
      map_add' := fun x y => add_mul x y z
      map_smul' := fun a w => mul_assoc a w z }
  map_add' x y := LinearMap.ext fun w => mul_add w x y
  map_smul' a x := LinearMap.ext fun w => by
    change w * (a * x) = a * (w * x)
    rw [← mul_assoc, mul_comm w a, mul_assoc]

-- Multiplication on `ℂ` is a symmetric invariant pairing; evaluation at `1`
-- identifies its adjoint with an isomorphism onto the dual.
private theorem trivial_isRealType (G : Type*) [Group G] : (trivial ℂ G ℂ).IsRealType := by
  let ρ := trivial ℂ G ℂ
  have hi : IsIntertwiningMap ρ ρ.dual multiplicationForm :=
    (ρ.isIntertwiningMap_dual_iff_invariant multiplicationForm).mpr fun g x y => by
      simp only [ρ, trivial_apply]
  let f := multiplicationForm.intertwiningMap_of_isIntertwiningMap ρ ρ.dual hi.isIntertwining
  have hf (z w : ℂ) : f z w = w * z := by
    simpa only [f, LinearMap.toIntertwiningMap] using
      (show multiplicationForm z w = w * z from rfl)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      simpa only [hf, one_mul] using congrArg (fun l : Module.Dual ℂ ℂ => l 1) hxy
    · intro l
      refine ⟨l 1, LinearMap.ext fun w => ?_⟩
      rw [hf]
      calc
        w * l 1 = w • l 1 := rfl
        _ = l (w • (1 : ℂ)) := (map_smul l w 1).symm
        _ = l w := by simp [smul_eq_mul]
  refine ⟨f.ofBijective hbij, fun x y => ?_⟩
  simpa only [IntertwiningMap.coe_ofBijective, hf] using mul_comm y x

example (G : Type*) [Group G] [Finite G] [IsIrreducible (trivial ℂ G ℂ)] :
    (trivial ℂ G ℂ).frobeniusSchurIndicator = 1 :=
  (frobeniusSchurIndicator_eq_one_iff _).mpr (trivial_isRealType G)

example (G : Type*) [Group G] [Finite G] [IsIrreducible (trivial ℂ G ℂ)] :
    (trivial ℂ G ℂ).frobeniusSchurIndicator ≠ -1 := by
  rw [(frobeniusSchurIndicator_eq_one_iff _).mpr (trivial_isRealType G)]
  decide

end Representation
