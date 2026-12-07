/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
# The module of epsilon coefficients at a prescribed tuple

At a fixed stage, the linearized word equations cut out a submodule over the ring
of scalar points at that stage. Transporting its operations back to the augmentation
fiber leaves the prescribed scalar coordinates fixed and acts on the epsilon parts.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

variable {R : CommRingObjCat (Type u)} {T : Type u} (k n : ℕ)

local notation "S" => (T ⟶ R.X)
local notation "L" => higherInfinitesimalsTuple R.X k n
local notation "Lε" => higherInfinitesimalsTuple (dualNumberObj R.X) k n
local notation "aug" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) :
    CommRingObjCat.mk (dualNumberObj R.X) ⟶ R)
local notation "word[" y "," b "," w "]" =>
  (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, y ≫ coord R.X k n (w l))

/-- The word linearization at `y`, linear over the commutative ring of scalar points
`T ⟶ R.X` with its native stagewise operations. Summation is over word positions. -/
@[expose]
def dualPrescribedWordLinearization (y : T ⟶ L) :
    (Fin n → S) →ₗ[S] ((Fin (k + 1) → Fin n) → S) where
  toFun b w := word[y,b,w]
  map_add' x z := by
    funext w
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r b := by
    funext w
    change (∑ j, (r * b (w j)) * ∏ l ∈ Finset.univ.erase j, y ≫ coord R.X k n (w l)) =
      r * word[y,b,w]
    simp only [mul_assoc, Finset.mul_sum]

/-- The original epsilon-coefficient comparison lands in the kernel of the word
linearization. Via this equivalence the kernel operations add or scale only epsilon
coefficients, then use the original lift with scalar coordinates fixed at `y`.
The zero is the tuple with those scalar coordinates and zero epsilon part. -/
def dualPrescribedFiberKernelEquiv (y : T ⟶ L) :
    {x : T ⟶ Lε // x ≫ map k n aug = y} ≃ (dualPrescribedWordLinearization k n y).ker :=
  (dualPrescribedFiberEquiv k n y).trans (Equiv.subtypeEquivRight fun b ↦ by
    rw [LinearMap.mem_ker]
    exact ⟨fun h ↦ funext h, fun h w ↦ congrFun h w⟩)

end CategoryTheory.higherInfinitesimalsTuple
