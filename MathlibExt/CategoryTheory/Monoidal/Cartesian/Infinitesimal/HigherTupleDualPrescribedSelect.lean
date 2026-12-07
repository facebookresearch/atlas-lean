/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
# Coordinate restriction of prescribed dual-number fibers

The scalar tuple and its dual lift use the same selector. A linearized word on the
selected labels tests the original word obtained by composing with that selector:
the positions, including those bearing a repeated label, stay distinct.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

variable {R : CommRingObjCat (Type u)} {T : Type u} (k n m : ℕ)
  (y : T ⟶ higherInfinitesimalsTuple R.X k n) (labels : Fin m → Fin n)

local notation "E" => dualNumberObj (CommRingObjCat.X R)
local notation "aug" => (CommRingObjCat.Hom.mk (dualNumberObj.fstHom R.X) : CommRingObjCat.mk E ⟶ R)
local notation "L[" X "," r "]" => higherInfinitesimalsTuple X k r
local notation "word[" r "," z "," b "," w "]" =>
  (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, z ≫ coord R.X k r (w l))

/-- The native coordinate selectors induce a map between the original augmentation fibers.
In the prescribed-fiber equivalences it is precomposition on epsilon directions, in both
orientations of the comparison. Admissibility is transported by composing all word labels
with the selector without erasing or identifying any positions. -/
theorem dualPrescribedFiberEquiv_select :
    let z := y ≫ select R.X k labels
    let here := dualPrescribedFiberEquiv k n y
    let there := dualPrescribedFiberEquiv k m z
    let onFiber (x : {x : T ⟶ L[E,n] // x ≫ map k n aug = y}) :
        {x : T ⟶ L[E,m] // x ≫ map k m aug = z} :=
      ⟨x.val ≫ select E k labels, by
        rw [Category.assoc, ← map_select k n aug labels, ← Category.assoc, x.property]⟩
    let onDirection (b : {b : Fin n → (T ⟶ R.X) //
        ∀ w : Fin (k + 1) → Fin n, word[n,y,b,w] = 0}) :
        {b : Fin m → (T ⟶ R.X) // ∀ w : Fin (k + 1) → Fin m, word[m,z,b,w] = 0} :=
      ⟨b.val ∘ labels, fun w ↦ by
        dsimp only [z]
        simpa only [Category.assoc, select_coord, Function.comp_apply] using
          b.property (labels ∘ w)⟩
    (∀ x, there (onFiber x) = onDirection (here x)) ∧
      (∀ b, there.symm (onDirection b) = onFiber (here.symm b)) := by
  intro z here there onFiber onDirection
  have forward (x : _) : there (onFiber x) = onDirection (here x) := by
    apply Subtype.ext
    funext j
    change (x.val ≫ select E k labels) ≫ coord E k m j ≫ dualNumberObj.sndHom R.X =
      x.val ≫ coord E k n (labels j) ≫ dualNumberObj.sndHom R.X
    simp only [Category.assoc, select_coord_assoc]
  refine ⟨forward, fun b ↦ there.injective ?_⟩
  rw [Equiv.apply_symm_apply, forward, Equiv.apply_symm_apply]

end CategoryTheory.higherInfinitesimalsTuple
