/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedSelect
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber

/-!
# Image of surjective coordinate selection on prescribed dual-number fibers

Each source label is observed. Epsilon coefficients therefore descend exactly
when repeated observations agree. To check a word after descent, lift each of
its positions separately along the selector.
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

/-- A point of the selected augmentation fiber comes from the original fiber iff
its epsilon coefficients agree at positions with the same source label. -/
theorem mem_range_dualPrescribedFiber_select_iff (onto : Function.Surjective labels) :
    let z := y ≫ select R.X k labels
    let onFiber (x : {x : T ⟶ L[E,n] // x ≫ map k n aug = y}) :
        {x : T ⟶ L[E,m] // x ≫ map k m aug = z} :=
      ⟨x.val ≫ select E k labels, by
        rw [Category.assoc, ← map_select k n aug labels, ← Category.assoc, x.property]⟩
    ∀ x : {x : T ⟶ L[E,m] // x ≫ map k m aug = z},
      x ∈ Set.range onFiber ↔ ∀ i j, labels i = labels j →
        (dualPrescribedFiberEquiv k m z x).val i = (dualPrescribedFiberEquiv k m z x).val j := by
  intro z onFiber x
  let here := dualPrescribedFiberEquiv k n y
  let there := dualPrescribedFiberEquiv k m z
  have read (p : {p : T ⟶ L[E,n] // p ≫ map k n aug = y}) (i : Fin m) :
      (there (onFiber p)).val i = (here p).val (labels i) :=
    congrArg (fun d ↦ d.val i) ((dualPrescribedFiberEquiv_select k n m y labels).1 p)
  constructor
  · rintro ⟨p, rfl⟩ i j h
    exact (read p i).trans ((congrArg (here p).val h).trans (read p j).symm)
  · intro repeats
    let target := there x
    let rep (i : Fin n) : Fin m := (onto i).choose
    have rep_spec (i : Fin n) : labels (rep i) = i := (onto i).choose_spec
    let b (i : Fin n) : T ⟶ R.X := target.val (rep i)
    have words (w : Fin (k + 1) → Fin n) : word[n,y,b,w] = 0 := by
      have h := target.property (rep ∘ w)
      dsimp only [z] at h
      simpa only [b, Function.comp_apply, Category.assoc, select_coord, rep_spec] using h
    let source := here.symm ⟨b, words⟩
    refine ⟨source, there.injective ?_⟩
    apply Subtype.ext
    funext i
    rw [read source i]
    have h : here source = ⟨b, words⟩ := here.apply_symm_apply _
    rw [h]
    exact repeats (rep (labels i)) i (rep_spec (labels i))

end CategoryTheory.higherInfinitesimalsTuple
