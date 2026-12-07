/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrimePowerThreshold
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualWordMultiplicity
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
At order three and arity two, the compatible dual coordinates modulo `16` fail the
word `0001`. Modulo `32`, the nonzero prescribed coordinates `(4,12)` have a
surviving square but all products of length three vanish.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrimePowerThresholdTests

open HigherTupleDualWordMultiplicityTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def evalAtPoint (S : Type) [CommRing S] : (P ⟶ S) ≃+* S where
  toFun f := f PUnit.unit
  invFun x := ↾fun _ ↦ x
  left_inv _ := ConcreteCategory.hom_ext _ _ (fun ⟨⟩ ↦ rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

local notation "inc[" R "]" =>
  (polynomialLocus.ι R (Int.castRingHom (𝟙_ Type ⟶ R)) (higherInfinitesimalEquations 3 2) :
    higherInfinitesimalsTuple R 3 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ R)
local notation "power[" f "]" => Limits.Pi.map (fun _ : Fin 2 ↦ CommRingObjCat.Hom.hom f)

example : readWord oddWord = 8 := oddRead

example : ¬ IsPullback (map 3 2 aug) (inc[D]) (inc[A]) (power[aug]) := by
  intro h
  exact noBadLift ⟨h.lift targetPoint (Pi.lift (entries badEps)) badCompatible, h.lift_snd _ _ _⟩

private abbrev S := ZMod 32
private abbrev E := dualNumberObj S
private abbrev aug32 : CommRingObjCat.mk E ⟶ CommRingObjCat.mk S := ⟨dualNumberObj.fstHom S⟩
private def values32 : Fin 2 → S := ![4, 12]
private def epsValues32 : Fin 2 → S := ![1, 3]
private def scalar32 (i : Fin 2) : P ⟶ S := ↾fun _ ↦ values32 i
private def epsilon32 (i : Fin 2) : P ⟶ S := ↾fun _ ↦ epsValues32 i
private def entries32 (i : Fin 2) : P ⟶ E := dualNumberObj.mk (scalar32 i) (epsilon32 i)

private theorem scalarTriple32 (i j l : Fin 2) : scalar32 i * scalar32 j * scalar32 l = 0 :=
  ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦
    (by decide : ∀ i j l, values32 i * values32 j * values32 l = 0) i j l

example : (scalar32 0 * scalar32 0) PUnit.unit = 16 := rfl
example : (scalar32 0 * scalar32 0 * scalar32 0) PUnit.unit = 0 := rfl
example : (scalar32 0 * scalar32 1 * scalar32 1) PUnit.unit = 0 := rfl

private theorem words32 (w : Fin 4 → Fin 2) : (∏ j, scalar32 (w j)) = 0 := by
  rw [Fin.prod_univ_four, scalarTriple32, zero_mul]

private def base32 : P ⟶ higherInfinitesimalsTuple S 3 2 := lift S 3 2 scalar32 words32

private theorem dualWords32 (w : Fin 4 → Fin 2) : (∏ j, entries32 (w j)) = 0 := by
  rw [Fin.prod_univ_four]
  simp only [entries32, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom, scalarTriple32, zero_mul]
  · simp only [dualNumberObj.mk_sndHom]
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact (by decide : ∀ i j l m,
      values32 i * values32 j * values32 l * epsValues32 m +
        (values32 i * values32 j * epsValues32 l +
          (values32 i * epsValues32 j + epsValues32 i * values32 j) * values32 l) * values32 m = 0)
      (w 0) (w 1) (w 2) (w 3)

private def lift32 : P ⟶ higherInfinitesimalsTuple E 3 2 := lift E 3 2 entries32 dualWords32

example : lift32 ≫ inc[E] = Pi.lift entries32 := by
  apply Pi.hom_ext
  intro i
  exact (Category.assoc lift32 (inc[E]) (Pi.π _ i)).trans
    ((lift_coord E 3 2 entries32 dualWords32 i).trans (Pi.lift_comp_π entries32 i).symm)

example : lift32 ≫ map 3 2 aug32 = base32 := by
  apply hom_ext S 3 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, lift32, base32, lift_coord, lift_coord]
  exact dualNumberObj.mk_fstHom _ _

example : (lift32 ≫ coord E 3 2 0) PUnit.unit = ((4, 1) : S × S) ∧
    (lift32 ≫ coord E 3 2 1) PUnit.unit = ((12, 3) : S × S) := by
  rw [lift32, lift_coord, lift_coord]
  exact ⟨rfl, rfl⟩

example : IsPullback (map 3 2 aug32) (inc[E]) (inc[S]) (power[aug32]) :=
  (isPullback_dualAugmentation_primePower_iff (p := 2) (e := 5) Nat.prime_two
    (by decide) 3 2 (by decide) (by decide) (evalAtPoint S)).2 (by decide)

end HigherTupleDualPrimePowerThresholdTests
