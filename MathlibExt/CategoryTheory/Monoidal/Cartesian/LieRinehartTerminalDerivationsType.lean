/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Lie
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Terminal internal Lie–Rinehart algebra in Type

For commutative rings `R` and `A` with an `R`-algebra structure on `A`, the ordinary
`Derivation R A A` realizes the terminal internal Lie–Rinehart algebra over `R → A` in
`Type`. Its bracket is the ordinary commutator, and the anchor is evaluation. The unique
map from any source is its internal anchor classifier read as ordinary derivations.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ModuleObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.LieRinehartObjCat.TypeDerivations

universe u

/-- Regard a commutative ring as a ring object in `Type` via its ordinary operations. -/
@[instance_reducible]
def commRingObj (S : Type u) [CommRing S] : CommRingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := ConcreteCategory.ext_apply fun p ↦ _root_.zero_add p.2
  add_zero := ConcreteCategory.ext_apply fun p ↦ _root_.add_zero p.1
  add_assoc := ConcreteCategory.ext_apply fun p ↦ _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := ConcreteCategory.ext_apply fun x ↦ neg_add_cancel x
  right_neg := ConcreteCategory.ext_apply fun x ↦ add_neg_cancel x
  add_comm := ConcreteCategory.ext_apply fun p ↦ _root_.add_comm p.2 p.1
  one_mul := ConcreteCategory.ext_apply fun p ↦ _root_.one_mul p.2
  mul_one := ConcreteCategory.ext_apply fun p ↦ _root_.mul_one p.1
  mul_assoc := ConcreteCategory.ext_apply fun p ↦ _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := ConcreteCategory.ext_apply fun p ↦ _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := ConcreteCategory.ext_apply fun p ↦ _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := ConcreteCategory.ext_apply fun p ↦ _root_.mul_comm p.2 p.1

attribute [local instance] commRingObj

/-- Regard an ordinary module as an internal module in `Type` with the same operations. -/
@[instance_reducible]
def moduleObj (A V : Type u) [CommRing A] [AddCommGroup V] [Module A V] :
    ModuleObj (C := Type u) A V where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  smul := ↾fun p ↦ p.1 • p.2
  zero_add := ConcreteCategory.ext_apply fun p ↦ _root_.zero_add p.2
  add_zero := ConcreteCategory.ext_apply fun p ↦ _root_.add_zero p.1
  add_assoc := ConcreteCategory.ext_apply fun p ↦ _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := ConcreteCategory.ext_apply fun x ↦ neg_add_cancel x
  right_neg := ConcreteCategory.ext_apply fun x ↦ add_neg_cancel x
  add_comm := ConcreteCategory.ext_apply fun p ↦ _root_.add_comm p.2 p.1
  one_smul := ConcreteCategory.ext_apply fun p ↦ _root_.one_smul A p.2
  mul_smul := ConcreteCategory.ext_apply fun p ↦ mul_smul p.1.1 p.1.2 p.2
  smul_add := ConcreteCategory.ext_apply fun p ↦ _root_.smul_add p.1 p.2.1 p.2.2
  add_smul := ConcreteCategory.ext_apply fun p ↦ _root_.add_smul p.1.1 p.1.2 p.2

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The ordinary algebra map viewed as a map of internal rings in `Type`. -/
def algebraArrow : R ⟶ A := ↾(algebraMap R A)

instance : IsRingHom (algebraArrow R A) where
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ map_zero (algebraMap R A)
  add_hom := ConcreteCategory.ext_apply fun p ↦ map_add (algebraMap R A) p.1 p.2
  one_hom := ConcreteCategory.ext_apply fun _ ↦ map_one (algebraMap R A)
  mul_hom := ConcreteCategory.ext_apply fun p ↦ map_mul (algebraMap R A) p.1 p.2

local instance : ModuleObj (C := Type u) A (Derivation R A A) := moduleObj A _

/-- The ordinary derivations with their commutator bracket and evaluation anchor. -/
def derivationsObj : LieRinehartObjCat (algebraArrow R A) where
  carrier := { X := Derivation R A A, moduleObj := moduleObj A _ }
  bracket := ↾fun p ↦ ⁅p.1, p.2⁆
  anchor := ↾fun p ↦ p.1 p.2
  laws :=
    { add_lie := fun x y z ↦ ConcreteCategory.ext_apply fun t ↦ LieRing.add_lie (x t) (y t) (z t)
      lie_add := fun x y z ↦ ConcreteCategory.ext_apply fun t ↦ LieRing.lie_add (x t) (y t) (z t)
      lie_self := fun x ↦ ConcreteCategory.ext_apply fun t ↦ LieRing.lie_self (x t)
      leibniz_lie := fun x y z ↦ ConcreteCategory.ext_apply fun t ↦
        LieRing.leibniz_lie (x t) (y t) (z t)
      anchor_add_left := fun x y a ↦ ConcreteCategory.ext_apply fun t ↦ add_apply (x t) (y t) (a t)
      anchor_add_right := fun x a b ↦ ConcreteCategory.ext_apply fun t ↦ map_add (x t) (a t) (b t)
      anchor_leibniz_lie := fun x y a ↦ ConcreteCategory.ext_apply fun t ↦ by
        change x t (y t (a t)) = ⁅x t, y t⁆ (a t) + y t (x t (a t))
        rw [Derivation.commutator_apply, sub_add_cancel]
      anchor_smul_left := fun a b x ↦ ConcreteCategory.ext_apply fun t ↦
        smul_apply (x t) (a t) (b t)
      anchor_mul := fun x a b ↦ ConcreteCategory.ext_apply fun t ↦ by
        change x t (a t * b t) = a t * x t (b t) + x t (a t) * b t
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (b t)]
      lie_smul := fun x y a ↦ ConcreteCategory.ext_apply fun t ↦
        LieRinehartRing.leibniz_smul_right (x t) (y t) (a t)
      anchor_algebraMap := fun x r ↦ ConcreteCategory.ext_apply fun t ↦ (x t).map_algebraMap (r t) }

/-- The internal bracket on the ordinary derivations evaluates to their commutator. -/
@[simp] theorem derivationsObj_bracket (d e : Derivation R A A) :
    (derivationsObj R A).bracket (d, e) = ⁅d, e⁆ := rfl

/-- The internal anchor on the ordinary derivations is evaluation. -/
@[simp] theorem derivationsObj_anchor (d : Derivation R A A) (a : A) :
    (derivationsObj R A).anchor (d, a) = d a := rfl

attribute [local instance] ModuleObj.regular

/-- A point of a type, viewed as a morphism from the singleton type. -/
abbrev constantPoint {X : Type u} (x : X) : PUnit.{u + 1} ⟶ X := ↾fun _ ↦ x

/-- Read a point of the internal derivation object as an ordinary derivation by evaluation. -/
def readDerivation (d : ModuleObjCat.derivations (algebraArrow R A) A) : Derivation R A A :=
  Derivation.mk'
    { toFun := fun a ↦ derivationValue (constantPoint a) (constantPoint d) PUnit.unit
      map_add' := fun a b ↦ ConcreteCategory.congr_hom
        (derivationValue_add (constantPoint a) (constantPoint b) (constantPoint d)) PUnit.unit
      map_smul' := fun r a ↦ by
        change derivationValue (constantPoint (r • a)) (constantPoint d) PUnit.unit =
          r • derivationValue (constantPoint a) (constantPoint d) PUnit.unit
        rw [Algebra.smul_def, Algebra.smul_def]
        have he := derivationValue_algebraMap_mul (constantPoint r) (constantPoint a)
          (constantPoint d)
        rw [smul_eq_mul] at he
        exact ConcreteCategory.congr_hom he PUnit.unit }
    (fun a b ↦ ConcreteCategory.congr_hom
      (derivationValue_mul (constantPoint a) (constantPoint b) (constantPoint d)) PUnit.unit)

variable {R A}

/-- The native derivation classified by a section of a source Lie–Rinehart algebra. -/
def anchorDerivation (L : LieRinehartObjCat (algebraArrow R A)) (x : L.carrier.X) :
    Derivation R A A :=
  readDerivation R A (L.laws.anchorDerivations x)

/-- The ordinary derivation assigned to a section acts by that section's original anchor. -/
@[simp] theorem anchorDerivation_apply (L : LieRinehartObjCat (algebraArrow R A))
    (x : L.carrier.X) (a : A) : anchorDerivation L x a = L.anchor (x, a) :=
  ConcreteCategory.congr_hom
    (L.laws.derivationValue_anchorDerivations (constantPoint x) (constantPoint a)) PUnit.unit

/-- The native derivation-valued anchor is the Lie–Rinehart arrow to the derivation object. -/
def anchorLift (L : LieRinehartObjCat (algebraArrow R A)) : L ⟶ derivationsObj R A := by
  let f : L.carrier.X ⟶ (derivationsObj R A).carrier.X := ↾anchorDerivation L
  let lin : L.carrier ⟶ (derivationsObj R A).carrier := ModuleObjCat.Hom.ofPointLaws f
    (fun x y ↦ ConcreteCategory.ext_apply fun t ↦ Derivation.ext fun a ↦ by
      change anchorDerivation L ((x + y) t) a =
        (anchorDerivation L (x t) + anchorDerivation L (y t)) a
      rw [add_apply, anchorDerivation_apply, anchorDerivation_apply, anchorDerivation_apply]
      exact ConcreteCategory.congr_hom (L.laws.anchor_add_left x y (↾fun _ ↦ a)) t)
    (fun r x ↦ ConcreteCategory.ext_apply fun t ↦ Derivation.ext fun a ↦ by
      change anchorDerivation L ((r • x) t) a = (r t • anchorDerivation L (x t)) a
      rw [smul_apply, anchorDerivation_apply, anchorDerivation_apply]
      exact ConcreteCategory.congr_hom (L.laws.anchor_smul_left r (↾fun _ ↦ a) x) t)
  refine Hom.ofPointLaws lin (fun _ x y ↦ ?_) (fun _ x a ↦ ?_)
  · apply ConcreteCategory.ext_apply
    intro t
    apply Derivation.ext
    intro c
    change anchorDerivation L (L.bracket (x t, y t)) c =
      ⁅anchorDerivation L (x t), anchorDerivation L (y t)⁆ c
    simp only [Derivation.commutator_apply, anchorDerivation_apply]
    apply eq_sub_of_add_eq
    exact (ConcreteCategory.congr_hom (L.laws.anchor_leibniz_lie x y (↾fun _ ↦ c)) t).symm
  · exact ConcreteCategory.ext_apply fun t ↦ (anchorDerivation_apply L (x t) (a t)).symm

/-- The underlying arrow of the lift evaluates to the original anchor, on every input. -/
@[simp] theorem anchorLift_apply (L : LieRinehartObjCat (algebraArrow R A))
    (x : L.carrier.X) (a : A) :
    (show Derivation R A A from (anchorLift L).linear.hom x) a = L.anchor (x, a) :=
  anchorDerivation_apply L x a

/-- Any arrow to the derivation object agrees with the anchor lift by its anchor square. -/
theorem eq_anchorLift {L : LieRinehartObjCat (algebraArrow R A)}
    (f : L ⟶ derivationsObj R A) : f = anchorLift L := by
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro x
  apply Derivation.ext
  intro a
  have h := ConcreteCategory.congr_hom
    (f.map_anchor_apply (constantPoint x) (constantPoint a)) PUnit.unit
  exact h.symm.trans (anchorLift_apply L x a).symm

/-- The usual derivations are terminal in the fixed-scalar Type category. -/
def derivationsIsTerminal : IsTerminal (derivationsObj R A) :=
  IsTerminal.ofUniqueHom anchorLift (fun _ ↦ eq_anchorLift)

end CategoryTheory.LieRinehartObjCat.TypeDerivations
