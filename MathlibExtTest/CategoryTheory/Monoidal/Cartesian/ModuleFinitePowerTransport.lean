/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerTransport
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerFunctor
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePower
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleBinaryProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
The functor of Boolean families turns one family of pairs into a pair of families. The two
module-map routes read the original coordinates at both Boolean inputs. At rank zero the
comparison keeps the family of tokens in the specified terminal carrier.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj

namespace ModuleFinitePowerTransportTest

open ModuleObjCat.FinitePower

attribute [local instance] PointwiseRingTest.typeRingObj

private def R : RingObjCat Type := ⟨ℤ⟩
private abbrev A := ModuleObjCat.regular R.X
private abbrev Token := {b : Bool // b = true}
private def token : Token := ⟨true, rfl⟩
private local instance : Subsingleton Token :=
  ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩

private def uniqueMap {T : Type} : T ⟶ Token := ↾fun _ ↦ token

private theorem maps_equal {T : Type} (f g : T ⟶ Token) : f = g :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _

private def Z : ModuleObjCat R.X where
  X := Token
  moduleObj := {
    zero := uniqueMap
    add := uniqueMap
    neg := uniqueMap
    smul := uniqueMap
    zero_add := maps_equal _ _
    add_zero := maps_equal _ _
    add_assoc := maps_equal _ _
    left_neg := maps_equal _ _
    right_neg := maps_equal _ _
    add_comm := maps_equal _ _
    one_smul := maps_equal _ _
    mul_smul := maps_equal _ _
    smul_add := maps_equal _ _
    add_smul := maps_equal _ _ }

private def terminalZ : IsTerminal Z.X := IsTerminal.ofUniqueHom (fun _ ↦ uniqueMap)
  (fun _ _ ↦ maps_equal _ _)

private def F : Type ⥤ Type := coyoneda.obj (op Bool)
private noncomputable local instance : PreservesLimits F :=
  inferInstanceAs (PreservesLimits (coyoneda.obj (op Bool)))
private noncomputable local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F

private noncomputable abbrev G := F.mapModuleObj R
private noncomputable abbrev targetA := G.obj A
private noncomputable abbrev targetZ := G.obj Z

private def timesThree : A ⟶ A :=
  ModuleObjCat.Hom.ofPointLaws (↾fun x : ℤ ↦ 3 * x)
    (fun x y ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      mul_add (3 : ℤ) (show ℤ from x t) (show ℤ from y t))
    (fun a x ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      mul_left_comm (3 : ℤ) (show ℤ from a t) (show ℤ from x t))

private noncomputable abbrev comparison (n : ℕ) := mapPowerIso F R Z terminalZ n
private noncomputable abbrev imageTerminal := IsTerminal.isTerminalObj F Z.X terminalZ

private def input : Bool ⟶ (power A Z 2).X :=
  ↾fun b ↦ if b then ((2 : ℤ), ((5 : ℤ), token)) else ((7 : ℤ), ((-11 : ℤ), token))

private noncomputable def leftRoute : G.obj (power A Z 2) ⟶ power targetA targetZ 2 :=
  G.map ((powerFunctor Z terminalZ 2).map timesThree) ≫ (comparison 2).hom.app A

private noncomputable def rightRoute : G.obj (power A Z 2) ⟶ power targetA targetZ 2 :=
  (comparison 2).hom.app A ≫ (powerFunctor targetZ imageTerminal 2).map (G.map timesThree)

private noncomputable def readAt
    (f : G.obj (power A Z 2) ⟶ power targetA targetZ 2) (i : Fin 2) : Bool ⟶ ℤ :=
  (projection targetA targetZ 2 i).hom (f.hom input)

example : (readAt leftRoute 0 true, readAt leftRoute 1 true,
    readAt leftRoute 0 false, readAt leftRoute 1 false) = ((6, 15, 21, -33) : ℤ × ℤ × ℤ × ℤ) := rfl

example : (readAt rightRoute 0 true, readAt rightRoute 1 true,
    readAt rightRoute 0 false, readAt rightRoute 1 false) =
      ((6, 15, 21, -33) : ℤ × ℤ × ℤ × ℤ) := rfl

example : leftRoute = rightRoute := (comparison 2).hom.naturality timesThree

private theorem mu_family (U V : Type) (x : Bool ⟶ U) (y : Bool ⟶ V) :
    (Functor.LaxMonoidal.μ F U V (x, y) : F.obj (U ⊗ V)) = (↾fun b ↦ (x b, y b)) := by
  let w : F.obj (U ⊗ V) := ↾fun b ↦ (x b, y b)
  have hw : CartesianMonoidalCategory.prodComparison F U V w = (x, y) := rfl
  have h : CartesianMonoidalCategory.prodComparison F U V ≫ Functor.LaxMonoidal.μ F U V = 𝟙 _ := by
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory,
      ← CartesianMonoidalCategory.prodComparisonIso_hom, Iso.hom_inv_id]
  have e := ConcreteCategory.congr_hom h w
  change Functor.LaxMonoidal.μ F U V (CartesianMonoidalCategory.prodComparison F U V w) = w at e
  exact hw ▸ e

private def scalar : Bool ⟶ ℤ := ↾fun b ↦ (if b then 2 else 3 : ℤ)

private noncomputable abbrev transportedRing := (F.mapRingObj.obj R).X
private noncomputable abbrev transportedPower := G.obj (power A Z 2)
private noncomputable abbrev powerOfTransport := power targetA targetZ 2

private noncomputable def rawForward : transportedPower.X ⟶ powerOfTransport.X :=
  ((comparison 2).hom.app A).hom

private noncomputable def readValue (x : powerOfTransport.X) (i : Fin 2) : Bool ⟶ ℤ :=
  (projection targetA targetZ 2 i).hom x

private noncomputable def scalarBefore : powerOfTransport.X :=
  rawForward (ModObj.smul (M := transportedRing) (X := transportedPower.X) (scalar, input))

private noncomputable def scalarAfter : powerOfTransport.X :=
  ModObj.smul (M := transportedRing) (X := powerOfTransport.X) (scalar, rawForward input)

example : (readValue scalarBefore 0 true, readValue scalarBefore 1 true,
    readValue scalarBefore 0 false, readValue scalarBefore 1 false) =
      ((4, 10, 21, -33) : ℤ × ℤ × ℤ × ℤ) := by
  let q : transportedPower.X := F.map (ModObj.smul (M := R.X) (X := (power A Z 2).X))
    (↾fun b ↦ (scalar b, input b))
  have e : scalarBefore = rawForward q := by
    unfold scalarBefore
    congr 1
    change F.map (ModObj.smul (M := R.X) (X := (power A Z 2).X))
      (Functor.LaxMonoidal.μ F R.X (power A Z 2).X (scalar, input)) = q
    exact congrArg (fun z : F.obj (R.X ⊗ (power A Z 2).X) ↦
      F.map (ModObj.smul (M := R.X) (X := (power A Z 2).X)) z)
      (mu_family R.X (power A Z 2).X scalar input)
  rw [e]
  rfl

private theorem scalarCoordinate (x : Bool ⟶ ℤ) :
    (ModObj.smul (M := transportedRing) (X := targetA.X) (scalar, x) : Bool ⟶ ℤ) =
      (↾fun b ↦ scalar b * x b) := by
  change F.map (ModObj.smul (M := R.X) (X := A.X))
    (Functor.LaxMonoidal.μ F R.X A.X (scalar, x)) = _
  exact congrArg (fun z : F.obj (R.X ⊗ A.X) ↦
    F.map (ModObj.smul (M := R.X) (X := A.X)) z) (mu_family R.X A.X scalar x)

example : (readValue scalarAfter 0 true, readValue scalarAfter 1 true,
    readValue scalarAfter 0 false, readValue scalarAfter 1 false) =
      ((4, 10, 21, -33) : ℤ × ℤ × ℤ × ℤ) := by
  let x := readValue (rawForward input) 0
  let y := readValue (rawForward input) 1
  let act (z : Bool ⟶ ℤ) : Bool ⟶ ℤ :=
    ModObj.smul (M := transportedRing) (X := targetA.X) (scalar, z)
  change (act x true, act y true, act x false, act y false) = _
  dsimp only [act]
  rw [scalarCoordinate, scalarCoordinate]
  rfl

private def emptySourceInput : F.obj Z.X := ↾fun b ↦ if b then token else ⟨true, rfl⟩
private def emptyTargetInput : F.obj Z.X := ↾fun b ↦ if b then ⟨true, rfl⟩ else token

private noncomputable def emptyForward : Bool ⟶ Token :=
  ((comparison 0).hom.app A).hom emptySourceInput

private noncomputable def emptyBackward : Bool ⟶ Token :=
  ((comparison 0).inv.app A).hom emptyTargetInput

private def emptyFamily (T : Type) : T ⟶ F.obj Z.X :=
  ↾fun _ ↦ terminalZ.from Bool

private theorem emptyFamily_unique (T : Type) (q : T ⟶ F.obj Z.X) :
    q = emptyFamily T :=
  ConcreteCategory.hom_ext _ _ fun t ↦ maps_equal (q t) (terminalZ.from Bool)

private def emptyTerminal : IsTerminal (F.obj Z.X) :=
  IsTerminal.ofUniqueHom emptyFamily emptyFamily_unique

private noncomputable abbrev preservedTerminal : IsTerminal (F.obj Z.X) :=
  IsTerminal.isTerminalObj F Z.X terminalZ

/-- Normalize the witness for the same transported terminal carrier, before evaluating its lift. -/
private theorem emptyForward_eq : emptyForward = terminalZ.from Bool := by
  change preservedTerminal.from (F.obj Z.X) emptySourceInput = _
  rw [show preservedTerminal = emptyTerminal from Subsingleton.elim _ _]
  rfl

private def emptyImageFan : Fan (fun _ : Fin 0 ↦ F.obj A.X) :=
  Fan.mk (F.obj (power A Z 0).X) (fun i ↦ F.map (projection A Z 0 i).hom)

private noncomputable def emptyTargetFan : Fan (fun _ : Fin 0 ↦ F.obj A.X) :=
  Fan.mk (power targetA targetZ 0).X (fun i ↦ (projection targetA targetZ 0 i).hom)

private def concreteEmptyImageLimit : IsLimit emptyImageFan :=
  Fan.IsLimit.mk _ (fun s ↦ emptyFamily s.pt) (fun _ i ↦ Fin.elim0 i)
    (fun s q _ ↦ emptyFamily_unique s.pt q)

/-- Evaluate the inverse via the lift of the target fan to the original preserved empty fan. -/
private theorem emptyBackward_eq : emptyBackward = terminalZ.from Bool := by
  let preserved : IsLimit emptyImageFan :=
    isLimitFanMkObjOfIsLimit F (fun _ : Fin 0 ↦ A.X) _ (carrierIsLimit A Z terminalZ 0)
  change preserved.lift emptyTargetFan emptyTargetInput = _
  rw [show preserved = concreteEmptyImageLimit from Subsingleton.elim _ _]
  rfl

example : emptyForward true = token ∧ emptyForward false = token := by
  rw [emptyForward_eq]
  exact ⟨rfl, rfl⟩

example : emptyBackward true = token ∧ emptyBackward false = token := by
  rw [emptyBackward_eq]
  exact ⟨rfl, rfl⟩

private def appendUnit : Type ⥤ Type where
  obj X := X × PUnit
  map f := ↾fun p ↦ (f p.1, p.2)

private def terminalCoordinate (X : Type) : X ≅ X × PUnit where
  hom := ↾fun x ↦ (x, PUnit.unit)
  inv := ↾Prod.fst
  hom_inv_id := rfl
  inv_hom_id := ConcreteCategory.hom_ext _ _ (fun ⟨_, ⟨⟩⟩ ↦ rfl)

private def carrierEquiv : Type ≌ Type where
  functor := appendUnit
  inverse := 𝟭 Type
  unitIso := NatIso.ofComponents terminalCoordinate (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun X ↦ (terminalCoordinate X).symm) (fun _ ↦ rfl)
  functor_unitIso_comp _ := ConcreteCategory.hom_ext _ _ (fun ⟨_, ⟨⟩⟩ ↦ rfl)

private abbrev E := carrierEquiv.functor
private noncomputable local instance : E.Monoidal := Functor.Monoidal.ofChosenFiniteProducts E

private noncomputable abbrev image := E.mapModuleObj R
private noncomputable abbrev equivalenceComparison := mapPowerIso E R Z terminalZ 2

-- The inverse starts at an independently supplied power of the transported module.
private noncomputable def movedInput : (power (image.obj A) (image.obj Z) 2).X :=
  (((23 : ℤ), PUnit.unit), (((-31 : ℤ), PUnit.unit), (token, PUnit.unit)))

private noncomputable def recoveredAt (i : Fin 2) : ℤ × PUnit :=
  E.map (projection A Z 2 i).hom ((equivalenceComparison.inv.app A).hom movedInput)

example : recoveredAt 0 = (23, PUnit.unit) ∧ recoveredAt 1 = (-31, PUnit.unit) := by
  have read (i : Fin 2) : recoveredAt i =
      (projection (image.obj A) (image.obj Z) 2 i).hom movedInput :=
    ConcreteCategory.congr_hom (mapPowerIso_inv_projection E R Z terminalZ 2 A i) movedInput
  exact ⟨(read 0).trans rfl, (read 1).trans rfl⟩

end ModuleFinitePowerTransportTest
