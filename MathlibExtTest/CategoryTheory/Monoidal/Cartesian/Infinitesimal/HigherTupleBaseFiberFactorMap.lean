/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber

/-!
# Factor reductions at a fixed base tuple

Two factors modulo `192` reduce to factors modulo `64`, above the same base modulo `8`.
The reduced mixed products are different even though the base tuples agree. The empty
family retains the base through the original inverse and the induced carrier map.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleBaseFiberFactorMapTest

open HigherTupleBaseFiberTests (Base T D internalMap point point_read)
attribute [local instance] PointwiseRingTest.typeCommRingObj

variable (I : Type) {M : Type} [CommRing M] (r : M →+* Base)

private abbrev arrow (_ : I) := CommRingCat.ofHom r
private abbrev ringDiagram := WidePullbackShape.wideCospan
  (CommRingCat.of Base) (fun _ : I ↦ CommRingCat.of M) (arrow I r)
private abbrev P := ((limit (ringDiagram I r) : CommRingCat) : Type)
private abbrev f (_ : I) := internalMap r
private abbrev b := internalMap (WidePullback.base (arrow I r)).hom
private abbrev p (i : I) := internalMap (WidePullback.π (arrow I r) i).hom

private theorem condition (i : I) : (p I r i).hom ≫ (f I r i).hom = (b I r).hom :=
  congrArg ((forget CommRingCat).map) (WidePullback.π_arrow (arrow I r) i)

private def forgetDiagramIso : ringDiagram I r ⋙ forget CommRingCat ≅
    WidePullbackShape.wideCospan Base (fun _ : I ↦ M) (fun i ↦ (f I r i).hom) :=
  NatIso.ofComponents (fun i ↦ by cases i <;> exact Iso.refl _) (by
    intro a b g
    cases g with
    | id a => cases a <;> rfl
    | term i => rfl)

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (b I r).hom (fun i ↦ (p I r i).hom) (condition I r)) := by
  let source := (forget CommRingCat).mapCone (limit.cone (ringDiagram I r))
  let e := forgetDiagramIso I r
  let target := (Cone.postcompose e.hom).obj source
  have lim : IsLimit target := (IsLimit.postcomposeHomEquiv e source).symm
    (isLimitOfPreserves (forget CommRingCat) (limit.isLimit _))
  exact IsLimit.ofIsoLimit lim (WidePullbackCone.ext (Iso.refl _)
    (by
      change 𝟙 (P I r) ≫ (b I r).hom = (b I r).hom ≫ 𝟙 Base
      rw [Category.id_comp, Category.comp_id])
    (fun i ↦ by
      change 𝟙 (P I r) ≫ (p I r i).hom = (p I r i).hom ≫ 𝟙 M
      rw [Category.id_comp, Category.comp_id]))

private abbrev tupleArrows (i : I) := map 2 2 (f I r i)
private abbrev tupleDiagram := WidePullbackShape.wideCospan (D Base) (fun _ : I ↦ D M)
  (tupleArrows I r)
private abbrev tupleCone : WidePullbackCone (tupleArrows I r) := limit.cone (tupleDiagram I r)
private abbrev tupleLimit : IsLimit (tupleCone I r) := limit.isLimit (tupleDiagram I r)
private abbrev compare := widePullbackRingIso 2 2 (f I r) (b I r) (p I r) (condition I r)
  (carrierLimit I r) (tupleCone I r) (tupleLimit I r)
private abbrev fiberEquiv (a : T ⟶ D Base) :=
  widePullbackRingBaseFiberEquiv 2 2 (f I r) (b I r) (p I r) (condition I r)
    (carrierLimit I r) (tupleCone I r) (tupleLimit I r) a

private abbrev Old := ZMod 192
private abbrev New := ZMod 64
private abbrev oldBase : Old →+* Base := ZMod.castHom (by decide : 8 ∣ 192) Base
private abbrev newBase : New →+* Base := ZMod.castHom (by decide : 8 ∣ 64) Base
private abbrev reduce : Old →+* New := ZMod.castHom (by decide : 64 ∣ 192) New
private abbrev q (_ : I) := internalMap reduce
private theorem over (i : I) : q I i ≫ f I newBase i = f I oldBase i := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.ext_apply
  intro z
  exact DFunLike.congr_fun (ZMod.castHom_comp (by decide : 8 ∣ 64) (by decide : 64 ∣ 192)) z

private abbrev induced := ringLift (condition I oldBase) (carrierLimit I newBase) (q I) (over I)

private theorem inducedBase : (induced I).hom ≫ (b I newBase).hom = (b I oldBase).hom :=
  WidePullbackCone.IsLimit.lift_base (carrierLimit I newBase) _ _ _
private theorem inducedProj (i : I) :
    (induced I).hom ≫ (p I newBase i).hom = (p I oldBase i).hom ≫ (q I i).hom :=
  WidePullbackCone.IsLimit.lift_π (carrierLimit I newBase) _ _ _ i

private abbrev J := Fin 2
private def baseVal (_ : Fin 2) : Base := 4
private def oldVal (i j : Fin 2) : Old := (if i = 0 then ![108, 108] else ![84, 12]) j
private theorem baseWords : ∀ i j l, baseVal i * baseVal j * baseVal l = 0 := by decide
private theorem oldWords : ∀ i j l m, oldVal i j * oldVal i l * oldVal i m = 0 := by decide
private theorem coordsOver : ∀ i j, oldBase (oldVal i j) = baseVal j := by decide
private abbrev a := point baseVal baseWords
private abbrev x (i : J) : T ⟶ D Old := point (S := Old) (oldVal i) (oldWords i)

private theorem oldLeg (i : J) : x i ≫ tupleArrows J (M := Old) oldBase i = a := by
  apply hom_ext Base 2 2
  intro j
  rw [Category.assoc, map_coord, ← Category.assoc]
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  change oldBase ((x i ≫ coord Old 2 2 j) PUnit.unit) = (a ≫ coord Base 2 2 j) PUnit.unit
  rw [point_read, point_read]
  exact coordsOver i j

private abbrev oldTupleLimit :=
  widePullbackRingIsLimit 2 2 (f J oldBase) (b J oldBase) (p J oldBase) (condition J oldBase)
    (carrierLimit J oldBase)
private def source : T ⟶ D (P J oldBase) := WidePullbackCone.IsLimit.lift oldTupleLimit a x oldLeg

private def transport : {z : T ⟶ D (P J newBase) // z ≫ map 2 2 (b J newBase) = a} := by
  refine ⟨source ≫ map 2 2 (induced J), ?_⟩
  have hb : map 2 2 (induced J) ≫ map 2 2 (b J newBase) = map 2 2 (b J oldBase) :=
    (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext (inducedBase J)))
  rw [Category.assoc, hb]
  exact WidePullbackCone.IsLimit.lift_base oldTupleLimit _ _ _

private def direct (i : J) : T ⟶ D New := (fiberEquiv J newBase a transport i).val
private def reduced (i : J) : {z : T ⟶ D New // z ≫ tupleArrows J (M := New) newBase i = a} :=
  ⟨x i ≫ map 2 2 (q J i), by rw [Category.assoc, ← map_comp, over, oldLeg]⟩
private def restored : T ⟶ D (P J newBase) := ((fiberEquiv J newBase a).symm reduced).val

private theorem directCoord (i : J) (j : Fin 2) :
    (direct i ≫ coord New 2 2 j) PUnit.unit = reduce (oldVal i j) := by
  have hp : map 2 2 (induced J) ≫ map 2 2 (p J newBase i) =
      map 2 2 (p J oldBase i) ≫ map 2 2 (q J i) :=
    (map_comp 2 2 _ _).symm.trans
      ((congrArg (map 2 2) (CommRingObjCat.hom_ext (inducedProj J i))).trans (map_comp 2 2 _ _))
  have hs : source ≫ map 2 2 (p J oldBase i) = x i :=
    WidePullbackCone.IsLimit.lift_π oldTupleLimit _ _ _ i
  have h : direct i = (source ≫ map 2 2 (induced J)) ≫ map 2 2 (p J newBase i) :=
    widePullbackRingBaseFiberEquiv_apply 2 2 (f J newBase) (b J newBase) (p J newBase)
      (condition J newBase) (carrierLimit J newBase) (tupleCone J newBase) (tupleLimit J newBase)
      a transport i
  rw [h, Category.assoc source, hp, ← Category.assoc source, hs, Category.assoc, map_coord,
    ← Category.assoc]
  change reduce ((x i ≫ coord Old 2 2 j) PUnit.unit) = _
  rw [point_read]

private theorem restoredCoord (i : J) (j : Fin 2) :
    (restored ≫ coord (P J newBase) 2 2 j ≫ (p J newBase i).hom) PUnit.unit =
      reduce (oldVal i j) := by
  let s := tupleCone J newBase
  let hs := tupleLimit J newBase
  let z := WidePullbackCone.IsLimit.lift hs a (fun i ↦ (reduced i).val)
    (fun i ↦ (reduced i).property)
  have hπ : (compare J newBase).inv ≫ map 2 2 (p J newBase i) = s.π i :=
    widePullbackRingIso_inv_π 2 2 (f J newBase) (b J newBase) (p J newBase)
      (condition J newBase) (carrierLimit J newBase) s hs i
  have hz : z ≫ s.π i = (reduced i).val := WidePullbackCone.IsLimit.lift_π hs _ _ _ i
  unfold restored
  rw [widePullbackRingBaseFiberEquiv_symm_val]
  change ((z ≫ (compare J newBase).inv) ≫ coord (P J newBase) 2 2 j ≫
    (p J newBase i).hom) PUnit.unit = _
  rw [(map_coord 2 2 (p J newBase i) j).symm, Category.assoc,
    ← Category.assoc (compare J newBase).inv, hπ, ← Category.assoc z, hz]
  change ((x i ≫ map 2 2 (q J i)) ≫ coord New 2 2 j) PUnit.unit = _
  rw [Category.assoc, map_coord, ← Category.assoc]
  change reduce ((x i ≫ coord Old 2 2 j) PUnit.unit) = _
  rw [point_read]

private def productForward (i : J) : New :=
  (direct i ≫ coord New 2 2 0) PUnit.unit * (direct i ≫ coord New 2 2 1) PUnit.unit

private def productInverse (i : J) : New :=
  (restored ≫ coord (P J newBase) 2 2 0 ≫ (p J newBase i).hom) PUnit.unit *
    (restored ≫ coord (P J newBase) 2 2 1 ≫ (p J newBase i).hom) PUnit.unit

example : productForward 0 = 16 ∧ productForward 1 = 48 := by
  unfold productForward
  rw [directCoord 0 0, directCoord 0 1, directCoord 1 0, directCoord 1 1]
  decide

example : productInverse 0 = 16 ∧ productInverse 1 = 48 := by
  unfold productInverse
  rw [restoredCoord 0 0, restoredCoord 0 1, restoredCoord 1 0, restoredCoord 1 1]
  decide

private abbrev E := Fin 0
private def emptyVal (j : Fin 2) : Base := ![2, 6] j
private theorem emptyWords : ∀ i j l, emptyVal i * emptyVal j * emptyVal l = 0 := by decide
private abbrev aEmpty := point emptyVal emptyWords
private abbrev emptyFamily (i : E) :
    {z : T ⟶ D Old // z ≫ tupleArrows E (M := Old) oldBase i = aEmpty} :=
  i.elim0
private def fromEmpty : T ⟶ D (P E newBase) :=
  ((fiberEquiv E oldBase aEmpty).symm emptyFamily).val ≫ map 2 2 (induced E)

example (j : Fin 2) :
    (fromEmpty ≫ map 2 2 (b E newBase) ≫ coord Base 2 2 j) PUnit.unit = emptyVal j := by
  have hb : map 2 2 (induced E) ≫ map 2 2 (b E newBase) = map 2 2 (b E oldBase) :=
    (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext (inducedBase E)))
  let s := tupleCone E oldBase
  let hs := tupleLimit E oldBase
  let z := WidePullbackCone.IsLimit.lift hs aEmpty (fun i ↦ (emptyFamily i).val)
    (fun i ↦ (emptyFamily i).property)
  have hb' : (compare E oldBase).inv ≫ map 2 2 (b E oldBase) = s.base :=
    widePullbackRingIso_inv_base 2 2 (f E oldBase) (b E oldBase) (p E oldBase)
      (condition E oldBase) (carrierLimit E oldBase) s hs
  have hz : z ≫ s.base = aEmpty := WidePullbackCone.IsLimit.lift_base hs _ _ _
  unfold fromEmpty
  rw [widePullbackRingBaseFiberEquiv_symm_val]
  change (((z ≫ (compare E oldBase).inv) ≫ map 2 2 (induced E)) ≫
    map 2 2 (b E newBase) ≫ coord Base 2 2 j) PUnit.unit = _
  rw [Category.assoc (z ≫ _), ← Category.assoc (map 2 2 (induced E)), hb,
    Category.assoc z, ← Category.assoc (compare E oldBase).inv, hb', ← Category.assoc z, hz]
  exact point_read emptyVal emptyWords j

end HigherTupleBaseFiberFactorMapTest
