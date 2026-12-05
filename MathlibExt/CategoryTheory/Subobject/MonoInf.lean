/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Nonempty intersections under a subobject embedding

Post-composition with a monomorphism preserves a nonempty infimum of
subobjects. The range is the interval below the mono's image. No claim
is made for the empty infimum, whose image is the mono's image rather
than the whole target.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C]
variable {X Y : C} (j : X ⟶ Y) [Mono j]

/-- The mapped subobject is represented by the original inclusion followed by j. -/
theorem map_eq_mk_arrow (U : Subobject X) :
    (map j).obj U = mk (U.arrow ≫ j) := by
  calc
    (map j).obj U = (map j).obj (mk U.arrow) :=
      congrArg (map j).obj (mk_arrow U).symm
    _ = mk (U.arrow ≫ j) := map_mk _ _

/-- Every image under j lies in the actual interval below mk j. -/
theorem map_le_mk (U : Subobject X) : (map j).obj U ≤ mk j := by
  rw [map_eq_mk_arrow]
  exact mk_le_mk_of_comm U.arrow rfl

/-- The underlying image object is isomorphic to the source subobject,
with its actual inclusion transported by j. -/
def mappedSubobjectUnderlyingIso (U : Subobject X) :
    ((map j).obj U : C) ≅ (U : C) :=
  eqToIso (congrArg (fun V : Subobject Y => (V : C)) (map_eq_mk_arrow j U)) ≪≫
    underlyingIso (U.arrow ≫ j)

@[reassoc]
theorem mappedSubobjectUnderlyingIso_hom_arrow (U : Subobject X) :
    (mappedSubobjectUnderlyingIso j U).hom ≫ (U.arrow ≫ j) = ((map j).obj U).arrow := by
  change ((eqToIso (congrArg (fun V : Subobject Y => (V : C))
      (map_eq_mk_arrow j U))).hom ≫ (underlyingIso (U.arrow ≫ j)).hom) ≫
        (U.arrow ≫ j) = _
  rw [Category.assoc, underlyingIso_hom_comp_eq_mk]
  exact arrow_congr _ _ (map_eq_mk_arrow j U)

@[reassoc]
theorem mappedSubobjectUnderlyingIso_inv_arrow (U : Subobject X) :
    (mappedSubobjectUnderlyingIso j U).inv ≫ ((map j).obj U).arrow = U.arrow ≫ j := by
  rw [← mappedSubobjectUnderlyingIso_hom_arrow j U, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

variable [HasPullbacks C] [LocallySmall.{w} C] [WellPowered.{w} C]
  [HasWidePullbacks.{w} C]

/-- A nonempty infimum of mapped subobjects stays below the actual mono image. -/
theorem iInf_map_le_mk {ι : Sort t} [Nonempty ι] (U : ι → Subobject X) :
    (⨅ i, (map j).obj (U i)) ≤ mk j := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (iInf_le (fun i => (map j).obj (U i)) i).trans (map_le_mk j (U i))

/-- Mapping by a mono preserves arbitrary nonempty infima.
This uses the native map/pullback adjunction and its mono reciprocity. -/
theorem map_iInf_of_nonempty {ι : Sort t} [Nonempty ι] (U : ι → Subobject X) :
    (map j).obj (⨅ i, U i) = ⨅ i, (map j).obj (U i) := by
  let A := ⨅ i, (map j).obj (U i)
  have hA : A ≤ mk j := iInf_map_le_mk j U
  have hpb : (map j).obj ((pullback j).obj A) = A ⊓ mk j := by
    change (map (MonoOver.mk j).arrow).obj
      ((pullback (MonoOver.mk j).arrow).obj A) = _
    rw [← inf_eq_map_pullback', inf_comm]
    rfl
  apply le_antisymm
  · exact le_iInf (fun i => (mapPullbackAdj j).gc.monotone_l (iInf_le U i))
  · have h : (pullback j).obj A ≤ ⨅ i, U i := by
      apply le_iInf
      intro i
      have h' := (mapPullbackAdj j).gc.monotone_u
        (iInf_le (fun i => (map j).obj (U i)) i)
      simpa only [pullback_map_self] using h'
    have h' := (mapPullbackAdj j).gc.monotone_l h
    simpa only [hpb, inf_of_le_left hA] using h'

/-- The nonempty infimum equality has an actual underlying-object isomorphism. -/
def monoInfImageIso {ι : Sort t} [Nonempty ι] (U : ι → Subobject X) :
    ((⨅ i, U i : Subobject X) : C) ≅ ((⨅ i, (map j).obj (U i) : Subobject Y) : C) :=
  (mappedSubobjectUnderlyingIso j (⨅ i, U i)).symm ≪≫
    eqToIso (congrArg (fun V : Subobject Y => (V : C)) (map_iInf_of_nonempty j U))

/-- The infimum comparison preserves the actual ambient inclusion. -/
@[reassoc]
theorem monoInfImageIso_hom_arrow {ι : Sort t} [Nonempty ι] (U : ι → Subobject X) :
    (monoInfImageIso j U).hom ≫ (⨅ i, (map j).obj (U i)).arrow =
      (⨅ i, U i).arrow ≫ j := by
  change ((mappedSubobjectUnderlyingIso j (⨅ i, U i)).inv ≫
    (eqToIso (congrArg (fun V : Subobject Y => (V : C))
      (map_iInf_of_nonempty j U))).hom) ≫ (⨅ i, (map j).obj (U i)).arrow = _
  rw [Category.assoc]
  have he := arrow_congr _ _ (map_iInf_of_nonempty j U)
  rw [he]
  exact mappedSubobjectUnderlyingIso_inv_arrow j (⨅ i, U i)

/-- When general image functors exist, the same equation holds for Subobject.exists j. -/
theorem exists_iInf_of_mono_of_nonempty [HasImages C] {ι : Sort t} [Nonempty ι]
    (U : ι → Subobject X) :
    («exists» j).obj (⨅ i, U i) = ⨅ i, («exists» j).obj (U i) := by
  simp only [exists_iso_map]
  exact map_iInf_of_nonempty j U

end CategoryTheory.Subobject
