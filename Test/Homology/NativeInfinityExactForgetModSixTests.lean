/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityModSixTests
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Subobject

/-! # Exact forgetful transport of the original nonmonic ZMod-six infinity map

The native forgetful functor from integer modules to abelian groups preserves
the stated small limits and colimits. Its actual mapped native spectral
sequence therefore has the canonical infinity comparison. The original
nonzero multiplication-by-two map remains nonzero and nonmonic in the actual
mapped infinity page. Its coefficient readout is the mapped original readout.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.NativeInfinityExactForgetModSix

open CategoryTheory.SpectralSequence.NativeInfinityModSix

/-- The actual native exact forgetful functor on the original coefficient category. -/
abbrev coefficientForget : C ⥤ AddCommGrpCat.{0} :=
  forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

local instance : coefficientForget.PreservesZeroMorphisms where
  map_zero X Y := rfl

/-- The actual mapped native sequence uses the existing canonical target construction. -/
abbrev mappedOriginalSequence :
    SpectralSequence AddCommGrpCat.{0} (fun _ => ComplexShape.up ℕ) 0 :=
  coefficientForget.mapSpectralSequence originalSequence

/-- The actual mapped original nonidentity coefficient morphism. -/
abbrev mappedTwoMap : mappedOriginalSequence ⟶ mappedOriginalSequence :=
  coefficientForget.mapSpectralSequenceMap originalTwoMap

/-- The comparison is earned from the native exact forgetful preservation instances. -/
def infinityComparison :
    coefficientForget.obj (nativeInfinityPage originalSequence 0) ≅
      nativeInfinityPage mappedOriginalSequence 0 :=
  nativeTargetInfinityIso coefficientForget originalSequence 0

/-- The actual mapped coefficient readout retains the original coefficient object. -/
def mappedReadout :
    nativeInfinityPage mappedOriginalSequence 0 ≅ coefficientForget.obj coefficient :=
  infinityComparison.symm ≪≫ coefficientForget.mapIso infinityReadout

/-- The original coefficient map is the actual mapped infinity map through the comparison. -/
theorem mappedTwoMap_naturality :
    coefficientForget.map (nativeInfinityMap originalTwoMap 0) ≫ infinityComparison.hom =
      infinityComparison.hom ≫ nativeInfinityMap mappedTwoMap 0 :=
  nativeTargetInfinityIso_naturality coefficientForget originalTwoMap 0

/-- The mapped native infinity morphism has the same original scalar-two coefficient readout. -/
theorem mappedTwoMap_readout :
    nativeInfinityMap mappedTwoMap 0 ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo := by
  simp only [mappedReadout, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  change nativeInfinityMap mappedTwoMap 0 ≫
      (nativeTargetInfinityIso coefficientForget originalSequence 0).inv ≫
        coefficientForget.map infinityReadout.hom =
    (nativeTargetInfinityIso coefficientForget originalSequence 0).inv ≫
      coefficientForget.map infinityReadout.hom ≫ coefficientForget.map scalarTwo
  rw [nativeTargetInfinityIso_inv_naturality_assoc, ← coefficientForget.map_comp,
    infinityTwoMap_readout, coefficientForget.map_comp]

/-- The original nonzero infinity morphism remains nonzero
after actual exact forgetful transport. -/
theorem mappedTwoMap_ne_zero : nativeInfinityMap mappedTwoMap 0 ≠ 0 := by
  intro h
  have hh := mappedTwoMap_naturality
  rw [h, comp_zero] at hh
  have hf : coefficientForget.map (nativeInfinityMap originalTwoMap 0) = 0 :=
    zero_of_comp_mono infinityComparison.hom hh
  apply infinityTwoMap_ne_zero
  apply coefficientForget.map_injective
  simpa only [coefficientForget.map_zero] using hf

/-- The nonmonic original infinity map remains nonmonic in the actual mapped native sequence. -/
theorem mappedTwoMap_not_mono : ¬ Mono (nativeInfinityMap mappedTwoMap 0) := by
  intro h
  letI := h
  have hf : coefficientForget.map (nativeInfinityMap originalTwoMap 0) =
      infinityComparison.hom ≫ nativeInfinityMap mappedTwoMap 0 ≫ infinityComparison.inv := by
    calc
      _ = (coefficientForget.map (nativeInfinityMap originalTwoMap 0) ≫
          infinityComparison.hom) ≫ infinityComparison.inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [mappedTwoMap_naturality, Category.assoc]
  letI : Mono (coefficientForget.map (nativeInfinityMap originalTwoMap 0)) := by
    rw [hf]
    infer_instance
  have hm : Mono (nativeInfinityMap originalTwoMap 0) := by
    constructor
    intro Z f g w
    apply coefficientForget.map_injective
    apply (cancel_mono (coefficientForget.map (nativeInfinityMap originalTwoMap 0))).1
    simpa only [coefficientForget.map_comp] using
      congrArg
        (fun m : Z ⟶ nativeInfinityPage originalSequence 0 => coefficientForget.map m) w
  exact infinityTwoMap_not_mono hm

/-- The actual mapped nonzero morphism is also not an infinity isomorphism. -/
theorem mappedTwoMap_not_isIso : ¬ IsIso (nativeInfinityMap mappedTwoMap 0) := by
  intro h
  letI := h
  exact mappedTwoMap_not_mono (inferInstance : Mono (nativeInfinityMap mappedTwoMap 0))

example : nativeInfinityMap mappedTwoMap 0 ≠ 0 :=
  mappedTwoMap_ne_zero

example : ¬ Mono (nativeInfinityMap mappedTwoMap 0) :=
  mappedTwoMap_not_mono

example : ¬ IsIso (nativeInfinityMap mappedTwoMap 0) :=
  mappedTwoMap_not_isIso

example :
    nativeInfinityMap mappedTwoMap 0 ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo :=
  mappedTwoMap_readout

end CategoryTheory.SpectralSequence.NativeInfinityExactForgetModSix

