/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Native homology coefficient comparisons and quotient projections

The homology comparison is the inverse of Mathlib's canonical mapped-homology
isomorphism. Its equation with the native homology inclusion follows from the
mapped right homology data, and its equation with the opcycle projection follows
from the same native cokernel data.

For a cochain complex whose differential from degree one is zero, the native
homology inclusion is invertible. The resulting projection from its actual
degree-one object to H¹ is epimorphic and commutes with actual cochain maps and
exact coefficient transport. These projection equations will determine maps on
the native shifted-cone cohomology without supplying a desired output map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  (S : ShortComplex C)

/-- The original mapped right-homology cokernel gives the actual opcycle
coefficient projection equation. -/
@[reassoc]
theorem map_pOpcycles_mapOpcyclesIso_inv :
    F.map S.pOpcycles ≫ (S.mapOpcyclesIso F).inv = (S.map F).pOpcycles :=
  (S.rightHomologyData.map F).p_comp_opcyclesIso_inv

/-- The native mapped homology isomorphism agrees with the actual homology
inclusion and the native opcycle comparison. -/
@[reassoc]
theorem mapHomologyIso_inv_homologyι :
    (S.mapHomologyIso F).inv ≫ (S.map F).homologyι =
      F.map S.homologyι ≫ (S.mapOpcyclesIso F).inv := by
  rw [← S.mapHomologyIso'_eq_mapHomologyIso F]
  change F.map S.rightHomologyData.homologyIso.hom ≫
      (S.rightHomologyData.map F).homologyIso.inv ≫ (S.map F).homologyι = _
  rw [(S.rightHomologyData.map F).homologyIso_inv_comp_homologyι]
  calc
    _ = F.map (S.rightHomologyData.homologyIso.hom ≫ S.rightHomologyData.ι) ≫
        (S.rightHomologyData.map F).opcyclesIso.inv := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (S.homologyι ≫ S.rightHomologyData.opcyclesIso.hom) ≫
        (S.rightHomologyData.map F).opcyclesIso.inv := by
      rw [S.rightHomologyData.homologyIso_hom_comp_ι]
    _ = F.map S.homologyι ≫ F.map S.rightHomologyData.opcyclesIso.hom ≫
        (S.rightHomologyData.map F).opcyclesIso.inv := by rw [F.map_comp, Category.assoc]
    _ = _ := by
      rw [RightHomologyData.mapOpcyclesIso_eq S.rightHomologyData F,
        Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]; rfl

end CategoryTheory.ShortComplex

namespace HomologicalComplex.NativeCoefficientHomology

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]

/-- The original native exact-coefficient homology isomorphism, with its hom
pointing from coefficient homology to homology of the coefficient complex. -/
def iso (K : HomologicalComplex C c) (i : ι) :
    F.obj (K.homology i) ≅ ((F.mapHomologicalComplex c).obj K).homology i :=
  ((K.sc i).mapHomologyIso F).symm

/-- Its hom uses the original canonical mapped-homology inverse. -/
@[simp]
theorem iso_hom (K : HomologicalComplex C c) (i : ι) :
    (iso F K i).hom = ((K.sc i).mapHomologyIso F).inv := rfl

/-- Naturality is the native mapped-homology naturality for the original map. -/
@[reassoc]
theorem iso_hom_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι) :
    F.map (homologyMap φ i) ≫ (iso F L i).hom =
      (iso F K i).hom ≫ homologyMap ((F.mapHomologicalComplex c).map φ) i :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor C c i).map φ) F

/-- The original native homology inclusion fixes the coefficient isomorphism's map. -/
@[reassoc]
theorem iso_hom_homologyι (K : HomologicalComplex C c) (i : ι) :
    (iso F K i).hom ≫ ((F.mapHomologicalComplex c).obj K).homologyι i =
      F.map (K.homologyι i) ≫ ((K.sc i).mapOpcyclesIso F).inv :=
  ShortComplex.mapHomologyIso_inv_homologyι F (K.sc i)

/-- Natural transformations of exact coefficient functors act through the
actual native map of coefficient complexes. -/
@[reassoc]
theorem iso_coefficient_naturality (G : C ⥤ D) [G.PreservesZeroMorphisms]
    [G.PreservesHomology] (τ : F ⟶ G) (K : HomologicalComplex C c) (i : ι) :
    τ.app (K.homology i) ≫ (iso G K i).hom =
      (iso F K i).hom ≫ homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i := by
  change _ = ((K.sc i).mapHomologyIso F).inv ≫
    ShortComplex.homologyMap ((K.sc i).mapNatTrans τ)
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]; rfl

end HomologicalComplex.NativeCoefficientHomology

namespace CochainComplex.NativeHomologyOne

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The native homology-to-opcycles isomorphism when the actual next
differential vanishes. -/
abbrev opcyclesIso (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    K.homology 1 ≅ K.opcycles 1 :=
  K.isoHomologyι (i := 1) (j := 2) ((ComplexShape.up ℤ).next_eq' (by rfl)) hK

/-- The actual degree-one quotient map to homology. -/
def π (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) : K.X 1 ⟶ K.homology 1 :=
  K.pOpcycles 1 ≫ (opcyclesIso K hK).inv

/-- The original opcycle projection is recovered by the native homology inclusion. -/
@[reassoc]
theorem π_homologyι (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    π K hK ≫ K.homologyι 1 = K.pOpcycles 1 := by
  rw [π, Category.assoc, HomologicalComplex.isoHomologyι_inv_hom_id, Category.comp_id]

instance π_epi (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) : Epi (π K hK) := by
  dsimp only [π]
  infer_instance

/-- The original native opcycle cokernel comparison. -/
def opcyclesCokernelIso (K : CochainComplex C ℤ) :
    K.opcycles 1 ≅ cokernel (K.d 0 1) :=
  IsColimit.coconePointUniqueUpToIso
    (K.opcyclesIsCokernel (i := 0) (j := 1) ((ComplexShape.up ℤ).prev_eq' (by rfl)))
    (cokernelIsCokernel (K.d 0 1))

/-- Its projection is the original native differential cokernel quotient. -/
@[reassoc]
theorem pOpcycles_cokernelIso_hom (K : CochainComplex C ℤ) :
    K.pOpcycles 1 ≫ (opcyclesCokernelIso K).hom = cokernel.π (K.d 0 1) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (K.opcyclesIsCokernel (i := 0) (j := 1) ((ComplexShape.up ℤ).prev_eq' (by rfl)))
    (cokernelIsCokernel (K.d 0 1)) WalkingParallelPair.one

/-- Vanishing of the actual next differential identifies H¹ with the original
differential cokernel through its native homology inclusion and opcycles. -/
def cokernelIso (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    K.homology 1 ≅ cokernel (K.d 0 1) :=
  opcyclesIso K hK ≪≫ opcyclesCokernelIso K

/-- The constructed native H¹ comparison retains the literal cokernel quotient. -/
@[reassoc]
theorem π_cokernelIso_hom (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    π K hK ≫ (cokernelIso K hK).hom = cokernel.π (K.d 0 1) := by
  change π K hK ≫ K.homologyι 1 ≫ (opcyclesCokernelIso K).hom = _
  rw [π_homologyι_assoc, pOpcycles_cokernelIso_hom]

/-- The quotient is natural under actual cochain maps; no chosen map on
homology models is substituted for the native homology map. -/
@[reassoc]
theorem π_naturality {K L : CochainComplex C ℤ} (hK : K.d 1 2 = 0) (hL : L.d 1 2 = 0)
    (φ : K ⟶ L) : π K hK ≫ homologyMap φ 1 = φ.f 1 ≫ π L hL := by
  apply (cancel_mono (L.homologyι 1)).1
  calc
    _ = π K hK ≫ K.homologyι 1 ≫ opcyclesMap φ 1 := by
      rw [Category.assoc, homologyι_naturality]
    _ = K.pOpcycles 1 ≫ opcyclesMap φ 1 := by rw [π_homologyι_assoc]
    _ = φ.f 1 ≫ L.pOpcycles 1 := p_opcyclesMap φ 1
    _ = _ := by rw [Category.assoc, π_homologyι]

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]

theorem mapped_next_zero (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0 := by
  change F.map (K.d 1 2) = 0
  rw [hK, F.map_zero]

/-- The native exact-coefficient homology isomorphism sends the mapped actual
degree-one quotient to the actual quotient of the mapped complex. -/
@[reassoc]
theorem map_π_iso_hom (K : CochainComplex C ℤ) (hK : K.d 1 2 = 0) :
    F.map (π K hK) ≫ (NativeCoefficientHomology.iso F K 1).hom =
      π ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (mapped_next_zero F K hK) := by
  apply (cancel_mono (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyι 1)).1
  calc
    _ = F.map (π K hK) ≫ F.map (K.homologyι 1) ≫ ((K.sc 1).mapOpcyclesIso F).inv := by
      rw [Category.assoc, NativeCoefficientHomology.iso_hom_homologyι]
    _ = F.map (π K hK ≫ K.homologyι 1) ≫ ((K.sc 1).mapOpcyclesIso F).inv := by
      rw [F.map_comp, Category.assoc]
    _ = F.map (K.pOpcycles 1) ≫ ((K.sc 1).mapOpcyclesIso F).inv := by rw [π_homologyι]
    _ = ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).pOpcycles 1 :=
      ShortComplex.map_pOpcycles_mapOpcyclesIso_inv F (K.sc 1)
    _ = _ := by rw [π_homologyι]

end Coefficients

end CochainComplex.NativeHomologyOne
