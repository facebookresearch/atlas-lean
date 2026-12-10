/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Native homology and an adjacent differential cokernel

When the original outgoing short-complex map is zero, native homology is
the cokernel of the actual incoming adjacent differential. The chosen
predecessor is transported by the original shape relation. The isomorphism
retains the cycle-class projection and is natural for actual complex maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  (T : HomologicalComplex C c) (i j : ι) (hij : c.Rel i j)
  (hg : (T.sc j).g = 0)

private def incomingCokernelIso : cokernel (T.dTo j) ≅ cokernel (T.d i j) :=
  cokernel.mapIso _ _ (T.xPrevIso hij) (Iso.refl _) (by
    simpa only [Iso.refl_hom, Category.comp_id] using T.dTo_eq hij)

private theorem incomingCokernelIso_projection :
    cokernel.π (T.dTo j) ≫ (incomingCokernelIso T i j hij).hom = cokernel.π (T.d i j) := by
  simp only [incomingCokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc,
    Iso.refl_hom, Category.id_comp]

def homologyIsoCokernelOfZeroOutgoing : T.homology j ≅ cokernel (T.d i j) :=
  (ShortComplex.LeftHomologyData.ofHasCokernel (T.sc j) hg).homologyIso ≪≫
    incomingCokernelIso T i j hij

@[reassoc]
theorem homologyIsoCokernelOfZeroOutgoing_projection :
    T.homologyπ j ≫ (homologyIsoCokernelOfZeroOutgoing T i j hij hg).hom =
      T.iCycles j ≫ cokernel.π (T.d i j) := by
  let H := ShortComplex.LeftHomologyData.ofHasCokernel (T.sc j) hg
  have hcycles : H.cyclesIso.hom = T.iCycles j := by
    have h := H.cyclesIso_hom_comp_i
    change H.cyclesIso.hom ≫ 𝟙 (T.X j) = T.iCycles j at h
    simpa only [Category.comp_id] using h
  have hπ := ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom H
  change T.homologyπ j ≫ H.homologyIso.hom = H.cyclesIso.hom ≫ cokernel.π (T.dTo j) at hπ
  rw [hcycles] at hπ
  change T.homologyπ j ≫ (H.homologyIso.hom ≫ (incomingCokernelIso T i j hij).hom) = _
  rw [← Category.assoc, hπ, Category.assoc, incomingCokernelIso_projection]

variable {T} {U : HomologicalComplex C c} (f : T ⟶ U) (hU : (U.sc j).g = 0)

/-- This naturality law compares actual native homology maps with the
incoming differential cokernel maps; no raw-cokernel identification is assumed. -/
@[reassoc]
theorem homologyIsoCokernelOfZeroOutgoing_naturality :
    homologyMap f j ≫ (homologyIsoCokernelOfZeroOutgoing U i j hij hU).hom =
      (homologyIsoCokernelOfZeroOutgoing T i j hij hg).hom ≫
        cokernel.map (T.d i j) (U.d i j) (f.f i) (f.f j) (f.comm i j).symm := by
  apply (cancel_epi (T.homologyπ j)).1
  simp only [Category.assoc, homologyπ_naturality_assoc,
    homologyIsoCokernelOfZeroOutgoing_projection,
    homologyIsoCokernelOfZeroOutgoing_projection_assoc, cyclesMap_i_assoc,
    cokernel.map, cokernel.π_desc]

end HomologicalComplex
