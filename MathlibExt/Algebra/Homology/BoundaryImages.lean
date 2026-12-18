/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Outgoing boundaries and cycle kernels

For any complex shape, outgoing boundary images are functorial in complex maps.
The kernel of an outgoing differential identifies with the chosen cycles object.
The constructions retain independent object, morphism, and index universes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}

/-- The image of the outgoing differential from degree `j`. -/
noncomputable abbrev boundaryFrom (L : HomologicalComplex C c) (j : ι) : C :=
  image (L.dFrom j)

/-- The map on outgoing boundary images induced by a complex map. -/
noncomputable def boundaryFromMap {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    L.boundaryFrom j ⟶ L'.boundaryFrom j :=
  image.map (f.sqFrom j)

@[reassoc (attr := simp)]
theorem boundaryFromMap_ι {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    boundaryFromMap f j ≫ image.ι (L'.dFrom j) =
      image.ι (L.dFrom j) ≫ f.next j := by
  exact image.map_ι (f.sqFrom j)

@[reassoc (attr := simp)]
theorem factor_boundaryFromMap {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι) :
    factorThruImage (L.dFrom j) ≫ boundaryFromMap f j =
      f.f j ≫ factorThruImage (L'.dFrom j) := by
  exact image.factor_map (f.sqFrom j)

@[simp]
theorem boundaryFromMap_id (L : HomologicalComplex C c) (j : ι) :
    boundaryFromMap (𝟙 L) j = 𝟙 _ := by
  change image.map (Hom.sqFrom (𝟙 L) j) = 𝟙 _
  rw [Hom.sqFrom_id, image.map_id]

@[reassoc, simp]
theorem boundaryFromMap_comp {L L' L'' : HomologicalComplex C c}
    (f : L ⟶ L') (g : L' ⟶ L'') (j : ι) :
    boundaryFromMap (f ≫ g) j =
      boundaryFromMap f j ≫ boundaryFromMap g j := by
  change image.map ((f ≫ g).sqFrom j) =
    image.map (f.sqFrom j) ≫ image.map (g.sqFrom j)
  rw [Hom.sqFrom_comp, image.map_comp]

/-- The chosen kernel of the outgoing differential identifies canonically
with the selected cycles object. -/
noncomputable def kernelDFromIsoCycles (L : HomologicalComplex C c) (j : ι) :
    kernel (L.dFrom j) ≅ L.cycles j :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (L.dFrom j))
    (L.cyclesIsKernel j _ rfl)

@[reassoc (attr := simp)]
theorem kernelDFromIsoCycles_hom_iCycles
    (L : HomologicalComplex C c) (j : ι) :
    (L.kernelDFromIsoCycles j).hom ≫ L.iCycles j =
      kernel.ι (L.dFrom j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (kernelIsKernel (L.dFrom j)) (L.cyclesIsKernel j _ rfl)
      WalkingParallelPair.zero

end HomologicalComplex

end
