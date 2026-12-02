/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.ZeroIsoNaturality

/-!
# Naturality of the identification of `H⁰` with the invariants

The square of `ContinuousCohomology.map_id_comp_zeroIso_hom`, its reassociated form, and its
value on an element.
-/

open CategoryTheory TopRep

namespace MathlibExtTest.ZeroIsoNaturality

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

example {A B : TopRep k G} (f : A ⟶ B) :
    ContinuousCohomology.map (.id G) f 0 ≫ (ContinuousCohomology.zeroIso B).hom =
      (ContinuousCohomology.zeroIso A).hom ≫ (invariantsFunctor k G).map f :=
  ContinuousCohomology.map_id_comp_zeroIso_hom f

example {A B : TopRep k G} (f : A ⟶ B) {M : TopModuleCat k}
    (h : (invariantsFunctor k G).obj B ⟶ M) :
    ContinuousCohomology.map (.id G) f 0 ≫ (ContinuousCohomology.zeroIso B).hom ≫ h =
      (ContinuousCohomology.zeroIso A).hom ≫ (invariantsFunctor k G).map f ≫ h :=
  ContinuousCohomology.map_id_comp_zeroIso_hom_assoc f h

example {A B : TopRep k G} (f : A ⟶ B) (x : continuousCohomology 0 A) :
    (ContinuousCohomology.zeroIso B).hom (ContinuousCohomology.map (.id G) f 0 x) =
      (invariantsFunctor k G).map f ((ContinuousCohomology.zeroIso A).hom x) := by
  rw [← ConcreteCategory.comp_apply, ContinuousCohomology.map_id_comp_zeroIso_hom,
    ConcreteCategory.comp_apply]

-- The identity morphism: `H⁰` of the identity corresponds to the identity of invariants.
example (A : TopRep k G) :
    ContinuousCohomology.map (.id G) (𝟙 A) 0 ≫ (ContinuousCohomology.zeroIso A).hom =
      (ContinuousCohomology.zeroIso A).hom ≫ (invariantsFunctor k G).map (𝟙 A) :=
  ContinuousCohomology.map_id_comp_zeroIso_hom (𝟙 A)

end MathlibExtTest.ZeroIsoNaturality
