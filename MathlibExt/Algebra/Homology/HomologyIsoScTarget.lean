/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact target transport of native specified-index homology comparisons

The native `homologyIsoSc'` computes complex homology using explicitly
specified previous and next indices. A functor preserving kernels and
cokernels transports this computation through the same native homology
comparisons. The original index equalities are retained; substituting them
reduces both specified short complexes to the original native short complex.
Shapes, index types and the two abelian category universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uD vD uE vE uI

namespace HomologicalComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex D c) (H : D ⥤ E) [H.Additive] [H.PreservesHomology]
  (i j k : I) (hi : c.prev j = i) (hk : c.next j = k)

local notation "KH" => (H.mapHomologicalComplex c).obj K

/-- The original specified-index homology comparison commutes with
native preserved-homology transport under an exact additive target. -/
@[reassoc]
theorem map_homologyIsoSc'_hom :
    H.map (K.homologyIsoSc' i j k hi hk).hom ≫ ((K.sc' i j k).mapHomologyIso H).inv =
      ((K.sc j).mapHomologyIso H).inv ≫ (KH.homologyIsoSc' i j k hi hk).hom := by
  subst i k
  simp only [homologyIsoSc'_eq_refl, Iso.refl_hom, Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- The same actual native maps retain the inverse specified-index comparison. -/
@[reassoc]
theorem map_homologyIsoSc'_inv :
    H.map (K.homologyIsoSc' i j k hi hk).inv ≫ ((K.sc j).mapHomologyIso H).inv =
      ((K.sc' i j k).mapHomologyIso H).inv ≫ (KH.homologyIsoSc' i j k hi hk).inv := by
  subst i k
  simp only [homologyIsoSc'_eq_refl, Iso.refl_inv, Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- Exact target transport preserves the complete native specified-index
homology isomorphism, with the same original neighboring indices. -/
theorem map_homologyIsoSc'_iso :
    H.mapIso (K.homologyIsoSc' i j k hi hk) ≪≫ ((K.sc' i j k).mapHomologyIso H).symm =
      ((K.sc j).mapHomologyIso H).symm ≪≫ KH.homologyIsoSc' i j k hi hk := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom] using
    map_homologyIsoSc'_hom K H i j k hi hk

end HomologicalComplex
