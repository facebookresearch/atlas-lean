/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Naturality of the specified-neighbour homology chart

The homology chart obtained by specifying the previous and next indices
of a complex commutes with the original complex map. Substitution of
the two index equalities reduces the square to the identity-ended chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- **Specified-neighbour homology square.** The map on homology in
degree \(j\) agrees with the map of the short complexes on
\((i,j,k)\), after the two canonical charts for
\(i=\operatorname{prev}(j)\) and \(k=\operatorname{next}(j)\).

Source: derived here. -/
@[reassoc]
theorem homologyIsoSc'_naturality (φ : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k)
    [K.HasHomology j] [L.HasHomology j]
    [(K.sc' i j k).HasHomology] [(L.sc' i j k).HasHomology] :
    homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map φ) := by
  subst i
  subst k
  simpa only [homologyIsoSc'_eq_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
    using (show homologyMap φ j =
      ShortComplex.homologyMap ((shortComplexFunctor' C c (c.prev j) j (c.next j)).map φ)
      from rfl)

end HomologicalComplex
