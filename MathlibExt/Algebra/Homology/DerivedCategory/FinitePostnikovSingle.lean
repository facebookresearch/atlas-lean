/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FinitePostnikov
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Adjacent Postnikov intervals and the original cohomology object

The adjacent interval `τ≥q τ<q+1 X` has only cohomology in degree `q`.
The native truncation triangles identify that cohomology with `H^q(X)`.
Its singleton model is normalized by this actual cohomology comparison;
neither a chosen model nor a desired comparison is an input hypothesis.
-/

@[expose] public section

namespace DerivedCategory.FinitePostnikov

open CategoryTheory Category Limits Pretriangulated

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Upper truncation at `q+1` induces an isomorphism on degree `q` cohomology. -/
lemma homology_truncLTι_isIso (X : DerivedCategory C) (q : ℤ) :
    IsIso ((homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X)) := by
  let T := (TStructure.t.triangleLTGE (q + 1)).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished _ _
  have hq := T.obj₃.isZero_of_isGE (q + 1) q (by omega)
  have hp := T.obj₃.isZero_of_isGE (q + 1) (q - 1) (by omega)
  haveI : Epi ((homologyFunctor C q).map T.mor₁) :=
    (epi_homologyMap_mor₁_iff T hT q).mpr (hq.eq_of_tgt _ _)
  haveI : Mono ((homologyFunctor C q).map T.mor₁) :=
    (mono_homologyMap_mor₁_iff T hT (q - 1) q (by omega)).mpr (hp.eq_of_src _ _)
  change IsIso ((homologyFunctor C q).map T.mor₁)
  exact isIso_of_mono_of_epi _

/-- Lower truncation at `q` induces an isomorphism on degree `q` cohomology. -/
lemma homology_truncGEπ_isIso (X : DerivedCategory C) (q : ℤ) :
    IsIso ((homologyFunctor C q).map ((TStructure.t.truncGEπ q).app X)) := by
  let T := (TStructure.t.triangleLTGE q).obj X
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished _ _
  have hq := T.obj₁.isZero_of_isLE (q - 1) q (by omega)
  have hn := T.obj₁.isZero_of_isLE (q - 1) (q + 1) (by omega)
  haveI : Mono ((homologyFunctor C q).map T.mor₂) :=
    (mono_homologyMap_mor₂_iff T hT q).mpr (hq.eq_of_src _ _)
  haveI : Epi ((homologyFunctor C q).map T.mor₂) :=
    (epi_homologyMap_mor₂_iff T hT q (q + 1) (by omega)).mpr (hn.eq_of_tgt _ _)
  change IsIso ((homologyFunctor C q).map T.mor₂)
  exact isIso_of_mono_of_epi _

/-- The cohomology comparison of the adjacent interval is natural in `X`. -/
noncomputable def intervalHomologyNatIso (q : ℤ) :
    (intervalFunctor q (q + 1) ⋙ DerivedCategory.Plus.ι) ⋙ homologyFunctor C q ≅
      homologyFunctor C q := by
  let U := TStructure.t.truncLT (q + 1)
  let u : U ⋙ homologyFunctor C q ⟶ homologyFunctor C q :=
    Functor.whiskerRight (TStructure.t.truncLTι (q + 1)) (homologyFunctor C q)
  let l : U ⋙ homologyFunctor C q ⟶
      (intervalFunctor q (q + 1) ⋙ DerivedCategory.Plus.ι) ⋙ homologyFunctor C q :=
    Functor.whiskerRight (Functor.whiskerLeft U (TStructure.t.truncGEπ q))
      (homologyFunctor C q)
  haveI : ∀ X, IsIso (u.app X) := fun X ↦ homology_truncLTι_isIso X q
  haveI : ∀ X, IsIso (l.app X) := fun X ↦ homology_truncGEπ_isIso (U.obj X) q
  letI : IsIso u := NatIso.isIso_of_isIso_app u
  letI : IsIso l := NatIso.isIso_of_isIso_app l
  exact (asIso l).symm ≪≫ asIso u

/-- The original lower-truncation map followed by the interval comparison
is the original upper-truncation map on cohomology. -/
@[reassoc]
lemma intervalHomologyNatIso_π (X : DerivedCategory C) (q : ℤ) :
    (homologyFunctor C q).map ((TStructure.t.truncGEπ q).app
        ((TStructure.t.truncLT (q + 1)).obj X)) ≫
          (intervalHomologyNatIso q).hom.app X =
      (homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X) := by
  let U := TStructure.t.truncLT (q + 1)
  let l : U ⋙ homologyFunctor C q ⟶
      (intervalFunctor q (q + 1) ⋙ DerivedCategory.Plus.ι) ⋙ homologyFunctor C q :=
    Functor.whiskerRight (Functor.whiskerLeft U (TStructure.t.truncGEπ q))
      (homologyFunctor C q)
  haveI : ∀ Y, IsIso (l.app Y) := fun Y ↦ homology_truncGEπ_isIso (U.obj Y) q
  letI : IsIso l := NatIso.isIso_of_isIso_app l
  change l.app X ≫ (asIso l).inv.app X ≫
      (homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X) =
    (homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X)
  rw [NatIso.isIso_inv_app]
  change (asIso (l.app X)).hom ≫ (asIso (l.app X)).inv ≫
      (homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X) =
    (homologyFunctor C q).map ((TStructure.t.truncLTι (q + 1)).app X)
  rw [Iso.hom_inv_id_assoc]

/-- The native singleton cohomology comparison on the derived category. -/
noncomputable def singleHomologyNatIso (q : ℤ) :
    singleFunctor C q ⋙ homologyFunctor C q ≅ 𝟭 C :=
  isoWhiskerRight (singleFunctorIsoCompQ C q) (homologyFunctor C q) ≪≫
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (CochainComplex.singleFunctor C q) (homologyFunctorFactors C q) ≪≫
        HomologicalComplex.homologyFunctorSingleIso C (.up ℤ) q

/-- A derived object concentrated in degree `q` has a singleton model
whose coefficient object is its actual degree-`q` cohomology. -/
noncomputable def normalizedSingleIso (X : DerivedCategory C) (q : ℤ)
    [X.IsGE q] [X.IsLE q] : X ≅ (singleFunctor C q).obj
      ((homologyFunctor C q).obj X) := by
  let h := exists_iso_singleFunctor_obj_of_isGE_of_isLE X q
  let Y := h.choose
  let e : X ≅ (singleFunctor C q).obj Y := Classical.choice h.choose_spec
  let eH := (homologyFunctor C q).mapIso e ≪≫ (singleHomologyNatIso q).app Y
  exact e ≪≫ (singleFunctor C q).mapIso eH.symm

/-- The normalized singleton model has identity as its original
cohomology readout. -/
@[reassoc]
lemma normalizedSingleIso_homology (X : DerivedCategory C) (q : ℤ)
    [X.IsGE q] [X.IsLE q] :
    (homologyFunctor C q).map (normalizedSingleIso X q).hom ≫
      (singleHomologyNatIso q).hom.app ((homologyFunctor C q).obj X) = 𝟙 _ := by
  let h := exists_iso_singleFunctor_obj_of_isGE_of_isLE X q
  let Y := h.choose
  let e : X ≅ (singleFunctor C q).obj Y := Classical.choice h.choose_spec
  let eH := (homologyFunctor C q).mapIso e ≪≫ (singleHomologyNatIso q).app Y
  change (homologyFunctor C q).map
      (e.hom ≫ (singleFunctor C q).map eH.inv) ≫
        (singleHomologyNatIso q).hom.app ((homologyFunctor C q).obj X) = 𝟙 _
  rw [Functor.map_comp, Category.assoc, (singleHomologyNatIso q).hom.naturality,
    ← Category.assoc]
  change eH.hom ≫ eH.inv = 𝟙 _
  exact eH.hom_inv_id

/-- The adjacent Postnikov interval is the singleton of the original
`H^q(X)`, in degree `q`. -/
noncomputable def intervalIsoToSingle (X : DerivedCategory C) (q : ℤ) :
    (intervalFunctor q (q + 1)).obj X ≅ (DerivedCategory.Plus.singleFunctor C q).obj
      ((homologyFunctor C q).obj X) := by
  let W := (intervalFunctor q (q + 1)).obj X
  haveI : W.IsLE q := by
    simpa only [show q + 1 - 1 = q from by omega] using
      (inferInstance : W.IsLE (q + 1 - 1))
  let e := normalizedSingleIso W.obj q
  let r := (intervalHomologyNatIso q).app X
  exact ObjectProperty.isoMk (e ≪≫ (singleFunctor C q).mapIso r)

/-- The singleton identification preserves the original adjacent-interval
cohomology comparison. -/
@[reassoc]
lemma intervalIsoToSingle_homology (X : DerivedCategory C) (q : ℤ) :
    (homologyFunctor C q).map
        (DerivedCategory.Plus.ι.map (intervalIsoToSingle X q).hom) ≫
          (singleHomologyNatIso q).hom.app ((homologyFunctor C q).obj X) =
      (intervalHomologyNatIso q).hom.app X := by
  let W := (intervalFunctor q (q + 1)).obj X
  haveI : W.IsLE q := by
    simpa only [show q + 1 - 1 = q from by omega] using
      (inferInstance : W.IsLE (q + 1 - 1))
  let e := normalizedSingleIso W.obj q
  let r := (intervalHomologyNatIso q).app X
  change (homologyFunctor C q).map
      (e.hom ≫ (singleFunctor C q).map r.hom) ≫
        (singleHomologyNatIso q).hom.app ((homologyFunctor C q).obj X) = r.hom
  rw [Functor.map_comp, Category.assoc, (singleHomologyNatIso q).hom.naturality,
    ← Category.assoc, normalizedSingleIso_homology, Category.id_comp]

/-- In shift notation, the adjacent interval is `H^q(X)[-q]`. -/
noncomputable def intervalIsoToShiftedSingle (X : DerivedCategory C) (q : ℤ) :
    (intervalFunctor q (q + 1)).obj X ≅
      ((DerivedCategory.Plus.singleFunctor C 0).obj
        ((homologyFunctor C q).obj X))⟦-q⟧ :=
  intervalIsoToSingle X q ≪≫
    ((DerivedCategory.Plus.singleFunctors C).shiftIso (-q) q 0 (by omega)).symm.app _

end DerivedCategory.FinitePostnikov
