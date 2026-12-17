/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of exact-functor homology boundaries

An exact functor between abelian categories carries the connecting morphism of a short exact
sequence of complexes through the canonical homology comparison. The basic comparison is
`ShortExact.delta_mapFunctor`. Its inverse comparison and a subsequent map of short exact
sequences give the naturality square below. Objectwise isomorphisms conjugate the same original
connecting morphisms. Exactness of the image sequence is derived from the functor's hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.ShortExact

/-- The original forward comparison intertwines the actual connecting map under an exact functor. -/
theorem mapHomologyFunctorIso_hom_δ
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    (hSF : (S.map (F.mapHomologicalComplex c)).ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (HomologicalComplex.mapHomologyFunctorIso (c := c) i F).hom.app S.X₃ ≫
        F.map (hS.δ i j hij) =
      hSF.δ i j hij ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := c) j F).hom.app S.X₁ := by
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  let e₃ := (HomologicalComplex.mapHomologyFunctorIso (c := c) i F).app S.X₃
  let e₁ := (HomologicalComplex.mapHomologyFunctorIso (c := c) j F).app S.X₁
  have h : e₃.inv ≫ hSF.δ i j hij ≫ e₁.hom = F.map (hS.δ i j hij) :=
    hS.delta_mapFunctor F i j hij
  change e₃.hom ≫ F.map (hS.δ i j hij) = hSF.δ i j hij ≫ e₁.hom
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse homology comparison intertwines the connecting morphism of a
short exact sequence with the image of its connecting morphism. -/
theorem mapHomologyFunctorIso_inv_δ
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    (hSF : (S.map (F.mapHomologicalComplex c)).ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    (HomologicalComplex.mapHomologyFunctorIso (c := c) i F).inv.app S.X₃ ≫
        hSF.δ i j hij =
      F.map (hS.δ i j hij) ≫
        (HomologicalComplex.mapHomologyFunctorIso (c := c) j F).inv.app S.X₁ := by
  let eSource := (HomologicalComplex.mapHomologyFunctorIso (c := c) i F).app S.X₃
  let eTarget := (HomologicalComplex.mapHomologyFunctorIso (c := c) j F).app S.X₁
  have h := mapHomologyFunctorIso_hom_δ F hS hSF i j hij
  change eSource.hom ≫ F.map (hS.δ i j hij) =
    hSF.δ i j hij ≫ eTarget.hom at h
  change eSource.inv ≫ hSF.δ i j hij =
    F.map (hS.δ i j hij) ≫ eTarget.inv
  apply (cancel_epi eSource.hom).mp
  calc
    eSource.hom ≫ (eSource.inv ≫ hSF.δ i j hij) =
        hSF.δ i j hij := by
      rw [Iso.hom_inv_id_assoc]
    _ = (hSF.δ i j hij ≫ eTarget.hom) ≫ eTarget.inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (eSource.hom ≫ F.map (hS.δ i j hij)) ≫ eTarget.inv := by
      rw [h]
    _ = eSource.hom ≫
        (F.map (hS.δ i j hij) ≫ eTarget.inv) := by
      rw [Category.assoc]

/-- Let `C,D` be abelian and let `F` preserve zero morphisms, finite limits and finite
colimits. For a short exact sequence `S` of complexes and a map `φ : F(S) → T` to a short
exact sequence, the inverse homology comparisons give the naturality square between
`F(δ_S)` and `δ_T`. Short exactness of `F(S)` is derived from exactness of `F`. -/
theorem mapHomologyFunctorIso_inv_comp_δ_naturality
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {S : ShortComplex (HomologicalComplex C c)}
    {T : ShortComplex (HomologicalComplex D c)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S.map (F.mapHomologicalComplex c) ⟶ T)
    (i j : ι) (hij : c.Rel i j) :
    ((HomologicalComplex.mapHomologyFunctorIso (c := c) i F).inv.app S.X₃ ≫
        HomologicalComplex.homologyMap φ.τ₃ i) ≫
      hT.δ i j hij =
    F.map (hS.δ i j hij) ≫
      ((HomologicalComplex.mapHomologyFunctorIso (c := c) j F).inv.app S.X₁ ≫
        HomologicalComplex.homologyMap φ.τ₁ j) := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have hNat := HomologicalComplex.HomologySequence.δ_naturality
    φ (hS.map_of_exact (F.mapHomologicalComplex c)) hT i j hij
  simp only [Category.assoc]
  rw [← hNat, ← hS.delta_mapFunctor F i j hij]
  simp only [Iso.app_hom, Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- In an abelian category `C`, let `e : S ≅ T` be an isomorphism
of short exact sequences of complexes of shape `c`. For `c.Rel i j`,
the boundaries satisfy `δ_S = H_i(e₃) ≫ δ_T ≫ H_j(e₁⁻¹)`. -/
theorem δ_eq_comp_of_iso
    {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι}
    {S T : ShortComplex (HomologicalComplex C c)}
    (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    hS.δ i j hij =
      HomologicalComplex.homologyMap e.hom.τ₃ i ≫ hT.δ i j hij ≫
        HomologicalComplex.homologyMap e.inv.τ₁ j := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    e.hom hS hT i j hij
  rw [← Category.assoc, ← h, Category.assoc,
    ← HomologicalComplex.homologyMap_comp]
  have he : e.hom.τ₁ ≫ e.inv.τ₁ = 𝟙 _ :=
    congrArg (fun f : S ⟶ S => f.τ₁) e.hom_inv_id
  rw [he, HomologicalComplex.homologyMap_id, Category.comp_id]

/-- In an abelian category `C`, let `e : S ≅ T` be an isomorphism
of short exact sequences of complexes of shape `c`. For `c.Rel i j`,
the inverse conjugation formula is
`δ_T = H_i(e₃⁻¹) ≫ δ_S ≫ H_j(e₁)`. -/
theorem δ_eq_comp_of_iso_inv
    {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι}
    {S T : ShortComplex (HomologicalComplex C c)}
    (e : S ≅ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    hT.δ i j hij =
      HomologicalComplex.homologyMap e.inv.τ₃ i ≫ hS.δ i j hij ≫
        HomologicalComplex.homologyMap e.hom.τ₁ j := by
  simpa using δ_eq_comp_of_iso e.symm hT hS i j hij
end CategoryTheory.ShortComplex.ShortExact
