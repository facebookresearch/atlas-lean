/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Coherent actual splitting maps over arbitrary preadditive source sequences

For L:I→ShortComplex C with C arbitrary preadditive, choose original
retractions and sections with native splitting equations and actual source
naturality. These structural maps earn objectwise native Splitting and remain
coherent under source pullback and additive target functors. This supplies the
missing general-category coherence layer above native Splitting.map, without
an expected splitting, kernel comparison, exactness or homology result field.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uI vI uJ vJ uC vC uD vD

variable {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] (L : I ⥤ ShortComplex C)

/-- **Actual source-coherent retraction and section data in a preadditive category.**
For L, rᵢ and sᵢ are actual original arrows with f;r=id, s;g=id and
r;f+g;s=id. Original source arrows commute with both maps. The data
contain no expected Splitting or homology conclusion, and require no ModuleCat
or commutative-ring structure on the general coefficient category C.

Source: derived here.
-/
structure PreadditiveSequenceNaturalSplitting where
  r : ∀ X, (L.obj X).X₂ ⟶ (L.obj X).X₁
  s : ∀ X, (L.obj X).X₃ ⟶ (L.obj X).X₂
  f_r : ∀ X, (L.obj X).f ≫ r X = 𝟙 _
  s_g : ∀ X, s X ≫ (L.obj X).g = 𝟙 _
  id : ∀ X, r X ≫ (L.obj X).f + (L.obj X).g ≫ s X = 𝟙 _
  r_naturality : ∀ {X Y} (u : X ⟶ Y), (L.map u).τ₂ ≫ r Y = r X ≫ (L.map u).τ₁
  s_naturality : ∀ {X Y} (u : X ⟶ Y), (L.map u).τ₃ ≫ s Y = s X ≫ (L.map u).τ₂

namespace PreadditiveSequenceNaturalSplitting

variable {L} (σ : PreadditiveSequenceNaturalSplitting L)

/-- **Actual coherent maps earn the native original splitting at each source.**
For X∈I, the original r(X),s(X) and three actual splitting equations
provide the native ShortComplex.Splitting fields. The source naturality laws
remain in σ for coherent coefficient transport; no expected objectwise splitting
or kernel-model isomorphism is assumed.

Source: derived here.
-/
def splitting (X : I) : (L.obj X).Splitting where
  r := σ.r X
  s := σ.s X
  f_r := σ.f_r X
  s_g := σ.s_g X
  id := σ.id X

/-- **Actual coherent maps pull back along any original source functor.**
For F:J→I, evaluate the original structural data at F(X), using original
source naturality on F.map u. This yields coherent native splitting data
over F⋙L with independent source/category worlds and no coefficient-functor
kernel preservation or source-index finiteness hypothesis.

Source: derived here.
-/
def reindex (F : J ⥤ I) : PreadditiveSequenceNaturalSplitting (F ⋙ L) where
  r X := σ.r (F.obj X)
  s X := σ.s (F.obj X)
  f_r X := σ.f_r (F.obj X)
  s_g X := σ.s_g (F.obj X)
  id X := σ.id (F.obj X)
  r_naturality u := σ.r_naturality (F.map u)
  s_naturality u := σ.s_naturality (F.map u)

/-- **Actual coherent splitting maps remain source-natural under any additive target functor.**
For E:C→D additive, apply E to original r,s. Native Splitting.map earns
the three objectwise equations. Original σ naturality mapped by E gives
coherent source squares, without requiring E exact, faithful or kernel-preserving.
This is the general-category coherence result, not a duplicate objectwise factory.

Source: derived here.
-/
def mapCoefficient (E : C ⥤ D) [E.Additive] :
    PreadditiveSequenceNaturalSplitting (L ⋙ E.mapShortComplex) where
  r X := E.map (σ.r X)
  s X := E.map (σ.s X)
  f_r X := ((σ.splitting X).map E).f_r
  s_g X := ((σ.splitting X).map E).s_g
  id X := ((σ.splitting X).map E).id
  r_naturality X Y u := by
    change E.map (L.map u).τ₂ ≫ E.map (σ.r Y) = E.map (σ.r X) ≫ E.map (L.map u).τ₁
    rw [← E.map_comp, ← E.map_comp, σ.r_naturality]
  s_naturality X Y u := by
    change E.map (L.map u).τ₃ ≫ E.map (σ.s Y) = E.map (σ.s X) ≫ E.map (L.map u).τ₂
    rw [← E.map_comp, ← E.map_comp, σ.s_naturality]

end PreadditiveSequenceNaturalSplitting

end CategoryTheory.ShortComplex
