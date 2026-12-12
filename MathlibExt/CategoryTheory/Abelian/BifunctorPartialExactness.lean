/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorTotal
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveBifunctorExactness
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Standard exactness inputs for balanced bifunctors

The projective and injective partial-exactness classes can be supplied by
native finite-limit and finite-colimit preservation at the relevant inputs.
Exact additive postcomposition preserves both classes. Exact additive
source precomposition preserves them when it also preserves projective or
injective objects, respectively.

These instances change neither balance factory nor its original units and
resolution readers. Existing exact pre/postcomposition comparisons and
their naturality remain the canonical comparisons. Exactness alone is not
used to infer preservation of projective or injective objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u₂ v₂ uE vE uE' vE' u₁' v₁' u₂' v₂'

namespace CategoryTheory.Functor

private theorem preservesHomology_comp_of_exact
    {A : Type*} [Category* A] [Abelian A]
    {B : Type*} [Category* B] [Abelian B]
    {D : Type*} [Category* D] [Abelian D]
    (U : A ⥤ B) [U.Additive] [U.PreservesHomology]
    (V : B ⥤ D) [V.Additive] [V.PreservesHomology] :
    (U ⋙ V).PreservesHomology := by
  letI : PreservesFiniteLimits U := U.preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits U := U.preservesFiniteColimits_of_preservesHomology
  letI : PreservesFiniteLimits V := V.preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits V := V.preservesFiniteColimits_of_preservesHomology
  infer_instance

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]

/-- Standard finite exactness at projective inputs supplies the native
projective-partial homology-preservation hypotheses for balance. -/
theorem ProjectivePartialExact.of_preservesFiniteLimits_colimits
    (h₂l : ∀ P : C₁, Projective P → PreservesFiniteLimits (F.obj P))
    (h₂c : ∀ P : C₁, Projective P → PreservesFiniteColimits (F.obj P))
    (h₁l : ∀ Q : C₂, Projective Q → PreservesFiniteLimits (F.flip.obj Q))
    (h₁c : ∀ Q : C₂, Projective Q → PreservesFiniteColimits (F.flip.obj Q)) :
    ProjectivePartialExact F where
  second := fun P [hP : Projective P] => by
    letI := h₂l P hP
    letI := h₂c P hP
    infer_instance
  first := fun Q [hQ : Projective Q] => by
    letI := h₁l Q hQ
    letI := h₁c Q hQ
    infer_instance

/-- The same standard finite exactness inputs supply injective-partial
homology preservation without a right-balance isomorphism premise. -/
theorem InjectivePartialExact.of_preservesFiniteLimits_colimits
    (h₂l : ∀ I : C₁, Injective I → PreservesFiniteLimits (F.obj I))
    (h₂c : ∀ I : C₁, Injective I → PreservesFiniteColimits (F.obj I))
    (h₁l : ∀ J : C₂, Injective J → PreservesFiniteLimits (F.flip.obj J))
    (h₁c : ∀ J : C₂, Injective J → PreservesFiniteColimits (F.flip.obj J)) :
    InjectivePartialExact F where
  second := fun I [hI : Injective I] => by
    letI := h₂l I hI
    letI := h₂c I hI
    infer_instance
  first := fun J [hJ : Injective J] => by
    letI := h₁l J hJ
    letI := h₁c J hJ
    infer_instance

section Postcomposition

variable {E' : Type uE'} [Category.{vE'} E'] [Abelian E']
  (H : E ⥤ E') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact additive postcomposition preserves the projective-input
exactness class, with the original source projective objects unchanged. -/
instance projectivePartialExact_postcomposition [ProjectivePartialExact F] :
    ProjectivePartialExact (F ⋙ (whiskeringRight C₂ E E').obj H) where
  second := fun P [Projective P] => by
    letI : (F.obj P).PreservesHomology := ProjectivePartialExact.second F P
    change (F.obj P ⋙ H).PreservesHomology
    exact preservesHomology_comp_of_exact (F.obj P) H
  first := fun Q [Projective Q] => by
    letI : (F.flip.obj Q).PreservesHomology := ProjectivePartialExact.first F Q
    change (F.flip.obj Q ⋙ H).PreservesHomology
    exact preservesHomology_comp_of_exact (F.flip.obj Q) H

/-- Exact additive postcomposition also preserves the injective-input
class without altering the original injective resolutions. -/
instance injectivePartialExact_postcomposition [InjectivePartialExact F] :
    InjectivePartialExact (F ⋙ (whiskeringRight C₂ E E').obj H) where
  second := fun I [Injective I] => by
    letI : (F.obj I).PreservesHomology := InjectivePartialExact.second (F := F) I
    change (F.obj I ⋙ H).PreservesHomology
    exact preservesHomology_comp_of_exact (F.obj I) H
  first := fun J [Injective J] => by
    letI : (F.flip.obj J).PreservesHomology := InjectivePartialExact.first (F := F) J
    change (F.flip.obj J ⋙ H).PreservesHomology
    exact preservesHomology_comp_of_exact (F.flip.obj J) H

end Postcomposition

section Precomposition

variable {C₁' : Type u₁'} [Category.{v₁'} C₁'] [Abelian C₁']
  {C₂' : Type u₂'} [Category.{v₂'} C₂'] [Abelian C₂']
  (A : C₁' ⥤ C₁) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (B : C₂' ⥤ C₂) [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]

/-- Exact source precomposition preserves the projective-input class when
the source functors preserve projective objects. Exact equivalences supply
this extra structural condition through the native instance. -/
instance projectivePartialExact_precomposition [ProjectivePartialExact F]
    [A.PreservesProjectiveObjects] [B.PreservesProjectiveObjects] :
    ProjectivePartialExact (A ⋙ F ⋙ (whiskeringLeft C₂' C₂ E).obj B) where
  second := fun P [Projective P] => by
    letI : Projective (A.obj P) := inferInstance
    letI : (F.obj (A.obj P)).PreservesHomology := ProjectivePartialExact.second F _
    change (B ⋙ F.obj (A.obj P)).PreservesHomology
    exact preservesHomology_comp_of_exact B (F.obj (A.obj P))
  first := fun Q [Projective Q] => by
    letI : Projective (B.obj Q) := inferInstance
    letI : (F.flip.obj (B.obj Q)).PreservesHomology := ProjectivePartialExact.first F _
    change (A ⋙ F.flip.obj (B.obj Q)).PreservesHomology
    exact preservesHomology_comp_of_exact A (F.flip.obj (B.obj Q))

/-- Exact source precomposition preserves the injective-input class when
the source functors preserve injective objects. That preservation is not
deduced from exactness alone. -/
instance injectivePartialExact_precomposition [InjectivePartialExact F]
    [A.PreservesInjectiveObjects] [B.PreservesInjectiveObjects] :
    InjectivePartialExact (A ⋙ F ⋙ (whiskeringLeft C₂' C₂ E).obj B) where
  second := fun I [Injective I] => by
    letI : Injective (A.obj I) := inferInstance
    letI : (F.obj (A.obj I)).PreservesHomology := InjectivePartialExact.second (F := F) _
    change (B ⋙ F.obj (A.obj I)).PreservesHomology
    exact preservesHomology_comp_of_exact B (F.obj (A.obj I))
  first := fun J [Injective J] => by
    letI : Injective (B.obj J) := inferInstance
    letI : (F.flip.obj (B.obj J)).PreservesHomology := InjectivePartialExact.first (F := F) _
    change (A ⋙ F.flip.obj (B.obj J)).PreservesHomology
    exact preservesHomology_comp_of_exact A (F.flip.obj (B.obj J))

end Precomposition

end CategoryTheory.Functor
