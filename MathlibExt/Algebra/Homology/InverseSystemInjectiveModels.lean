/-
Copyright (c) Meta Platforms, Inc. and affiliates.

All rights reserved.
This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialStrictHolimComparison
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit
public import MathlibExt.CategoryTheory.Abelian.Injective.InverseTower
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Actual strict-limit models of complexes of inverse systems

A complex in the inverse-system abelian category is viewed through the native
complex-of-functors construction as a tower of coefficient complexes. Native
evaluation-limit comparison identifies its actual tower limit with the actual
degreewise strict-limit complex.

Injectivity of each degree in the inverse-system category gives actual adjacent
transition sections and hence an epimorphic complex product difference. The
same actual strict-limit-to-holim map is therefore a quasi-isomorphism. A lower
bound also earns native K-injectivity in the inverse-system category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace CochainComplex.InverseSystemInjectiveModels

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]

abbrev Sys := ℕᵒᵖ ⥤ C

abbrev tower (I : CochainComplex (Sys (C := C)) ℤ) : ℕᵒᵖ ⥤ CochainComplex C ℤ := I.asFunctor

def towerMap {I J : CochainComplex (Sys (C := C)) ℤ} (a : I ⟶ J) : tower I ⟶ tower J :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.map a

abbrev strict (I : CochainComplex (Sys (C := C)) ℤ) : CochainComplex C ℤ :=
  ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

/-- Exact native evaluation gives the actual strict-limit comparison degreewise. -/
def strictIso (I : CochainComplex (Sys (C := C)) ℤ) : limit (tower I) ≅ strict I :=
  Hom.isoOfComponents
    (fun i => asIso (limit.post (tower I) (eval C (ComplexShape.up ℤ) i))) (fun i j hij => by
      apply limit.hom_ext
      intro n
      rw [Category.assoc, limit.post_π, Category.assoc, limMap_π,
        ← Category.assoc, limit.post_π]
      exact (limit.π (tower I) n).comm i j)

@[reassoc]
theorem strictIso_hom_projection (I : CochainComplex (Sys (C := C)) ℤ) (i : ℤ) (n : ℕᵒᵖ) :
    (strictIso I).hom.f i ≫ limit.π (I.X i) n = (limit.π (tower I) n).f i :=
  limit.post_π (tower I) (eval C (ComplexShape.up ℤ) i) n

/-- The strict-limit isomorphism retains the actual native complex and limit maps. -/
@[reassoc]
theorem strictIso_naturality {I J : CochainComplex (Sys (C := C)) ℤ} (a : I ⟶ J) :
    limMap (towerMap a) ≫ (strictIso J).hom = (strictIso I).hom ≫
      ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a := by
  apply HomologicalComplex.hom_ext
  intro i
  apply limit.hom_ext
  intro n
  change (limMap (towerMap a)).f i ≫ (strictIso J).hom.f i ≫ limit.π (J.X i) n = _
  rw [strictIso_hom_projection]
  have hp := congrArg (fun f => f.f i) (limMap_π (towerMap a) n)
  simp only [HomologicalComplex.comp_f] at hp
  rw [hp, Category.assoc, limMap_π, ← Category.assoc, strictIso_hom_projection] <;> rfl

@[reassoc]
theorem strictIso_inv_naturality {I J : CochainComplex (Sys (C := C)) ℤ} (a : I ⟶ J) :
    ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫
        (strictIso J).inv = (strictIso I).inv ≫ limMap (towerMap a) := by
  apply (cancel_mono (strictIso J).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    strictIso_naturality, Iso.inv_hom_id_assoc]

/-- The actual strict-limit comparison of the native complex-of-systems model. -/
def comparison (I : CochainComplex (Sys (C := C)) ℤ) : strict I ⟶ sequentialHomotopyLimit (tower I) :=
  (strictIso I).inv ≫ SequentialStrictHolimComparison.comparison (tower I)

@[reassoc]
theorem comparison_naturality {I J : CochainComplex (Sys (C := C)) ℤ} (a : I ⟶ J) :
    ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ comparison J =
      comparison I ≫ sequentialHomotopyLimitMap (towerMap a) := by
  rw [comparison, comparison, ← Category.assoc, strictIso_inv_naturality, Category.assoc,
    ← SequentialStrictHolimComparison.naturality, ← Category.assoc]

/-- These sections are earned from injectivity in the inverse-system category. -/
def degreeSections (I : CochainComplex (Sys (C := C)) ℤ) [∀ i : ℤ, Injective (I.X i)] :
    SequentialDegreeSections (tower I) :=
  fun i n => (injectiveSplitTransition (I.X i) inferInstance n).section_

theorem degreeSections_id (I : CochainComplex (Sys (C := C)) ℤ) [∀ i : ℤ, Injective (I.X i)]
    (i : ℤ) (n : ℕ) :
    degreeSections I i n ≫ ((tower I).map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ :=
  (injectiveSplitTransition (I.X i) inferInstance n).id

theorem injective_difference_epi (I : CochainComplex (Sys (C := C)) ℤ)
    [∀ i : ℤ, Injective (I.X i)] : Epi (sequentialDifference (tower I)) :=
  epi_sequentialDifference_of_degree_sections (tower I) (degreeSections I) (degreeSections_id I)

/-- Injective inverse-system degrees earn the actual comparison quasi-isomorphism. -/
theorem comparison_quasiIso_of_injective (I : CochainComplex (Sys (C := C)) ℤ)
    [∀ i : ℤ, Injective (I.X i)] : QuasiIso (comparison I) := by
  haveI := SequentialStrictHolimComparison.quasiIso_of_epi (tower I) (injective_difference_epi I)
  dsimp only [comparison]
  infer_instance

/-- The same lower bound and injective inverse-system degrees earn native
K-injectivity in that category, rather than merely at each coefficient stage. -/
theorem isKInjective (I : CochainComplex (Sys (C := C)) ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ i : ℤ, Injective (I.X i)] : I.IsKInjective :=
  CochainComplex.isKInjective_of_injective I d

end CochainComplex.InverseSystemInjectiveModels
