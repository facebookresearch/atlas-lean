/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import MathlibExt.CategoryTheory.Monoidal.Comon.Reconstruction
public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedPrimitives

/-!
# Coaugmentation reduction and noncounital reconstruction

Reduction takes the actual counit kernel of a pointed comonoid. Reconstruction
adjoins the monoidal unit to a noncounital comonoid by a binary biproduct. The
split kernel maps identify both composites with their original objects, including
their coproducts and coaugmentations. Only biproducts of the unit and a given
noncounital carrier are required; general biproducts and tensor-flatness are not.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasKernels C]

attribute [local instance] ComonObj.instTensorUnit

/-- Coaugmented comonoids use the native under category of the standard unit comonoid. -/
abbrev Coaugmented (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  Under (Comon.trivial C)

namespace Reduction

/-- The actual coaugmentation triangle gives its underlying morphism equation. -/
theorem under_coaugmentation {A B : Coaugmented C} (f : A ⟶ B) :
    A.hom.hom ≫ f.right.hom = B.hom.hom :=
  congrArg (fun g => g.hom) (Under.w f)

/-- Reduction is a functor on genuinely coaugmented comonoids, using native kernel maps. -/
def functor : Coaugmented C ⥤ Noncounital C where
  obj A := toNoncounital A.right.X A.hom.hom
  map f := mapNoncounital _ _ f.right.hom (under_coaugmentation f)
  map_id A := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    exact map_id
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    exact map_comp f.right.hom g.right.hom

end Reduction

namespace Reconstruction

variable {B D : Noncounital C}
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier D)]

/-- Reconstruction acts by the identity on the unit and the input map on the other summand. -/
def map (f : B ⟶ D) : carrier B ⟶ carrier D :=
  biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f)

/-- The reconstructed map preserves the unit inclusion by native biproduct naturality. -/
@[reassoc (attr := simp)]
theorem coaug_map (f : B ⟶ D) : coaug B ≫ map f = coaug D := by
  exact (biprod.inl_map _ _).trans (Category.id_comp _)

/-- The reconstructed map preserves the actual second inclusion. -/
@[reassoc (attr := simp)]
theorem inclusion_map (f : B ⟶ D) :
    inclusion B ≫ map f = Noncounital.map f ≫ inclusion D := biprod.inr_map _ _

/-- The reconstructed map preserves the actual counit. -/
@[reassoc (attr := simp)]
theorem map_counit (f : B ⟶ D) : map f ≫ counit D = counit B := by
  exact (biprod.map_fst _ _).trans (Category.comp_id _)

/-- Projection of a reconstructed map is the actual noncounital map. -/
@[reassoc (attr := simp)]
theorem map_projection (f : B ⟶ D) :
    map f ≫ projection D = projection B ≫ Noncounital.map f := biprod.map_snd _ _

/-- The reconstructed map preserves the coproduct, by the two summand equations
and the input noncounital morphism law. -/
@[reassoc]
theorem map_comul (f : B ⟶ D) :
    map f ≫ comul D = comul B ≫ (map f ⊗ₘ map f) := by
  apply biprod.hom_ext'
  · rw [coaug_map_assoc, coaug_comul, coaug_comul_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [coaug_map]
  · rw [inclusion_map_assoc, inclusion_comul, inclusion_comul_assoc]
    simp only [summandComul, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.comp_id]
    simp only [tensorHom_comp_tensorHom_assoc, coaug_map, inclusion_map]
    rw [← Noncounital.map_comul_assoc, tensorHom_comp_tensorHom_assoc]

/-- Reconstruction maps are genuine comonoid morphisms, using the derived coproduct equation. -/
instance map_isComonHom (f : B ⟶ D) :
    @IsComonHom C _ _ (carrier B) (carrier D) (comonObj B) (comonObj D) (map f) where
  hom_counit := map_counit f
  hom_comul := map_comul f

end Reconstruction

namespace Reduction

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]
  [HasBinaryBiproduct (𝟙_ C) (reduced X)]

/-- The actual counit and complement projection give the split carrier isomorphism. -/
def splitIso : X ≅ Reconstruction.carrier (toNoncounital X η) where
  hom := biprod.lift ε[X] (projection X η)
  inv := biprod.desc η (inclusion X)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact identity_decomposition X η
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst,
          section_counit, Category.id_comp, biprod.inl_fst]
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd,
          coaugmentation_projection, Category.id_comp, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
          inclusion_counit, Category.id_comp, biprod.inr_fst]
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd,
          inclusion_projection, Category.id_comp, biprod.inr_snd]

/-- Reconstruction followed by the split inverse preserves the actual counit. -/
theorem splitIso_inv_counit : (splitIso X η).inv ≫ ε[X] =
    Reconstruction.counit (toNoncounital X η) := by
  apply biprod.hom_ext'
  · simp only [splitIso, biprod.inl_desc_assoc, section_counit,
      Reconstruction.counit, biprod.inl_fst]
  · simp only [splitIso, biprod.inr_desc_assoc, inclusion_counit,
      Reconstruction.counit, biprod.inr_fst]

/-- Reconstruction followed by the split inverse preserves the actual coproduct,
using the derived decomposition of the original coproduct on its counit kernel. -/
theorem splitIso_inv_comul : (splitIso X η).inv ≫ Δ[X] =
    Reconstruction.comul (toNoncounital X η) ≫
      ((splitIso X η).inv ⊗ₘ (splitIso X η).inv) := by
  apply biprod.hom_ext'
  · rw [splitIso, biprod.inl_desc_assoc, Reconstruction.coaug_comul_assoc,
      tensorHom_comp_tensorHom_assoc]
    simpa only [Reconstruction.coaug, biprod.inl_desc] using grouplike X η
  · rw [splitIso, biprod.inr_desc_assoc, Reconstruction.inclusion_comul_assoc]
    simp only [Reconstruction.summandComul, Preadditive.add_comp, Category.assoc,
      tensorHom_comp_tensorHom_assoc, Reconstruction.coaug, Reconstruction.inclusion,
      biprod.inl_desc, biprod.inr_desc]
    exact inclusion_comul_decomposition X η

/-- The inverse split carrier comparison is a genuine comonoid morphism. -/
instance splitIso_inv_isComonHom :
    @IsComonHom C _ _ (Reconstruction.carrier (toNoncounital X η)) X
      (Reconstruction.comonObj (toNoncounital X η)) inferInstance (splitIso X η).inv where
  hom_counit := splitIso_inv_counit X η
  hom_comul := splitIso_inv_comul X η

/-- The native comonoid isomorphism compares the original object with its reconstruction. -/
def splitComonIso : Comon.mk X ≅ Reconstruction.comonoid (toNoncounital X η) :=
  (Comon.mkIso' (splitIso X η).symm).symm

/-- The split comparison is an isomorphism in the actual coaugmentation under category. -/
def splitCoaugmentedIso (A : Coaugmented C)
    [HasBinaryBiproduct (𝟙_ C) (reduced A.right.X)] :
    A ≅ Reconstruction.coaugmented (toNoncounital A.right.X A.hom.hom) :=
  Under.isoMk (splitComonIso A.right.X A.hom.hom) (by
    apply Comon.ext
    change A.hom.hom ≫ biprod.lift ε[A.right.X] (projection A.right.X A.hom.hom) =
      biprod.inl
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, section_counit, biprod.inl_fst]
    · simp only [Category.assoc, biprod.lift_snd, coaugmentation_projection, biprod.inl_snd])

end Reduction

namespace Reconstruction

variable (B : Noncounital C)
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]

local instance : ComonObj (carrier B) := comonObj B

local instance : IsComonHom (coaug B) := coaugIsComonHom B

/-- The kernel of the reconstructed counit is the original second summand,
using the native biproduct kernel isomorphism. -/
def reducedCarrierIso : Reduction.reduced (carrier B) ≅ Noncounital.carrier B :=
  kernelBiprodFstIso

/-- The inverse counit-kernel comparison is the actual second summand inclusion. -/
@[reassoc (attr := simp)]
theorem reducedCarrierIso_inv_inclusion :
    (reducedCarrierIso B).inv ≫ Reduction.inclusion (carrier B) = inclusion B :=
  limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

/-- The forward counit-kernel comparison is the actual second projection after inclusion. -/
theorem reducedCarrierIso_hom :
    (reducedCarrierIso B).hom = Reduction.inclusion (carrier B) ≫ projection B := by
  apply (cancel_epi (reducedCarrierIso B).inv).mp
  rw [Iso.inv_hom_id, ← Category.assoc, reducedCarrierIso_inv_inclusion,
    inclusion_projection]

/-- The kernel comparison inverse preserves the given noncounital coproduct.
Its proof uses the actual reconstructed projection equation, not an output certificate. -/
theorem reducedCarrierIso_inv_comul :
    (reducedCarrierIso B).inv ≫ Reduction.comul (carrier B) (coaug B) =
      Noncounital.comul B ≫
        ((reducedCarrierIso B).inv ⊗ₘ (reducedCarrierIso B).inv) := by
  let _ : Mono (Reduction.inclusion (carrier B) ⊗ₘ Reduction.inclusion (carrier B)) :=
    Reduction.tensor_inclusion_mono (carrier B) (coaug B)
  apply (cancel_mono
    (Reduction.inclusion (carrier B) ⊗ₘ Reduction.inclusion (carrier B))).mp
  rw [Category.assoc, ← Reduction.inclusion_primitive,
    ← Category.assoc, reducedCarrierIso_inv_inclusion,
    tensorHom_comp_tensorHom_assoc, reducedCarrierIso_inv_inclusion]
  change inclusion B ≫ (comul B -
      ((ρ_ (carrier B)).inv ≫ (𝟙 (carrier B) ⊗ₘ coaug B) +
        (λ_ (carrier B)).inv ≫ (coaug B ⊗ₘ 𝟙 (carrier B)))) =
    Noncounital.comul B ≫ (inclusion B ⊗ₘ inclusion B)
  rw [Preadditive.comp_sub, Preadditive.comp_add, inclusion_comul,
    rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.comp_id]
  dsimp only [summandComul]
  abel

/-- Reducing a reconstruction recovers the input noncounital comonoid by the
native kernel-biproduct comparison, with the coproduct equation proved above. -/
def reducedNoncounitalIso :
    Reduction.toNoncounital (carrier B) (coaug B) ≅ B :=
  ((coassociativeObjects C).isoMk
    (Endofunctor.Coalgebra.isoMk (reducedCarrierIso B).symm
      (reducedCarrierIso_inv_comul B).symm)).symm

end Reconstruction

section Functors

variable [∀ B : Noncounital C, HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]

/-- Reconstruction is a functor using only biproducts of the unit and each
noncounital carrier. Its maps retain the actual coaugmentation and coproduct. -/
def reconstructionFunctor : Noncounital C ⥤ Coaugmented C where
  obj B := Reconstruction.coaugmented B
  map f := Under.homMk (Comon.Hom.mk (Reconstruction.map f)) (by
    apply Comon.ext
    exact Reconstruction.coaug_map f)
  map_id B := by
    apply Under.UnderMorphism.ext
    apply Comon.ext
    change biprod.map (𝟙 (𝟙_ C)) (𝟙 (Noncounital.carrier B)) = 𝟙 _
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp, Category.comp_id]
    · simp only [biprod.inr_map, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply Under.UnderMorphism.ext
    apply Comon.ext
    change biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f ≫ Noncounital.map g) =
      biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f) ≫
        biprod.map (𝟙 (𝟙_ C)) (Noncounital.map g)
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, biprod.inl_map_assoc, Category.id_comp]
    · simp only [biprod.inr_map, biprod.inr_map_assoc, Category.assoc]

/-- The counit-kernel splitting is natural for actual pointed comonoid maps. -/
theorem splitCoaugmentedIso_naturality {A B : Coaugmented C} (f : A ⟶ B) :
    f ≫ (Reduction.splitCoaugmentedIso B).hom =
      (Reduction.splitCoaugmentedIso A).hom ≫
        reconstructionFunctor.map (Reduction.functor.map f) := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  change f.right.hom ≫ biprod.lift ε[B.right.X]
      (Reduction.projection B.right.X B.hom.hom) =
    biprod.lift ε[A.right.X] (Reduction.projection A.right.X A.hom.hom) ≫
      biprod.map (𝟙 (𝟙_ C)) (Reduction.map f.right.hom)
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, Category.comp_id, biprod.lift_fst,
      IsComonHom.hom_counit]
  · rw [Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd,
      Category.assoc, biprod.lift_snd]
    exact (Reduction.projection_naturality A.hom.hom B.hom.hom f.right.hom
      (Reduction.under_coaugmentation f)).symm

/-- The native second-summand kernel comparison is natural for noncounital maps. -/
theorem reducedNoncounitalIso_naturality {B D : Noncounital C} (f : B ⟶ D) :
    Reduction.functor.map (reconstructionFunctor.map f) ≫
      (Reconstruction.reducedNoncounitalIso D).hom =
        (Reconstruction.reducedNoncounitalIso B).hom ≫ f := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  change Reduction.map (Reconstruction.map f) ≫ (Reconstruction.reducedCarrierIso D).hom =
    (Reconstruction.reducedCarrierIso B).hom ≫ Noncounital.map f
  rw [Reconstruction.reducedCarrierIso_hom, Reconstruction.reducedCarrierIso_hom,
    ← Category.assoc, Reduction.map_inclusion, Category.assoc,
    Reconstruction.map_projection, ← Category.assoc]

/-- The actual split carrier isomorphisms give the natural unit of reduction and reconstruction. -/
def reductionReconstructionUnitIso :
    𝟭 (Coaugmented C) ≅ Reduction.functor ⋙ reconstructionFunctor :=
  NatIso.ofComponents (fun A => Reduction.splitCoaugmentedIso A)
    (fun f => splitCoaugmentedIso_naturality f)

/-- The native counit-kernel comparisons give the natural counit of reconstruction and reduction. -/
def reconstructionReductionCounitIso :
    reconstructionFunctor ⋙ Reduction.functor ≅ 𝟭 (Noncounital C) :=
  NatIso.ofComponents (fun B => Reconstruction.reducedNoncounitalIso B)
    (fun f => reducedNoncounitalIso_naturality f)

/-- Coaugmented comonoids and native coassociative noncounital coalgebras are
equivalent. The triangle is the actual split-kernel identity on the reduced carrier. -/
def reductionEquivalence : Coaugmented C ≌ Noncounital C where
  functor := Reduction.functor
  inverse := reconstructionFunctor
  unitIso := reductionReconstructionUnitIso
  counitIso := reconstructionReductionCounitIso
  functor_unitIso_comp A := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    change Reduction.map
        (biprod.lift ε[A.right.X] (Reduction.projection A.right.X A.hom.hom)) ≫
      (Reconstruction.reducedCarrierIso
        (Reduction.toNoncounital A.right.X A.hom.hom)).hom = 𝟙 _
    rw [Reconstruction.reducedCarrierIso_hom, ← Category.assoc,
      Reduction.map_inclusion, Category.assoc, biprod.lift_snd,
      Reduction.inclusion_projection]

end Functors

end CategoryTheory.ComonObj
