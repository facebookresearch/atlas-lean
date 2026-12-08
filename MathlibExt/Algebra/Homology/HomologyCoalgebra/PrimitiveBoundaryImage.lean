/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryCoalgebra
public import MathlibExt.Algebra.Homology.HomologyKernelConnectingObstruction

/-!
# The image quotient of the primitive-equation map

Tensor-coordinate functionals detect g ⊗ g and y ⊗ z and split the
inclusion of their two-coordinate complex into the tensor complex.
The primitive-equation map factors through this inclusion and the
epimorphic quotient q = (-counit, x-coordinate).

Monicity of the inclusion identifies ker δ with ker q. The short exact
sequence 0 ⟶ ker q ⟶ K ⟶ U ⊞ U ⟶ 0 gives the connecting obstruction;
no epimorphy of the full tensor-valued primitive-equation map is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "U" => unitComplex
local notation "K" => object

def groupTensorCoordinate : K ⊗ K ⟶ U := (counit ⊗ₘ counit) ≫ (λ_ U).hom
def wordTensorCoordinate : K ⊗ K ⟶ U := (yFunctional ⊗ₘ zFunctional) ≫ (λ_ U).hom

/-- The g ⊗ g and y ⊗ z coordinate functionals define a retraction of the tensor-image map. -/
def equationRetraction : K ⊗ K ⟶ U ⊞ U :=
  biprod.lift groupTensorCoordinate wordTensorCoordinate

@[reassoc (attr := simp)]
theorem equationImage_inl : (biprod.inl : U ⟶ U ⊞ U) ≫ equationImage =
    (λ_ U).inv ≫ (g ⊗ₘ g) := by
  change biprod.inl ≫ biprod.desc _ _ = _
  simp

@[reassoc (attr := simp)]
theorem equationImage_inr : (biprod.inr : U ⟶ U ⊞ U) ≫ equationImage =
    (λ_ U).inv ≫ (y ⊗ₘ z) := by
  change biprod.inr ≫ biprod.desc _ _ = _
  simp

private theorem pair_group_group : (λ_ U).inv ≫ (g ⊗ₘ g) ≫ groupTensorCoordinate = 𝟙 U := by
  rw [groupTensorCoordinate, tensorHom_comp_tensorHom_assoc, g_counit, g_counit]
  simp
private theorem pair_word_group : (λ_ U).inv ≫ (y ⊗ₘ z) ≫ groupTensorCoordinate = 0 := by
  rw [groupTensorCoordinate, tensorHom_comp_tensorHom_assoc, y_counit, z_counit]
  simp
private theorem pair_group_word : (λ_ U).inv ≫ (g ⊗ₘ g) ≫ wordTensorCoordinate = 0 := by
  rw [wordTensorCoordinate, tensorHom_comp_tensorHom_assoc, g_yFunctional, g_zFunctional]
  simp
private theorem pair_word_word : (λ_ U).inv ≫ (y ⊗ₘ z) ≫ wordTensorCoordinate = 𝟙 U := by
  rw [wordTensorCoordinate, tensorHom_comp_tensorHom_assoc, y_yFunctional, z_zFunctional]
  simp

/-- The two-coordinate tensor-image map has a cochain-map retraction. -/
theorem equationImage_retraction : equationImage ≫ equationRetraction = 𝟙 (U ⊞ U) := by
  apply biprod.hom_ext <;> apply biprod.hom_ext'
  all_goals simp only [Category.assoc, equationRetraction, biprod.lift_fst_assoc,
    biprod.lift_snd_assoc, equationImage_inl_assoc, equationImage_inr_assoc,
    pair_group_group, pair_word_group, pair_group_word, pair_word_word,
    Category.id_comp, biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd]

instance equationImage_isSplitMono : IsSplitMono equationImage :=
  ⟨⟨⟨equationRetraction, equationImage_retraction⟩⟩⟩

/-- The two-coordinate quotient is an epimorphism of cochain complexes. -/
instance equationQuotient_epi : Epi equationQuotient := by
  let s : SplitEpi (-(biprod.fst : vertices ⟶ U)) := {
    section_ := -(biprod.inl : U ⟶ vertices)
    id := by simp [Preadditive.neg_comp, Preadditive.comp_neg] }
  letI : IsSplitEpi (-(biprod.fst : vertices ⟶ U)) := ⟨⟨s⟩⟩
  have h : equationQuotient = biprod.map (-(biprod.fst : vertices ⟶ U)) diskFunctional := by
    apply biprod.hom_ext <;> simp [equationQuotient, counit, wordFunctional, Preadditive.comp_neg]
  rw [h]
  infer_instance

/-- Monicity of the tensor-image map identifies the primitive-equation kernel with the quotient
kernel. -/
def primitiveKernelToQuotientKernel : kernel (ComonObj.primitiveEquation K g) ≅
    kernel equationQuotient :=
  kernelIsoOfEq primitiveEquation_factor ≪≫ kernelCompMono equationQuotient equationImage

/-- The epimorphic quotient gives its short exact kernel sequence. -/
def quotientKernelShortExact : (KernelConnectingObstruction.sequence equationQuotient).ShortExact :=
  KernelConnectingObstruction.shortExact equationQuotient

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
