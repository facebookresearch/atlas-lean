/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Original coordinates of the first biproduct projector

For `A ⊞ B`, the endomorphism `fst ≫ inl` retains the first summand and kills
the second. Its kernel and cokernel are the original second summand, through
`inr` and `snd`; its image is the original first summand, through `inl`.

The kernel and cokernel comparisons compose the native biproduct comparisons
with native composition through a monomorphism or an epimorphism. The image
comparison uses the original split epi-mono factorization. Their formulas
retain the chosen kernel inclusion and cokernel projection. Naturality uses
the actual `biprod.map f g`, without injectivity or surjectivity assumptions
on either component. No ring, module, flatness or dimension hypothesis occurs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits.biprod

variable {C : Type u} [Category.{v} C] [Abelian C] (A B : C)

/-- The actual first-summand projector, in categorical composition order. -/
def firstProjector : A ⊞ B ⟶ A ⊞ B :=
  (biprod.fst : A ⊞ B ⟶ A) ≫ (biprod.inl : A ⟶ A ⊞ B)

/-- The original first-summand projector is idempotent. -/
theorem firstProjector_idempotent :
    firstProjector A B ≫ firstProjector A B = firstProjector A B := by
  simp [firstProjector, Category.assoc]

/-- The original second injection lies in the kernel of the projector. -/
@[reassoc (attr := simp)]
theorem inr_firstProjector : (biprod.inr : B ⟶ A ⊞ B) ≫ firstProjector A B = 0 := by
  simp [firstProjector, ← Category.assoc]

/-- The original second projection annihilates the projector. -/
@[reassoc (attr := simp)]
theorem firstProjector_snd : firstProjector A B ≫ (biprod.snd : A ⊞ B ⟶ B) = 0 := by
  simp [firstProjector, Category.assoc]

/-- The original first injection is fixed by the projector. -/
@[reassoc (attr := simp)]
theorem inl_firstProjector :
    (biprod.inl : A ⟶ A ⊞ B) ≫ firstProjector A B = biprod.inl := by
  simp [firstProjector, ← Category.assoc]

/-- The original first projection is fixed by the projector. -/
@[reassoc (attr := simp)]
theorem firstProjector_fst :
    firstProjector A B ≫ (biprod.fst : A ⊞ B ⟶ A) = biprod.fst := by
  simp [firstProjector, Category.assoc]

/-- The projector kernel is the second summand, using native kernel
composition through the first injection and the native kernel of `fst`. -/
def kernelFirstProjectorIso : kernel (firstProjector A B) ≅ B :=
  kernelCompMono (biprod.fst : A ⊞ B ⟶ A) (biprod.inl : A ⟶ A ⊞ B) ≪≫
    kernelBiprodFstIso (X := A) (Y := B)

/-- The kernel coordinate retains the actual chosen inclusion into the biproduct. -/
@[reassoc]
theorem kernelFirstProjectorIso_hom_inr :
    (kernelFirstProjectorIso A B).hom ≫ (biprod.inr : B ⟶ A ⊞ B) =
      kernel.ι (firstProjector A B) := by
  have h : (kernelBiprodFstIso (X := A) (Y := B)).hom ≫
      (biprod.inr : B ⟶ A ⊞ B) = kernel.ι (biprod.fst : A ⊞ B ⟶ A) :=
    limit.isoLimitCone_hom_π ⟨_, biprod.isKernelFstKernelFork A B⟩ WalkingParallelPair.zero
  dsimp only [kernelFirstProjectorIso, Iso.trans_hom]
  rw [Category.assoc, h]
  simp only [kernelCompMono, kernel.lift_ι]

/-- The inverse kernel coordinate is the original second injection. -/
@[reassoc]
theorem kernelFirstProjectorIso_inv_ι :
    (kernelFirstProjectorIso A B).inv ≫ kernel.ι (firstProjector A B) =
      (biprod.inr : B ⟶ A ⊞ B) := by
  rw [← kernelFirstProjectorIso_hom_inr, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The kernel decoder is the original second projection after the chosen inclusion. -/
theorem kernelFirstProjectorIso_hom :
    (kernelFirstProjectorIso A B).hom =
      kernel.ι (firstProjector A B) ≫ (biprod.snd : A ⊞ B ⟶ B) := by
  rw [← kernelFirstProjectorIso_hom_inr, Category.assoc, biprod.inr_snd, Category.comp_id]

/-- The projector cokernel is the second summand, using native cokernel
composition through the first projection and the native cokernel of `inl`. -/
def cokernelFirstProjectorIso : cokernel (firstProjector A B) ≅ B :=
  cokernelEpiComp (biprod.fst : A ⊞ B ⟶ A) (biprod.inl : A ⟶ A ⊞ B) ≪≫
    cokernelBiprodInlIso (X := A) (Y := B)

/-- The cokernel coordinate computes on the actual original quotient projection. -/
@[reassoc]
theorem cokernelFirstProjectorIso_π_hom :
    cokernel.π (firstProjector A B) ≫ (cokernelFirstProjectorIso A B).hom =
      (biprod.snd : A ⊞ B ⟶ B) := by
  have h : cokernel.π (biprod.inl : A ⟶ A ⊞ B) ≫
      (cokernelBiprodInlIso (X := A) (Y := B)).hom = (biprod.snd : A ⊞ B ⟶ B) :=
    colimit.isoColimitCocone_ι_hom
      ⟨_, biprod.isCokernelInlCokernelFork A B⟩ WalkingParallelPair.one
  have hp : cokernel.π (firstProjector A B) ≫
      (cokernelEpiComp (biprod.fst : A ⊞ B ⟶ A) (biprod.inl : A ⟶ A ⊞ B)).hom =
        cokernel.π (biprod.inl : A ⟶ A ⊞ B) := by
    exact cokernel.π_desc _ _ _
  dsimp only [cokernelFirstProjectorIso, Iso.trans_hom]
  rw [← Category.assoc, hp, h]

/-- The inverse cokernel coordinate retains the original second projection. -/
@[reassoc]
theorem snd_cokernelFirstProjectorIso_inv :
    (biprod.snd : A ⊞ B ⟶ B) ≫ (cokernelFirstProjectorIso A B).inv =
      cokernel.π (firstProjector A B) := by
  rw [← cokernelFirstProjectorIso_π_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original second injection produces the native inverse cokernel coordinate. -/
theorem cokernelFirstProjectorIso_inv :
    (cokernelFirstProjectorIso A B).inv =
      (biprod.inr : B ⟶ A ⊞ B) ≫ cokernel.π (firstProjector A B) := by
  apply (cancel_mono (cokernelFirstProjectorIso A B).hom).1
  rw [Iso.inv_hom_id, Category.assoc, cokernelFirstProjectorIso_π_hom, biprod.inr_snd]

/-- The original first projection and injection form the native epi-mono
factorization of the projector, hence identify its image with the first summand. -/
def imageFirstProjectorIso : image (firstProjector A B) ≅ A := by
  letI : StrongEpi (biprod.fst : A ⊞ B ⟶ A) := strongEpi_of_epi _
  exact (image.isoStrongEpiMono (biprod.fst : A ⊞ B ⟶ A)
    (biprod.inl : A ⟶ A ⊞ B) rfl).symm

/-- The image coordinate retains the actual chosen inclusion and original first injection. -/
@[reassoc]
theorem imageFirstProjectorIso_hom_inl :
    (imageFirstProjectorIso A B).hom ≫ (biprod.inl : A ⟶ A ⊞ B) =
      image.ι (firstProjector A B) := by
  dsimp only [imageFirstProjectorIso, Iso.symm_hom]
  exact image.isoStrongEpiMono_inv_comp_mono _ _ _

/-- The inverse image coordinate is the original first injection into the chosen image. -/
@[reassoc]
theorem imageFirstProjectorIso_inv_ι :
    (imageFirstProjectorIso A B).inv ≫ image.ι (firstProjector A B) =
      (biprod.inl : A ⟶ A ⊞ B) := by
  dsimp only [imageFirstProjectorIso, Iso.symm_inv]
  exact image.isoStrongEpiMono_hom_comp_ι _ _ _

/-- The image decoder is the original first projection after the chosen inclusion. -/
theorem imageFirstProjectorIso_hom :
    (imageFirstProjectorIso A B).hom =
      image.ι (firstProjector A B) ≫ (biprod.fst : A ⊞ B ⟶ A) := by
  rw [← imageFirstProjectorIso_hom_inl, Category.assoc, biprod.inl_fst, Category.comp_id]

/-- The original image epimorphism decodes as the first biproduct projection. -/
@[reassoc]
theorem factorThruImage_firstProjectorIso_hom :
    factorThruImage (firstProjector A B) ≫ (imageFirstProjectorIso A B).hom =
      (biprod.fst : A ⊞ B ⟶ A) := by
  apply (cancel_mono (biprod.inl : A ⟶ A ⊞ B)).1
  rw [Category.assoc, imageFirstProjectorIso_hom_inl, image.fac]
  rfl

variable {A B} {A' B' : C} (f : A ⟶ A') (g : B ⟶ B')

/-- The actual diagonal biproduct map intertwines the two first projectors. -/
@[reassoc]
theorem firstProjector_naturality :
    firstProjector A B ≫ biprod.map f g = biprod.map f g ≫ firstProjector A' B' := by
  simp [firstProjector, Category.assoc]

/-- The original kernel coordinates carry the actual induced kernel map to `g`. -/
@[reassoc]
theorem kernelFirstProjectorIso_naturality :
    kernel.map (firstProjector A B) (firstProjector A' B')
        (biprod.map f g) (biprod.map f g) (firstProjector_naturality f g) ≫
          (kernelFirstProjectorIso A' B').hom =
      (kernelFirstProjectorIso A B).hom ≫ g := by
  apply (cancel_mono (biprod.inr : B' ⟶ A' ⊞ B')).1
  calc
    _ = kernel.ι (firstProjector A B) ≫ biprod.map f g := by
      rw [Category.assoc, kernelFirstProjectorIso_hom_inr, kernel.lift_ι]
    _ = _ := by
      rw [Category.assoc, ← biprod.inr_map, ← Category.assoc, kernelFirstProjectorIso_hom_inr]

/-- The original cokernel coordinates carry the actual induced cokernel map to `g`. -/
@[reassoc]
theorem cokernelFirstProjectorIso_naturality :
    cokernel.map (firstProjector A B) (firstProjector A' B')
        (biprod.map f g) (biprod.map f g) (firstProjector_naturality f g) ≫
          (cokernelFirstProjectorIso A' B').hom =
      (cokernelFirstProjectorIso A B).hom ≫ g := by
  apply (cancel_epi (cokernel.π (firstProjector A B))).1
  calc
    _ = (biprod.snd : A ⊞ B ⟶ B) ≫ g := by
      rw [← Category.assoc, cokernel.π_desc, Category.assoc,
        cokernelFirstProjectorIso_π_hom, biprod.map_snd]
    _ = _ := by rw [cokernelFirstProjectorIso_π_hom_assoc]

/-- The original image coordinates carry the actual induced image map to `f`. -/
@[reassoc]
theorem imageFirstProjectorIso_naturality :
    image.map (Arrow.homMk' (biprod.map f g) (biprod.map f g)
        (firstProjector_naturality f g).symm) ≫ (imageFirstProjectorIso A' B').hom =
      (imageFirstProjectorIso A B).hom ≫ f := by
  apply (cancel_mono (biprod.inl : A' ⟶ A' ⊞ B')).1
  calc
    _ = image.ι (firstProjector A B) ≫ biprod.map f g := by
      rw [Category.assoc, imageFirstProjectorIso_hom_inl, image.map_ι]
    _ = _ := by
      rw [Category.assoc, ← biprod.inl_map, ← Category.assoc, imageFirstProjectorIso_hom_inl]

end CategoryTheory.Limits.biprod
