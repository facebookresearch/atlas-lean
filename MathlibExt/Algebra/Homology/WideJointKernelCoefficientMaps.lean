/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelAssembly

/-!
# Original heterogeneous coefficient squares act on actual joint wide kernels

An original common-source coefficient and independent target coefficients earn
maps of the individual kernel forks. Native wide-pullback universality assembles
their actual joint map. Identity, composition and the chosen product-kernel
square follow from the original base inclusion, with no supplied result Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]

/-- Actual component squares earn the original joint-kernel coefficient map. -/
def wideJointKernelMap (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X')
    (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideJointKernel f K ⟶ wideJointKernel g L :=
  WidePullback.lift (arrows := fun i => (L i).ι) (wideJointKernelι f K ≫ p)
    (fun i => WidePullback.π (fun i => (K i).ι) i ≫
      KernelFork.mapOfIsLimit (K i) (hL i) (Arrow.homMk p (q i) ((w i).symm)))
    (by
      intro i
      rw [Category.assoc, KernelFork.mapOfIsLimit_ι, ← Category.assoc,
        WidePullback.π_arrow])

/-- The actual joint map preserves its original common-source inclusion square. -/
@[reassoc (attr := simp)]
theorem wideJointKernelMap_ι (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X')
    (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideJointKernelMap f K g L hL p q w ≫ wideJointKernelι g L =
      wideJointKernelι f K ≫ p := by
  simp only [wideJointKernelMap, wideJointKernelι, WidePullback.lift_base]

/-- The actual component coordinate is the original native kernel-fork map. -/
@[reassoc (attr := simp)]
theorem wideJointKernelMap_π (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X')
    (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) (i : I) :
    wideJointKernelMap f K g L hL p q w ≫ WidePullback.π (fun i => (L i).ι) i =
      WidePullback.π (fun i => (K i).ι) i ≫
        KernelFork.mapOfIsLimit (K i) (hL i) (Arrow.homMk p (q i) ((w i).symm)) := by
  simp only [wideJointKernelMap, WidePullback.lift_π]

/-- Original identity squares induce the native identity on the actual wide kernel. -/
theorem wideJointKernelMap_id (hK : ∀ i, IsLimit (K i)) :
    wideJointKernelMap f K f K hK (𝟙 X) (fun i => 𝟙 (Y i))
      (by intro i; simp only [Category.id_comp, Category.comp_id]) = 𝟙 _ := by
  apply wideJointKernel_hom_ext f K hK
  rw [wideJointKernelMap_ι, Category.comp_id, Category.id_comp]

section Composition

variable {X'' : C} {Y'' : I → C} (h : ∀ i, X'' ⟶ Y'' i)
  (M : ∀ i, KernelFork (h i))
  [HasWidePullback X'' (fun i => (M i).pt) (fun i => (M i).ι)]

/-- Original heterogeneous coefficient maps retain actual composition. -/
theorem wideJointKernelMap_comp (hL : ∀ i, IsLimit (L i)) (hM : ∀ i, IsLimit (M i))
    (p : X ⟶ X') (p' : X' ⟶ X'') (q : ∀ i, Y i ⟶ Y' i)
    (q' : ∀ i, Y' i ⟶ Y'' i) (w : ∀ i, f i ≫ q i = p ≫ g i)
    (w' : ∀ i, g i ≫ q' i = p' ≫ h i) :
    wideJointKernelMap f K g L hL p q w ≫ wideJointKernelMap g L h M hM p' q' w' =
      wideJointKernelMap f K h M hM (p ≫ p') (fun i => q i ≫ q' i)
        (by intro i; rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) := by
  apply wideJointKernel_hom_ext h M hM
  simp only [Category.assoc, wideJointKernelMap_ι, wideJointKernelMap_ι_assoc]

end Composition

section Product

variable [HasProduct Y] [HasProduct Y'] [HasKernel (Pi.lift f)] [HasKernel (Pi.lift g)]

/-- Actual component coefficient squares earn the original product-lift square. -/
theorem familyProduct_coefficient_square (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) : Pi.lift f ≫ Pi.map q = p ≫ Pi.lift g := by
  apply Pi.hom_ext
  intro i
  calc
    (Pi.lift f ≫ Pi.map q) ≫ Pi.π Y' i = f i ≫ q i := by
      rw [Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_comp_π]
    _ = p ≫ g i := w i
    _ = (p ≫ Pi.lift g) ≫ Pi.π Y' i := by rw [Category.assoc, Pi.lift_comp_π]

/-- The original wide coefficient map agrees with the native chosen product-kernel map. -/
theorem wideJointKernelProductIso_naturality (hK : ∀ i, IsLimit (K i))
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideJointKernelMap f K g L hL p q w ≫ (wideJointKernelProductIso g L hL).hom =
      (wideJointKernelProductIso f K hK).hom ≫
        kernel.map (Pi.lift f) (Pi.lift g) p (Pi.map q)
          (familyProduct_coefficient_square f g p q w) := by
  apply (cancel_mono (kernel.ι (Pi.lift g))).mp
  simp only [Category.assoc, wideJointKernelProductIso_hom_ι, kernel.map, kernel.lift_ι,
    wideJointKernelMap_ι, wideJointKernelProductIso_hom_ι_assoc]

end Product

end CategoryTheory.Limits.JointEquations

