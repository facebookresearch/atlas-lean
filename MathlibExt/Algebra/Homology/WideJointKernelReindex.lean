/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps

/-!
# Original index coverage controls heterogeneous joint kernels

Selecting equations gives the actual inclusion into the selected joint kernel.
A surjective index map covers every original equation, including repetitions,
and earns an isomorphism. The map retains identity, composition and independent
coefficient squares. The original wide diagrams remain the only limiting input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' w'' u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  (r : J → I)
  [HasWidePullback X (fun j => (K (r j)).pt) (fun j => (K (r j)).ι)]

/-- The selected joint kernel receives the original actual joint inclusion. -/
def wideJointKernelReindex (hK : ∀ i, IsLimit (K i)) :
    wideJointKernel f K ⟶ wideJointKernel (fun j => f (r j)) (fun j => K (r j)) :=
  wideJointKernelLift _ _ (fun j => hK (r j)) (wideJointKernelι f K)
    (fun j => wideJointKernelι_component f K (r j))

/-- Selecting original equations preserves the actual common-source inclusion. -/
@[reassoc (attr := simp)]
theorem wideJointKernelReindex_ι (hK : ∀ i, IsLimit (K i)) :
    wideJointKernelReindex f K r hK ≫ wideJointKernelι (fun j => f (r j)) (fun j => K (r j)) =
      wideJointKernelι f K := wideJointKernelLift_ι _ _ _ _ _

/-- Surjective original coverage earns a reverse lift without a chosen result isomorphism. -/
def wideJointKernelCoverInverse (hK : ∀ i, IsLimit (K i)) (hr : Function.Surjective r) :
    wideJointKernel (fun j => f (r j)) (fun j => K (r j)) ⟶ wideJointKernel f K :=
  wideJointKernelLift f K hK
    (wideJointKernelι (fun j => f (r j)) (fun j => K (r j)))
    (by
      intro i
      obtain ⟨j, rfl⟩ := hr i
      exact wideJointKernelι_component (fun j => f (r j)) (fun j => K (r j)) j)

/-- The reverse coverage lift retains its actual original source coordinate. -/
@[reassoc (attr := simp)]
theorem wideJointKernelCoverInverse_ι (hK : ∀ i, IsLimit (K i))
    (hr : Function.Surjective r) :
    wideJointKernelCoverInverse f K r hK hr ≫ wideJointKernelι f K =
      wideJointKernelι (fun j => f (r j)) (fun j => K (r j)) :=
  wideJointKernelLift_ι _ _ _ _ _

/-- Actual equation coverage earns the native joint-kernel reindexing isomorphism. -/
def wideJointKernelCoverIso (hK : ∀ i, IsLimit (K i)) (hr : Function.Surjective r) :
    wideJointKernel f K ≅ wideJointKernel (fun j => f (r j)) (fun j => K (r j)) where
  hom := wideJointKernelReindex f K r hK
  inv := wideJointKernelCoverInverse f K r hK hr
  hom_inv_id := by
    apply wideJointKernel_hom_ext f K hK
    rw [Category.assoc, wideJointKernelCoverInverse_ι, wideJointKernelReindex_ι,
      Category.id_comp]
  inv_hom_id := by
    apply wideJointKernel_hom_ext (fun j => f (r j)) (fun j => K (r j)) (fun j => hK (r j))
    rw [Category.assoc, wideJointKernelReindex_ι, wideJointKernelCoverInverse_ι,
      Category.id_comp]

/-- Original identity coverage gives the actual identity joint-kernel map. -/
theorem wideJointKernelReindex_id (hK : ∀ i, IsLimit (K i)) :
    wideJointKernelReindex f K (fun i : I => i) hK = 𝟙 (wideJointKernel f K) := by
  apply wideJointKernel_hom_ext f K hK
  rw [wideJointKernelReindex_ι, Category.id_comp]

section Composition

variable {T : Type w''} (s : T → J)
  [HasWidePullback X (fun t => (K (r (s t))).pt) (fun t => (K (r (s t))).ι)]

/-- Actual selection of heterogeneous equations respects original index composition. -/
theorem wideJointKernelReindex_comp (hK : ∀ i, IsLimit (K i)) :
    wideJointKernelReindex f K r hK ≫
      wideJointKernelReindex (fun j => f (r j)) (fun j => K (r j)) s (fun j => hK (r j)) =
        wideJointKernelReindex f K (fun t => r (s t)) hK := by
  apply wideJointKernel_hom_ext _ _ (fun t => hK (r (s t)))
  simp only [Category.assoc, wideJointKernelReindex_ι, wideJointKernelReindex_ι_assoc]

end Composition

section Coefficients

variable {X' : C} {Y' : I → C} (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasWidePullback X' (fun j => (L (r j)).pt) (fun j => (L (r j)).ι)]

/-- Independent original coefficient squares commute with actual equation selection. -/
theorem wideJointKernelReindex_naturality (hK : ∀ i, IsLimit (K i))
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideJointKernelMap f K g L hL p q w ≫ wideJointKernelReindex g L r hL =
      wideJointKernelReindex f K r hK ≫
        wideJointKernelMap (fun j => f (r j)) (fun j => K (r j))
          (fun j => g (r j)) (fun j => L (r j)) (fun j => hL (r j))
          p (fun j => q (r j)) (fun j => w (r j)) := by
  apply wideJointKernel_hom_ext _ _ (fun j => hL (r j))
  simp only [Category.assoc, wideJointKernelReindex_ι, wideJointKernelMap_ι,
    wideJointKernelReindex_ι_assoc]

end Coefficients

end CategoryTheory.Limits.JointEquations

