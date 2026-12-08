/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Selected kernels after a split tensor-coordinate inclusion

Postcomposition by a split monomorphism preserves a native kernel. Its
image is again split under every functor. The native kernel-comparison
naturality square therefore transfers selected preservation to the
composite map. This uses native kernel maps and comparison isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasKernels D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {A B E : C}

/-- A split postcomposition transfers actual selected kernel preservation. -/
theorem preservesKernel_comp_splitMono (f : A ⟶ B) (j : B ⟶ E) (sj : SplitMono j)
    [PreservesLimit (parallelPair f 0) F] :
    PreservesLimit (parallelPair (f ≫ j) 0) F := by
  letI : IsSplitMono j := ⟨⟨sj⟩⟩
  letI : IsSplitMono (F.map j) := ⟨⟨{
    retraction := F.map sj.retraction
    id := by rw [← F.map_comp, sj.id, F.map_id] }⟩⟩
  let k : kernel f ⟶ kernel (f ≫ j) := kernel.map f (f ≫ j) (𝟙 A) j (by simp)
  let l : kernel (F.map f) ⟶ kernel (F.map (f ≫ j)) :=
    kernel.map _ _ (F.map (𝟙 A)) (F.map j) (by rw [F.map_id, Category.id_comp, F.map_comp])
  letI : IsIso k := by dsimp [k]; infer_instance
  letI : IsIso l := by dsimp [l]; infer_instance
  let e : F.obj (kernel (f ≫ j)) ≅ kernel (F.map (f ≫ j)) :=
    (asIso (F.map k)).symm ≪≫ asIso (kernelComparison f F) ≪≫ asIso l
  have he : e.hom = kernelComparison (f ≫ j) F := by
    apply (cancel_epi (F.map k)).mp
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
      Category.assoc, IsIso.hom_inv_id_assoc]
    simpa only [k, l] using
      (kernelComparison_comp_kernel_map (f := f) (g := f ≫ j) (G := F)
        (p := 𝟙 A) (q := j) (by simp))
  letI : IsIso (kernelComparison (f ≫ j) F) := by rw [← he]; infer_instance
  exact PreservesKernel.of_iso_comparison F (f ≫ j)

end CategoryTheory.Limits
