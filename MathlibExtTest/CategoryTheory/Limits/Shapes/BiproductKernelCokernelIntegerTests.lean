/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.Shapes.BiproductKernels
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Nonzero coordinates of biproduct kernels and cokernels

Both components are nonzero projections or inclusions on ℤ ⊞ ℤ. Component
kernel lifts are formed before the kernel comparison. A raw quotient class
in the total cokernel is formed before the cokernel comparison. The second
coordinate detects the value 1 in each case.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace BiproductKernelCokernelIntegerTests

private abbrev C := ModuleCat.{0} ℤ

private instance : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts (C := C)
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev B : C := Z ⊞ Z
private abbrev I := Fin 2
private abbrev X : I → C := fun _ => B
private abbrev Y : I → C := fun _ => Z
private abbrev f (i : I) : X i ⟶ Y i := biprod.fst
private abbrev g (i : I) : Y i ⟶ X i := biprod.inl

private abbrev componentKernel (i : I) : Z ⟶ kernel (f i) :=
  kernel.lift (f i) (biprod.inr : Z ⟶ B) (by simp)
private abbrev kernelInput : Z ⟶ ⨁ fun i : I => kernel (f i) :=
  biproduct.lift componentKernel

example : ∀ i : I, f i ≠ 0 := by
  intro i h
  have hi := congrArg (fun k => (biprod.inl : Z ⟶ B) ≫ k) h
  simp only [f, biprod.inl_fst, comp_zero] at hi
  have hv := ConcreteCategory.congr_hom hi (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

example (i : I) : kernelInput ≫ (biproductKernelIso f).hom ≫
    kernel.ι (biproduct.map f) ≫ biproduct.π X i = (biprod.inr : Z ⟶ B) := by
  rw [← Category.assoc (biproductKernelIso f).hom (kernel.ι (biproduct.map f))
    (biproduct.π X i), biproductKernelIso_hom_comp_ι]
  simp only [biproductKernelInclusion, Category.assoc, biproduct.map_π,
    biproduct.lift_π_assoc, componentKernel, kernel.lift_ι]

example (i : I) : (kernelInput ≫ (biproductKernelIso f).hom ≫
    kernel.ι (biproduct.map f) ≫ biproduct.π X i ≫ (biprod.snd : B ⟶ Z)).hom
      (1 : ℤ) = 1 := by
  rw [← Category.assoc (biproductKernelIso f).hom (kernel.ι (biproduct.map f))
    (biproduct.π X i ≫ (biprod.snd : B ⟶ Z)), biproductKernelIso_hom_comp_ι]
  simpa only [biproductKernelInclusion, Category.assoc, biproduct.map_π_assoc,
    biproduct.lift_π_assoc, componentKernel, kernel.lift_ι_assoc, biprod.inr_snd] using
      (show (ModuleCat.Hom.hom (𝟙 Z : Z ⟶ Z)) (1 : ℤ) = 1 from rfl)

private abbrev rawQuotient : Z ⟶ ⨁ X :=
  biproduct.lift (fun _ : I => (biprod.inr : Z ⟶ B))
private abbrev cokernelInput : Z ⟶ cokernel (biproduct.map g) :=
  rawQuotient ≫ cokernel.π (biproduct.map g)
private abbrev componentDetector (i : I) : cokernel (g i) ⟶ Z :=
  cokernel.desc (g i) (biprod.snd : B ⟶ Z) (by simp)

example : ∀ i : I, g i ≠ 0 := by
  intro i h
  have hi := congrArg (fun k => k ≫ (biprod.fst : B ⟶ Z)) h
  simp only [g, biprod.inl_fst, zero_comp] at hi
  have hv := ConcreteCategory.congr_hom hi (1 : ℤ)
  change (1 : ℤ) = 0 at hv
  norm_num at hv

private lemma quotient_value (i : I) : cokernelInput ≫ (biproductCokernelIso g).hom ≫
    biproduct.π (fun j : I => cokernel (g j)) i ≫ componentDetector i = 𝟙 Z := by
  rw [cokernelInput, Category.assoc, ← Category.assoc (cokernel.π (biproduct.map g))
    (biproductCokernelIso g).hom
    (biproduct.π (fun j : I => cokernel (g j)) i ≫ componentDetector i),
    π_comp_biproductCokernelIso_hom]
  simp only [biproductCokernelQuotient, Category.assoc, biproduct.map_π_assoc,
    rawQuotient, biproduct.lift_π_assoc, componentDetector, cokernel.π_desc,
    biprod.inr_snd]

example (i : I) : (cokernelInput ≫ (biproductCokernelIso g).hom ≫
    biproduct.π (fun j : I => cokernel (g j)) i ≫ componentDetector i).hom (1 : ℤ) = 1 := by
  rw [quotient_value]
  rfl

example : cokernelInput ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom (quotient_value (0 : I)) (1 : ℤ)
  rw [h, zero_comp] at hv
  change (0 : ℤ) = 1 at hv
  norm_num at hv

end BiproductKernelCokernelIntegerTests
