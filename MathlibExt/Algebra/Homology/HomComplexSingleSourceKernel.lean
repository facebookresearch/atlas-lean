/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSource
public import MathlibExt.Algebra.Homology.HomComplexKernelNaturality

/-!
# Single-source coordinates of the original homogeneous kernel lift

In a preadditive category with finite limits, the existing homogeneous
kernel lift has the native termwise kernel lift as its single-source
coordinate. The comparison is the original evaluated complex kernel.

The coordinate detects the actual annihilation equation, and a coefficient
square carries its original inclusion to the original ambient component.
Neither an abelian-category hypothesis nor a cocycle equation is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteLimits C]
variable (U : C) {A B : CochainComplex C ℤ} (ε : A ⟶ B) (n : ℤ)

local instance singleSourceHasZeroObject : HasZeroObject C :=
  hasZeroObject_of_hasTerminal_object

local notation "S" => (HomologicalComplex.single C (.up ℤ) 0).obj U

/-- The original single-source coordinate detects annihilation by the
actual coefficient map, without a closed-cochain hypothesis. -/
theorem singleSourceHomAddEquiv_annihilated_iff (f : Cochain S A n) :
    f.comp (ofHom ε) (add_zero n) = 0 ↔
      singleSourceHomAddEquiv U A n f ≫ ε.f n = 0 := by
  constructor
  · intro hf
    have h := congrArg (singleSourceHomAddEquiv U B n) hf
    simpa only [singleSourceHomAddEquiv_comp_ofHom, map_zero] using h
  · intro hf
    apply (singleSourceHomAddEquiv U B n).injective
    rw [singleSourceHomAddEquiv_comp_ofHom, map_zero]
    exact hf

/-- The existing homogeneous lift has the original native term kernel
lift as coordinate, followed by the evaluated complex-kernel comparison. -/
theorem singleSourceHomAddEquiv_liftKernel (f : Cochain S A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε) n (liftKernel ε f hf) =
      kernel.lift (ε.f n) (singleSourceHomAddEquiv U A n f)
        ((singleSourceHomAddEquiv_annihilated_iff U ε n f).mp hf) ≫
          (PreservesKernel.iso (eval C (.up ℤ) n) ε).inv := by
  apply (cancel_mono (PreservesKernel.iso (eval C (.up ℤ) n) ε).hom).1
  apply (cancel_mono (kernel.ι (ε.f n))).1
  simp only [singleSourceHomAddEquiv_apply, liftKernel, mk_v, Category.assoc,
    Iso.inv_hom_id_assoc, kernel.lift_ι]

/-- Reading the same original complex-kernel inclusion recovers the
original ambient coordinate of the homogeneous lift. -/
theorem singleSourceHomAddEquiv_liftKernel_ι (f : Cochain S A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε) n (liftKernel ε f hf) ≫
        (kernel.ι ε).f n = singleSourceHomAddEquiv U A n f := by
  rw [← singleSourceHomAddEquiv_comp_ofHom, liftKernel_comp_ι]

variable {A₁ A₂ B₁ B₂ : CochainComplex C ℤ}

/-- An actual coefficient square preserves the post-inclusion coordinate
of every homogeneous kernel cochain through the same native kernel map. -/
theorem singleSourceHomAddEquiv_kernelMap_ι
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain S (kernel ε₁) n) :
    singleSourceHomAddEquiv U (kernel ε₂) n
        (f.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n)) ≫
          (kernel.ι ε₂).f n =
      (singleSourceHomAddEquiv U (kernel ε₁) n f ≫ (kernel.ι ε₁).f n) ≫ α.f n := by
  rw [← singleSourceHomAddEquiv_comp_ofHom, comp_kernel_map_ι,
    singleSourceHomAddEquiv_comp_ofHom, singleSourceHomAddEquiv_comp_ofHom]

/-- For an original lift, that same coefficient-square reader is the
actual ambient component acting on the original coordinate. -/
theorem singleSourceHomAddEquiv_liftKernel_kernelMap_ι
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain S A₁ n) (hf : f.comp (ofHom ε₁) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε₂) n
        ((liftKernel ε₁ f hf).comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n)) ≫
          (kernel.ι ε₂).f n = singleSourceHomAddEquiv U A₁ n f ≫ α.f n := by
  rw [singleSourceHomAddEquiv_kernelMap_ι, singleSourceHomAddEquiv_liftKernel_ι]

end CochainComplex.HomComplex.Cochain
