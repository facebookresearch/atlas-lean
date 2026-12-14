/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSourceKernel
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Differential and coefficient-square readers of the original kernel lift

The differential of an original homogeneous lift has the original
ambient differential as its post-inclusion single-source coordinate.
Closedness is detected by the same original inclusion, and an actual
coefficient square commutes with this differential reader.

These are equalities of native categorical morphisms. They introduce no
element decoder, lift constructor or hypothesis on an expected homology map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  (U : C) {A B : CochainComplex C ℤ} (ε : A ⟶ B) (n : ℤ)

local notation "S" => (HomologicalComplex.single C (.up ℤ) 0).obj U

/-- The original lifted differential has the actual ambient differential
as its reader through the same complex-kernel inclusion. -/
theorem singleSourceHomAddEquiv_liftKernel_δ_ι (f : Cochain S A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε) (n + 1)
        (HomComplex.δ n (n + 1) (liftKernel ε f hf)) ≫ (kernel.ι ε).f (n + 1) =
      singleSourceHomAddEquiv U A n f ≫ A.d n (n + 1) := by
  rw [← singleSourceHomAddEquiv_comp_ofHom, ← HomComplex.δ_comp_ofHom,
    liftKernel_comp_ι, singleSourceHomAddEquiv_δ]

/-- The actual kernel lift is closed exactly when the original cochain
is closed. This uses the native inclusion's injectivity on cochains. -/
theorem liftKernel_δ_eq_zero_iff (f : Cochain S A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    HomComplex.δ n (n + 1) (liftKernel ε f hf) = 0 ↔
      HomComplex.δ n (n + 1) f = 0 := by
  constructor
  · intro hδ
    have h := congrArg (fun z : Cochain S (kernel ε) (n + 1) =>
      z.comp (ofHom (kernel.ι ε)) (add_zero (n + 1))) hδ
    rw [← HomComplex.δ_comp_ofHom, liftKernel_comp_ι, Cochain.zero_comp] at h
    exact h
  · intro hδ
    apply comp_ofHom_kernel_injective ε
    rw [← HomComplex.δ_comp_ofHom, liftKernel_comp_ι, hδ, Cochain.zero_comp]

/-- A map of the original single-source objects preserves the same
lifted differential reader by native single-map precomposition. -/
theorem singleSourceHomAddEquiv_liftKernel_precomp_δ_ι
    {V : C} (u : V ⟶ U) (f : Cochain S A n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    singleSourceHomAddEquiv V (kernel ε) (n + 1)
        (HomComplex.δ n (n + 1)
          ((ofHom ((HomologicalComplex.single C (.up ℤ) 0).map u)).comp
            (liftKernel ε f hf) (zero_add n))) ≫ (kernel.ι ε).f (n + 1) =
      u ≫ singleSourceHomAddEquiv U A n f ≫ A.d n (n + 1) := by
  rw [← singleSourceHomAddEquiv_comp_ofHom, ← HomComplex.δ_comp_ofHom,
    comp_assoc_of_first_is_zero_cochain, liftKernel_comp_ι,
    singleSourceHomAddEquiv_δ, singleSourceHomAddEquiv_ofHom_comp, Category.assoc]

variable {A₁ A₂ B₁ B₂ : CochainComplex C ℤ}

/-- Differential and native coefficient-kernel transport have one
original ambient reader, with both operations retained in the statement. -/
theorem singleSourceHomAddEquiv_liftKernel_kernelMap_δ_ι
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain S A₁ n) (hf : f.comp (ofHom ε₁) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε₂) (n + 1)
        (HomComplex.δ n (n + 1)
          ((liftKernel ε₁ f hf).comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n))) ≫
            (kernel.ι ε₂).f (n + 1) =
      (singleSourceHomAddEquiv U A₁ n f ≫ A₁.d n (n + 1)) ≫ α.f (n + 1) := by
  rw [HomComplex.δ_comp_ofHom, singleSourceHomAddEquiv_kernelMap_ι,
    singleSourceHomAddEquiv_liftKernel_δ_ι]

/-- The same reader is also the mapped original coordinate followed by
the target differential, by the actual chain-map square. -/
theorem singleSourceHomAddEquiv_liftKernel_kernelMap_δ_ι_target
    (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain S A₁ n) (hf : f.comp (ofHom ε₁) (add_zero n) = 0) :
    singleSourceHomAddEquiv U (kernel ε₂) (n + 1)
        (HomComplex.δ n (n + 1)
          ((liftKernel ε₁ f hf).comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n))) ≫
            (kernel.ι ε₂).f (n + 1) =
      (singleSourceHomAddEquiv U A₁ n f ≫ α.f n) ≫ A₂.d n (n + 1) := by
  rw [singleSourceHomAddEquiv_liftKernel_kernelMap_δ_ι, Category.assoc,
    ← α.comm, ← Category.assoc]

end CochainComplex.HomComplex.Cochain
