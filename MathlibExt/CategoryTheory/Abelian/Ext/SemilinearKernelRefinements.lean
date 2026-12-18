/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearRetractInterchange

/-!
# Unique native submodule and semilinear refinements of the actual Ext kernel

The already constructed additive source kernel is stable under its actual
source coefficients. It consequently has exactly one native submodule structure
inside the existing source-End module. The native exact/source/target composite
has exactly one semilinear refinement on those original kernels.

All refinements use native linear-map domain and codomain restriction. No second
kernel, module action or Ext-map factory is defined, and no expected refinement
or image equality is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uC vC wC uD vD wD uA uB

section OriginalKernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {X Y Z : C} (r : Retract X Y) {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y))) (n : ℕ)

local notation "ρ₀" =>
  (Subring.centralizer ({retractEndProjector r} : Set (End Y))).subtype.comp ρ
local notation "M₀" => (ModuleCat.restrictScalars ρ₀.op).obj (SourceEnd.object Y n Z)

/-- **The existing original Ext kernel has a unique native submodule refinement.**
For actual `r`, centralizer representation `ρ` and degree `n`, there is
exactly one `Aᵐᵒᵖ`-submodule of `M₀` whose carrier is \(R\alpha=0\).

Source: derived here.
-/
theorem sourceKernel_unique_submodule :
    ∃! K : Submodule Aᵐᵒᵖ M₀, (K : Set M₀) = {α | sourceRestriction r n Z α = 0} := by
  obtain ⟨L, hL, _⟩ := sourceRestriction_unique_linear r ρ n (Z := Z)
  have hk : (L.ker : Set M₀) = {α | sourceRestriction r n Z α = 0} := by
    apply Set.ext
    intro α
    change L α = 0 ↔ sourceRestriction r n Z α = 0
    rw [show L α = sourceRestriction r n Z α from
      congrArg (fun f : M₀ →+ _ => f α) hL]
  refine ⟨L.ker, hk, ?_⟩
  intro K hK
  apply SetLike.coe_injective
  exact hK.trans hk.symm

/-- **The native submodule refinement retains every original kernel representative.**
For any actual refinement `K` of the original kernel, membership of an
original larger class `α` is exactly the unchanged equation \(R\alpha=0\).

Source: derived here.
-/
theorem sourceKernel_refinement_mem (K : Submodule Aᵐᵒᵖ M₀)
    (hK : (K : Set M₀) = {α | sourceRestriction r n Z α = 0}) (α : M₀) :
    α ∈ K ↔ sourceRestriction r n Z α = 0 := by
  change α ∈ (K : Set M₀) ↔ _
  rw [hK] <;> rfl

end OriginalKernel

section KernelChange

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y Z : C} {X' Y' Z' : D} (r : Retract X Y) (s : Retract X' Y')
  (u : X' ⟶ F.obj X) (v : Y' ⟶ F.obj Y) (g : F.obj Z ⟶ Z')
  (hi : s.i ≫ v = u ≫ F.map r.i) (n : ℕ)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector s} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (σ (χ a)).val.asHom ≫ v = v ≫ F.map (ρ a).val.asHom)

local notation "ρ₀" =>
  (Subring.centralizer ({retractEndProjector r} : Set (End Y))).subtype.comp ρ
local notation "σ₀" =>
  (Subring.centralizer ({retractEndProjector s} : Set (End Y'))).subtype.comp σ
local notation "M₀" => (ModuleCat.restrictScalars ρ₀.op).obj (SourceEnd.object Y n Z)
local notation "M₁" => (ModuleCat.restrictScalars σ₀.op).obj (SourceEnd.object Y' n Z')
local notation "Γ" =>
  ((mk₀ g).postcomp Y' (add_zero n)).comp
    (((mk₀ v).precomp (F.obj Z) (zero_add n)).comp (F.mapExtAddHom Y Z n))

/-- **The unchanged native Ext composite maps actual kernel submodules into each other.**
For actual refinements `K₀`, `K₁` of the original kernels and `α : K₀`,
the original inclusion square proves \(\Gamma(\alpha.val)\in K₁\).

Source: derived here.
-/
include hi in
theorem native_change_refined_kernel_mem
    (K₀ : Submodule Aᵐᵒᵖ M₀) (K₁ : Submodule Bᵐᵒᵖ M₁)
    (h₀ : (K₀ : Set M₀) = {α | sourceRestriction r n Z α = 0})
    (h₁ : (K₁ : Set M₁) = {α | sourceRestriction s n Z' α = 0}) (α : K₀) :
    (show M₁ from Γ α.val) ∈ K₁ := by
  apply (sourceKernel_refinement_mem s σ n K₁ h₁ _).mpr
  have hα := (sourceKernel_refinement_mem r ρ n K₀ h₀ α.val).mp α.property
  have hR := native_change_restriction F r s u v g hi n (show Ext.{wC} Y Z n from α.val)
  simpa only [hα, map_zero] using hR

/-- **The original kernel change has a unique semilinear refinement on actual submodules.**
For original refinements `K₀`, `K₁`, actual source squares `hi`, `hv` and scalar
map `χ`, there is exactly one `χᵒᵖ`-semilinear map whose values are the native `Γ`.

Source: derived here.
-/
include hi hv in
theorem native_change_unique_kernel_semilinear
    (K₀ : Submodule Aᵐᵒᵖ M₀) (K₁ : Submodule Bᵐᵒᵖ M₁)
    (h₀ : (K₀ : Set M₀) = {α | sourceRestriction r n Z α = 0})
    (h₁ : (K₁ : Set M₁) = {α | sourceRestriction s n Z' α = 0}) :
    ∃! L : K₀ →ₛₗ[χ.op] K₁, ∀ α : K₀, (L α).val = Γ α.val := by
  obtain ⟨L, hL, _⟩ := native_change_unique_semilinear F ρ₀ σ₀ χ v g hv n
  have hval (α : K₀) : L α.val = Γ α.val :=
    congrArg (fun f : M₀ →+ M₁ => f α.val) hL
  have hmem (α : K₀) : L α.val ∈ K₁ := by
    rw [hval]
    exact native_change_refined_kernel_mem F r s u v g hi n ρ σ K₀ K₁ h₀ h₁ α
  let Kmap : K₀ →ₛₗ[χ.op] K₁ := (L.domRestrict K₀).codRestrict K₁ hmem
  refine ⟨Kmap, hval, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro α
  apply Subtype.ext
  exact (hL' α).trans (hval α).symm

end KernelChange

end CategoryTheory.Abelian.Ext.CoefficientInterchange
