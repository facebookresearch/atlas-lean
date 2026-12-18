/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningRetractCriteria

/-!
# Exact existence criteria for native coefficient-linear source refinements

The actual coefficient source equations are sufficient for the constructed
native Ext refinements and are necessary at the degree-zero identity target.
Thus existence for all actual target objects and degrees is exactly that
original source condition. Scalar restriction tests the same source equations
on the ring-map image; a surjective coefficient map reflects the full condition.
No analogous necessity is asserted for a quotient which may lose information.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w uB uD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {B : Type uB} [Ring B] {M M' : C}
  (θ : B →+* (End M)ᵐᵒᵖ) (θ' : B →+* (End M')ᵐᵒᵖ) (u : M' ⟶ M)

/-- **Degree-zero native coefficient-linear refinement exists exactly under original source
intertwiners.**
For actual `θ,θ',u`, a module morphism at target `M` agreeing with native
precomposition exists iff every original coefficient source square commutes.

Source: checked actual source refinement and native degree-zero identity necessity.
-/
theorem coefficientPrecomposition_zero_exists_iff :
    (∃ f : (ModuleCat.restrictScalars θ).obj (object M 0 M) ⟶
        (ModuleCat.restrictScalars θ').obj (object M' 0 M),
      ∀ α : Ext M M 0, f.hom α = (Ext.mk₀ u).comp α (zero_add 0)) ↔
      ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom := by
  constructor
  · rintro ⟨f, hf⟩
    exact coefficientPrecomposition_intertwining_necessary θ θ' u f hf
  · intro hu
    exact ⟨coefficientPrecomposition θ θ' u hu M 0,
      coefficientPrecomposition_apply θ θ' u hu M 0⟩

/-- **Native coefficient-linear source refinements in all degrees exist exactly under original
squares.**
For actual `θ,θ',u`, each actual target `Y` and degree `n` has a native source
refinement iff the original coefficient source morphisms satisfy all intertwining equations.

Source: checked native source refinements and the exact degree-zero existence criterion.
-/
theorem coefficientPrecomposition_all_exists_iff :
    (∀ Y : C, ∀ n : ℕ,
      ∃ f : (ModuleCat.restrictScalars θ).obj (object M n Y) ⟶
          (ModuleCat.restrictScalars θ').obj (object M' n Y),
        ∀ α : Ext M Y n, f.hom α = (Ext.mk₀ u).comp α (zero_add n)) ↔
      ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom := by
  constructor
  · intro h
    exact (coefficientPrecomposition_zero_exists_iff θ θ' u).mp (h M 0)
  · intro hu Y n
    exact ⟨coefficientPrecomposition θ θ' u hu Y n,
      coefficientPrecomposition_apply θ θ' u hu Y n⟩

/-- **Any two native coefficient-linear refinements with original source values agree.**
For actual `θ,θ',u,Y,n`, module morphisms with the same native source
precomposition values agree without an independently supplied source-linearity axiom.

Source: native module and linear-map extensionality on actual source Ext values.
-/
theorem coefficientPrecomposition_values_unique (Y : C) (n : ℕ)
    (f g : (ModuleCat.restrictScalars θ).obj (object M n Y) ⟶
      (ModuleCat.restrictScalars θ').obj (object M' n Y))
    (hf : ∀ α : Ext M Y n, f.hom α = (Ext.mk₀ u).comp α (zero_add n))
    (hg : ∀ α : Ext M Y n, g.hom α = (Ext.mk₀ u).comp α (zero_add n)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact (hf α).trans (hg α).symm

variable {D : Type uD} [Ring D]
  (ρ : D →+* (End M)ᵐᵒᵖ) (ρ' : D →+* (End M')ᵐᵒᵖ) (χ : B →+* D)

/-- **Restricted coefficient-linear refinement existence tests actual source squares on the ring-map
image.**
For actual `ρ,ρ',u,χ:B→D`, a native degree-zero refinement under composed
representations exists exactly when the original source equations hold at each `χ(b)`.

Source: exact native degree-zero existence criterion under actual representation composition.
-/
theorem coefficientPrecomposition_restricted_exists_iff :
    (∃ f : (ModuleCat.restrictScalars (ρ.comp χ)).obj (object M 0 M) ⟶
        (ModuleCat.restrictScalars (ρ'.comp χ)).obj (object M' 0 M),
      ∀ α : Ext M M 0, f.hom α = (Ext.mk₀ u).comp α (zero_add 0)) ↔
      ∀ b : B, (ρ' (χ b)).unop.asHom ≫ u = u ≫ (ρ (χ b)).unop.asHom :=
  coefficientPrecomposition_zero_exists_iff (ρ.comp χ) (ρ'.comp χ) u

/-- **Surjective actual coefficient restriction reflects the full original source intertwining
condition.**
For actual `ρ,ρ',u,χ:B→D`, every original coefficient is in the displayed
surjective ring-map image, so restricted source squares are exactly the full source equations.

Source: actual coefficient-ring surjectivity and original coefficient source equations.
-/
theorem coefficientIntertwining_restricted_iff_of_surjective (hχ : Function.Surjective χ) :
    (∀ b : B, (ρ' (χ b)).unop.asHom ≫ u = u ≫ (ρ (χ b)).unop.asHom) ↔
      ∀ d : D, (ρ' d).unop.asHom ≫ u = u ≫ (ρ d).unop.asHom := by
  constructor
  · intro h d
    obtain ⟨b, rfl⟩ := hχ d
    exact h b
  · intro h b
    exact h (χ b)

/-- **Surjective actual scalar restriction preserves and reflects native coefficient refinement
existence.**
For actual `ρ,ρ',u,χ:B→D`, the native degree-zero refinement exists under
restricted representations iff it exists over the full original coefficient ring.

Source: exact degree-zero existence and actual surjective coefficient-ring image reflection.
-/
theorem coefficientPrecomposition_exists_restrict_iff_of_surjective (hχ : Function.Surjective χ) :
    (∃ f : (ModuleCat.restrictScalars (ρ.comp χ)).obj (object M 0 M) ⟶
        (ModuleCat.restrictScalars (ρ'.comp χ)).obj (object M' 0 M),
      ∀ α : Ext M M 0, f.hom α = (Ext.mk₀ u).comp α (zero_add 0)) ↔
    (∃ f : (ModuleCat.restrictScalars ρ).obj (object M 0 M) ⟶
        (ModuleCat.restrictScalars ρ').obj (object M' 0 M),
      ∀ α : Ext M M 0, f.hom α = (Ext.mk₀ u).comp α (zero_add 0)) := by
  rw [coefficientPrecomposition_restricted_exists_iff,
    coefficientPrecomposition_zero_exists_iff]
  exact coefficientIntertwining_restricted_iff_of_surjective u ρ ρ' χ hχ

end CategoryTheory.Abelian.Ext.SourceEnd
