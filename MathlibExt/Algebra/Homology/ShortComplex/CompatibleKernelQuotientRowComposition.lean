/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleKernelQuotientRowNaturality

/-!
# Actual composition of compatible original kernel and quotient row morphisms

Original row morphisms and their three actual submodule containments compose.
The native quotient-row map and restricted submodule-row map respect these
compositions and identities on original representatives. This removes repeated
row-map transport proofs for connecting-map clients without changing any
kernel containment or defining another basic quotient map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]
  {S T U : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hT : T.ShortExact)
  (hU : U.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (L₁ : Submodule R T.X₁) (L₂ : Submodule R T.X₂) (L₃ : Submodule R T.X₃)
  (M₁ : Submodule R U.X₁) (M₂ : Submodule R U.X₂) (M₃ : Submodule R U.X₃)
  (kf : K₁ ≤ K₂.comap S.f.hom) (kg : K₂ ≤ K₃.comap S.g.hom)
  (lf : L₁ ≤ L₂.comap T.f.hom) (lg : L₂ ≤ L₃.comap T.g.hom)
  (mf : M₁ ≤ M₂.comap U.f.hom) (mg : M₂ ≤ M₃.comap U.g.hom)

/-- **Actual submodule-preserving original row morphisms compose their component containments.**
For φ:S→T,ψ:T→U and Kᵢ⊆φᵢ⁻¹Lᵢ,Lᵢ⊆ψᵢ⁻¹Mᵢ, the composite original
components preserve Kᵢ into Mᵢ. Each proof is actual function composition on
the original element, with no expected quotient or restricted-row morphism assumed.

Source: derived here.
-/
theorem compatibleRowMap_comp_containments (φ : S ⟶ T) (ψ : T ⟶ U)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom)
    (g₁ : L₁ ≤ M₁.comap ψ.τ₁.hom) (g₂ : L₂ ≤ M₂.comap ψ.τ₂.hom)
    (g₃ : L₃ ≤ M₃.comap ψ.τ₃.hom) :
    (K₁ ≤ M₁.comap (φ ≫ ψ).τ₁.hom) ∧
      (K₂ ≤ M₂.comap (φ ≫ ψ).τ₂.hom) ∧
      (K₃ ≤ M₃.comap (φ ≫ ψ).τ₃.hom) :=
  ⟨fun x hx => g₁ (h₁ hx), fun x hx => g₂ (h₂ hx), fun x hx => g₃ (h₃ hx)⟩

/-- **The actual original quotient-row maps respect source composition.**
For φ,ψ and their actual component containments, the native quotient-row map
for φ;ψ equals the composite of the two native quotient-row maps. Original
representative extensionality proves all three components and retains every
submodule and original sequence without extra exactness or splitting hypotheses.

Source: derived here.
-/
theorem compatibleQuotientRowMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom)
    (g₁ : L₁ ≤ M₁.comap ψ.τ₁.hom) (g₂ : L₂ ≤ M₂.comap ψ.τ₂.hom)
    (g₃ : L₃ ≤ M₃.comap ψ.τ₃.hom) :
    compatibleQuotientRowMap K₁ K₂ K₃ M₁ M₂ M₃ kf kg mf mg (φ ≫ ψ)
        (fun x hx => g₁ (h₁ hx)) (fun x hx => g₂ (h₂ hx)) (fun x hx => g₃ (h₃ hx)) =
      compatibleQuotientRowMap K₁ K₂ K₃ L₁ L₂ L₃ kf kg lf lg φ h₁ h₂ h₃ ≫
        compatibleQuotientRowMap L₁ L₂ L₃ M₁ M₂ M₃ lf lg mf mg ψ g₁ g₂ g₃ := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K₁.mkQ_surjective q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K₂.mkQ_surjective q
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := K₃.mkQ_surjective q
    rfl

/-- **The actual restricted submodule-row maps respect original source composition.**
For φ,ψ and the same necessary component containments, native restriction
along φ;ψ equals the composition of the two original restricted maps. All
three submodule values are exactly ψᵢ(φᵢ(x)), with no replacement kernel model.

Source: derived here.
-/
theorem compatibleSubmoduleRowMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (h₁ : K₁ ≤ L₁.comap φ.τ₁.hom) (h₂ : K₂ ≤ L₂.comap φ.τ₂.hom)
    (h₃ : K₃ ≤ L₃.comap φ.τ₃.hom)
    (g₁ : L₁ ≤ M₁.comap ψ.τ₁.hom) (g₂ : L₂ ≤ M₂.comap ψ.τ₂.hom)
    (g₃ : L₃ ≤ M₃.comap ψ.τ₃.hom) :
    compatibleSubmoduleRowMap K₁ K₂ K₃ M₁ M₂ M₃ kf kg mf mg (φ ≫ ψ)
        (fun x hx => g₁ (h₁ hx)) (fun x hx => g₂ (h₂ hx)) (fun x hx => g₃ (h₃ hx)) =
      compatibleSubmoduleRowMap K₁ K₂ K₃ L₁ L₂ L₃ kf kg lf lg φ h₁ h₂ h₃ ≫
        compatibleSubmoduleRowMap L₁ L₂ L₃ M₁ M₂ M₃ lf lg mf mg ψ g₁ g₂ g₃ := by
  apply ShortComplex.hom_ext
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

end CategoryTheory.ShortComplex
