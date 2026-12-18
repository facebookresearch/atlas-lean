/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearTransformationCoherence
public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearGradedInterchange

/-!
# Unique semilinear composition for actual composable coefficient-ring changes

For exact additive `F : C ⥤ D`, `H : D ⥤ E`, actual coefficient maps
`χ : A → B`, `ψ : B → T` and original source/target factors, the public
native change composition and source square earn one unique semilinear
refinement of the composite change. Every pair of the original normalized
refinements composes to this same map.

The semilinear composition instance is proved locally from the actual
opposite-ring composite. No new linear-map, module or Ext factory is defined,
and no inverse ring homomorphism is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uC vC wC uD vD wD uE vE wE uA uB uT

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {A : Type uA} [Ring A] {B : Type uB} [Ring B] {T : Type uT} [Ring T]
  {X Y : C} {X' Y' : D} {X'' Y'' : E}
  (ρ : A →+* End X) (σ : B →+* End X') (ω : T →+* End X'')
  (χ : A →+* B) (ψ : B →+* T)
  (u : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y')
  (v : X'' ⟶ H.obj X') (h : H.obj Y' ⟶ Y'')
  (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom)
  (hv : ∀ b : B, (ω (ψ b)).asHom ≫ v = v ≫ H.map (σ b).asHom) (n : ℕ)

local notation "M₀" =>
  (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X n Y)
local notation "M₁" =>
  (ModuleCat.restrictScalars σ.op).obj (SourceEnd.object X' n Y')
local notation "M₂" =>
  (ModuleCat.restrictScalars ω.op).obj (SourceEnd.object X'' n Y'')
local notation "Φ₀₁" =>
  ((mk₀ g).postcomp X' (add_zero n)).comp
    (((mk₀ u).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom X Y n))
local notation "Φ₁₂" =>
  ((mk₀ h).postcomp X'' (add_zero n)).comp
    (((mk₀ v).precomp (H.obj Y') (zero_add n)).comp (H.mapExtAddHom X' Y' n))
local notation "Φ₀₂" =>
  ((mk₀ (H.map g ≫ h)).postcomp X'' (add_zero n)).comp
    (((mk₀ (v ≫ H.map u)).precomp ((F ⋙ H).obj Y) (zero_add n)).comp
      ((F ⋙ H).mapExtAddHom X Y n))

/-- **Every actual normalized semilinear pair composes to the same unique native refinement.**
For rings `A,B,T`, `χ : A → B`, `ψ : B → T`, the original representations
`ρ,σ,ω`, source squares `hu,hv`, exact `F,H`, source factors `u,v` and target
factors `g,h`, the composite refinement has scalar map `(ψ.comp χ).op`.
The native restricted Ext modules are `M₀,M₁,M₂`, and the original additive
changes are `Φ₀₁,Φ₁₂,Φ₀₂` above. Every normalized `L,M` satisfies `P=M.comp L`.

\(\exists!P:M_0\to_{(\psi\circ\chi)^{op}}M_2, \ \operatorname{add}(P)= \Phi_{02}; \quad
\operatorname{add}(L)= \Phi_{01}, \ \operatorname{add}(M)= \Phi_{12}\Longrightarrow P= M\circ L\).

Source: the public unique refinements and native exact-change composition.
-/
include hu hv in
theorem native_unique_composed_refinement :
    letI : RingHomCompTriple χ.op ψ.op (ψ.comp χ).op := ⟨rfl⟩
    ∃! P : M₀ →ₛₗ[(ψ.comp χ).op] M₂,
      P.toAddMonoidHom = Φ₀₂ ∧
        ∀ (L : M₀ →ₛₗ[χ.op] M₁) (M : M₁ →ₛₗ[ψ.op] M₂),
          L.toAddMonoidHom = Φ₀₁ → M.toAddMonoidHom = Φ₁₂ → P = M.comp L := by
  letI : RingHomCompTriple χ.op ψ.op (ψ.comp χ).op := ⟨rfl⟩
  obtain ⟨P, hP, huniq⟩ := CoefficientInterchange.native_change_unique_semilinear
    (F ⋙ H) ρ ω (ψ.comp χ) (v ≫ H.map u) (H.map g ≫ h)
    (CoefficientInterchange.native_composite_source_square F H ρ σ ω χ ψ u v hu hv) n
  refine ⟨P, ⟨hP, ?_⟩, ?_⟩
  · intro L M hL hM
    apply LinearMap.ext
    intro α
    change P α = M (L α)
    have hp := congrArg (fun p : M₀ →+ M₂ => p α) hP
    have hl := congrArg (fun p : M₀ →+ M₁ => p α) hL
    have hm := congrArg (fun p : M₁ →+ M₂ => p (L α)) hM
    calc
      P α = Φ₀₂ α := hp
      _ = Φ₁₂ (Φ₀₁ α) :=
        (CoefficientInterchange.native_change_composition F H α u g v h).symm
      _ = Φ₁₂ (L α) := congrArg Φ₁₂ hl.symm
      _ = M (L α) := hm.symm
  · intro P' hP'
    exact huniq P' hP'.1

end CategoryTheory.Abelian.Ext.TransformationInterchange
