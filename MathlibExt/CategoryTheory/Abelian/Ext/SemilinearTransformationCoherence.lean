/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceFamilyFunctorTransformation
public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearNativeChange

/-!
# Coherent unique semilinear refinements of the original transformation squares

The actual native Ext changes have the unique semilinear refinements already
provided by the public coefficient-interchange API. An arbitrary exact-functor
transformation gives one refinement with both original normalizations. For an
actual coefficient-source family, the two unique component refinements retain
the original index square. No new refinement or coefficient module is defined.

The source/target coefficient rings and the category object, Hom and Ext worlds
are independent. The actual `χ : A → B` is used in its forward opposite-ring
direction; no inverse scalar map or inverse transformation is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uI vI uC vC wC uD vD wD uA uB

section Transformation

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  {X Y : C} {X' Y' : D}
  (ρ : A →+* End X) (σ : B →+* End X') (χ : A →+* B)
  (u : X' ⟶ F.obj X) (g : G.obj Y ⟶ Y')
  (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom) (n : ℕ)

local notation "M₀" =>
  (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X n Y)
local notation "M₁" =>
  (ModuleCat.restrictScalars σ.op).obj (SourceEnd.object X' n Y')
local notation "ΦF" =>
  ((mk₀ (τ.app Y ≫ g)).postcomp X' (add_zero n)).comp
    (((mk₀ u).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom X Y n))
local notation "ΦG" =>
  ((mk₀ g).postcomp X' (add_zero n)).comp
    (((mk₀ (u ≫ τ.app X)).precomp (G.obj Y) (zero_add n)).comp (G.mapExtAddHom X Y n))

/-- **One unique semilinear map has both original arbitrary-transformation normalizations.**
For rings `A,B`, actual representations `ρ,σ`, `χ : A → B`, source `u`
satisfying its original coefficient square, arbitrary `τ : F ⟶ G`, and target `g`,
there is exactly one `χ.op`-semilinear map on the restricted native Ext objects
whose additive map is both `ΦF` and `ΦG`. The native modules are `M₀,M₁` above.

\(M_0= \operatorname{Res}_{\rho^{op}}\operatorname{Ext}_C^n(X, Y), \ M_1=
\operatorname{Res}_{\sigma^{op}}\operatorname{Ext}_D^n(X\prime, Y\prime),
\quad\exists!L:M_0\to_{\chi^{op}}M_1, \ \operatorname{add}(L)= \Phi_F= \Phi_G\).

Source: the public unique refinement and the new native transformation law.
-/
include hu in
theorem native_unique_transformation_refinement :
    ∃! L : M₀ →ₛₗ[χ.op] M₁, L.toAddMonoidHom = ΦF ∧ L.toAddMonoidHom = ΦG := by
  obtain ⟨L, hL, huniq⟩ := CoefficientInterchange.native_change_unique_semilinear
    F ρ σ χ u (τ.app Y ≫ g) hu n
  refine ⟨L, ⟨hL, ?_⟩, ?_⟩
  · apply AddMonoidHom.ext
    intro α
    have hα := congrArg (fun f : M₀ →+ M₁ => f α) hL
    exact hα.trans (native_change_transformation τ α u g)
  · intro L' hL'
    exact huniq L' hL'.1

end Transformation

section Indexed

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (U : I ⥤ C) (V : I ⥤ D) (η : V ⟶ U ⋙ F)
  (θ : A →+* End U) (σ : B →+* End V) (χ : A →+* B)
  (hη : ∀ a : A, (σ (χ a)).asHom ≫ η =
    η ≫ CategoryTheory.Functor.whiskerRight (θ a).asHom F)
  {i j : I} (f : i ⟶ j) {Z : C} {T : D} (g : F.obj Z ⟶ T) (n : ℕ)

local notation "ρᵢ" => (((evaluation I C).obj i).mapEndRingHom U).comp θ
local notation "ρⱼ" => (((evaluation I C).obj j).mapEndRingHom U).comp θ
local notation "σᵢ" => (((evaluation I D).obj i).mapEndRingHom V).comp σ
local notation "σⱼ" => (((evaluation I D).obj j).mapEndRingHom V).comp σ
local notation "Mᵢ" =>
  (ModuleCat.restrictScalars (ρᵢ).op).obj (SourceEnd.object (U.obj i) n Z)
local notation "Mⱼ" =>
  (ModuleCat.restrictScalars (ρⱼ).op).obj (SourceEnd.object (U.obj j) n Z)
local notation "Nᵢ" =>
  (ModuleCat.restrictScalars (σᵢ).op).obj (SourceEnd.object (V.obj i) n T)
local notation "Nⱼ" =>
  (ModuleCat.restrictScalars (σⱼ).op).obj (SourceEnd.object (V.obj j) n T)
local notation "Φᵢ" =>
  ((mk₀ g).postcomp (V.obj i) (add_zero n)).comp
    (((mk₀ (η.app i)).precomp (F.obj Z) (zero_add n)).comp
      (F.mapExtAddHom (U.obj i) Z n))
local notation "Φⱼ" =>
  ((mk₀ g).postcomp (V.obj j) (add_zero n)).comp
    (((mk₀ (η.app j)).precomp (F.obj Z) (zero_add n)).comp
      (F.mapExtAddHom (U.obj j) Z n))

/-- **The unique actual component refinements retain the original index naturality square.**
For an arbitrary index category `I`, `U,V,η`, natural End representations `θ,σ`,
`χ : A → B`, actual coefficient square `hη`, index arrow `f : i ⟶ j` and
target `g : F Z ⟶ T`, exactly one pair of component semilinear maps has the
original normalizations `Φᵢ,Φⱼ` and their native contravariant index square.
The native restricted coefficient objects are `Mᵢ,Mⱼ,Nᵢ,Nⱼ` above.

\(\rho_i= (\operatorname{ev}_i)_*\theta, \ \sigma_i= (\operatorname{ev}_i)_*\sigma; \quad M_i=
\operatorname{Res}_{\rho_i^{op}}\operatorname{Ext}_C^n(U_i, Z), \ N_i=
\operatorname{Res}_{\sigma_i^{op}}\operatorname{Ext}_D^n(V_i, T); \quad\exists!(L_i, L_j), \
\operatorname{add}(L_i)= \Phi_i, \ \operatorname{add}(L_j)= \Phi_j, \ L_iU(f)^*= V(f)^*L_j\).

Source: the public component refinements and the new original index law.
-/
include hη in
theorem native_unique_indexed_refinement_pair :
    ∃! P : (Mᵢ →ₛₗ[χ.op] Nᵢ) × (Mⱼ →ₛₗ[χ.op] Nⱼ),
      P.1.toAddMonoidHom = Φᵢ ∧ P.2.toAddMonoidHom = Φⱼ ∧
        ∀ α : Ext.{wC} (U.obj j) Z n,
          P.1 ((mk₀ (U.map f)).comp α (zero_add n)) =
            (mk₀ (V.map f)).comp (P.2 α) (zero_add n) := by
  obtain ⟨Lᵢ, hᵢ, uᵢ⟩ := CoefficientInterchange.native_change_unique_semilinear
    F ρᵢ σᵢ χ (η.app i) g
    (coefficient_source_square_evaluation F U V η θ σ χ hη i) n
  obtain ⟨Lⱼ, hⱼ, uⱼ⟩ := CoefficientInterchange.native_change_unique_semilinear
    F ρⱼ σⱼ χ (η.app j) g
    (coefficient_source_square_evaluation F U V η θ σ χ hη j) n
  refine ⟨(Lᵢ, Lⱼ), ⟨hᵢ, hⱼ, ?_⟩, ?_⟩
  · intro α
    have hiα := congrArg (fun L : Mᵢ →+ Nᵢ => L ((mk₀ (U.map f)).comp α (zero_add n))) hᵢ
    have hjα := congrArg (fun L : Mⱼ →+ Nⱼ => L α) hⱼ
    calc
      _ = Φᵢ ((mk₀ (U.map f)).comp α (zero_add n)) := hiα
      _ = (mk₀ (V.map f)).comp (Φⱼ α) (zero_add n) :=
        native_source_functor_naturality F U V η f α g
      _ = _ := congrArg
        (fun β : Ext.{wD} (V.obj j) T n => (mk₀ (V.map f)).comp β (zero_add n)) hjα.symm
  · intro P hP
    exact Prod.ext (uᵢ P.1 hP.1) (uⱼ P.2 hP.2.1)

end Indexed

end CategoryTheory.Abelian.Ext.TransformationInterchange
