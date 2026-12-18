/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearGradedInterchange

/-!
# Unique linear Yoneda refinements and semilinear interchange

The original positive-degree right Yoneda map is linear for every source
coefficient representation on an existing intrinsic source-End module.
Its linear refinement is unique. Any semilinear refinements of the actual
native exact/source/target changes satisfy the corresponding graded square.

Only existing native Ext maps and modules occur. No new pairing, coefficient
functor or Ext map factory is constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uC vC wC uD vD wD uA uB

section Pairing

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {A : Type uA} [Ring A] {X Y Z : C}
  (ρ : A →+* End X) {p q t : ℕ} (β : Ext.{wC} Y Z q) (h : p + q = t)

local notation "Mₚ" => (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X p Y)
local notation "Mₜ" => (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X t Z)

/-- **The original graded right Yoneda map is linear for arbitrary source coefficients.**
For `ρ : A → End X`, `β : Ext Y Z q`, `h : p+q=t`, `a : Aᵐᵒᵖ` and `α : Mₚ`,
\((a\alpha)\smile\beta=a(\alpha\smile\beta)\) in the existing module `Mₜ`.

Source: derived here.
-/
theorem native_yoneda_source_linear (a : Aᵐᵒᵖ) (α : Mₚ) :
    (show Mₜ from (show Ext.{wC} X Y p from a • α).comp β h) =
      a • (show Mₜ from (show Ext.{wC} X Y p from α).comp β h) := by
  change ((mk₀ (ρ a.unop).asHom).comp (show Ext.{wC} X Y p from α)
    (zero_add p)).comp β h =
    (mk₀ (ρ a.unop).asHom).comp ((show Ext.{wC} X Y p from α).comp β h) (zero_add t)
  exact comp_assoc (mk₀ (ρ a.unop).asHom) α β (zero_add p) h (by simpa using h)

/-- **The original native right Yoneda map has a unique linear refinement.**
For `ρ`, `β` and `h`, there is exactly one `Aᵐᵒᵖ`-linear map `Mₚ → Mₜ`
whose additive map is native postcomposition with `β`.

Source: derived here.
-/
theorem native_yoneda_unique_linear :
    ∃! P : Mₚ →ₗ[Aᵐᵒᵖ] Mₜ, P.toAddMonoidHom = β.postcomp X h := by
  let P : Mₚ →ₗ[Aᵐᵒᵖ] Mₜ :=
    { toFun := β.postcomp X h
      map_add' := (β.postcomp X h).map_add
      map_smul' := native_yoneda_source_linear ρ β h }
  refine ⟨P, rfl, ?_⟩
  intro P' hP'
  apply LinearMap.ext
  intro α
  exact congrArg (fun f : Mₚ →+ Mₜ => f α) hP'

end Pairing

section Interchange

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y Z : C} {X' Z' : D} (ρ : A →+* End X) (σ : B →+* End X') (χ : A →+* B)
  (u : X' ⟶ F.obj X) (g : F.obj Z ⟶ Z')
  {p q t : ℕ} (β : Ext.{wC} Y Z q) (h : p + q = t)

local notation "Mₚ" => (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X p Y)
local notation "Mₜ" => (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X t Z)
local notation "Nₚ" => (ModuleCat.restrictScalars σ.op).obj (SourceEnd.object X' p (F.obj Y))
local notation "Nₜ" => (ModuleCat.restrictScalars σ.op).obj (SourceEnd.object X' t Z')
local notation "Φₚ" =>
  ((mk₀ (𝟙 (F.obj Y))).postcomp X' (add_zero p)).comp
    (((mk₀ u).precomp (F.obj Y) (zero_add p)).comp (F.mapExtAddHom X Y p))
local notation "Φₜ" =>
  ((mk₀ g).postcomp X' (add_zero t)).comp
    (((mk₀ u).precomp (F.obj Z) (zero_add t)).comp (F.mapExtAddHom X Z t))
local notation "β'" => (β.mapExactFunctor F).comp (mk₀ g) (add_zero q)

/-- **Every actual semilinear change refinement satisfies the original graded Yoneda square.**
For refinements `Lₚ`, `Lₜ` of the native changes and linear refinements `P`, `Q`
of right multiplication by `β`, `β'`, one has \(L_t(P\alpha)=Q(L_p\alpha)\).
All four maps have the specified native additive readers, whose existence is proved above.

Source: derived here.
-/
theorem native_refined_yoneda_interchange
    (Lₚ : Mₚ →ₛₗ[χ.op] Nₚ) (Lₜ : Mₜ →ₛₗ[χ.op] Nₜ)
    (P : Mₚ →ₗ[Aᵐᵒᵖ] Mₜ) (Q : Nₚ →ₗ[Bᵐᵒᵖ] Nₜ)
    (hLₚ : Lₚ.toAddMonoidHom = Φₚ) (hLₜ : Lₜ.toAddMonoidHom = Φₜ)
    (hP : P.toAddMonoidHom = β.postcomp X h)
    (hQ : Q.toAddMonoidHom = β'.postcomp X' h) (α : Mₚ) :
    Lₜ (P α) = Q (Lₚ α) := by
  have hp : P α = (show Mₜ from (show Ext.{wC} X Y p from α).comp β h) :=
    congrArg (fun f : Mₚ →+ Mₜ => f α) hP
  have hlp : Lₚ α = (show Nₚ from Φₚ α) :=
    congrArg (fun f : Mₚ →+ Nₚ => f α) hLₚ
  have hlt (γ : Mₜ) : Lₜ γ = (show Nₜ from Φₜ γ) :=
    congrArg (fun f : Mₜ →+ Nₜ => f γ) hLₜ
  have hq (γ : Nₚ) : Q γ = (show Nₜ from (show Ext.{wD} X' (F.obj Y) p from γ).comp β' h) :=
    congrArg (fun f : Nₚ →+ Nₜ => f γ) hQ
  rw [hp, hlt, hlp, hq]
  change ((mk₀ u).comp ((show Ext.{wC} X Y p from α).comp β h).mapExactFunctor F
    (zero_add t)).comp (mk₀ g) (add_zero t) =
    (((mk₀ u).comp (show Ext.{wC} X Y p from α).mapExactFunctor F
      (zero_add p)).comp (mk₀ (𝟙 (F.obj Y))) (add_zero p)).comp β' h
  rw [comp_mk₀_id]
  exact native_change_right_yoneda F α β h u g

end Interchange

end CategoryTheory.Abelian.Ext.CoefficientInterchange
