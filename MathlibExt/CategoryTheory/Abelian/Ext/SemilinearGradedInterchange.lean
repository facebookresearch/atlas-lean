/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearNativeChange
meta import Lean.Elab.Tactic.Omega

/-!
# Graded Yoneda interchange for the original semilinear native change

All expressions in this file are native Ext exact-functor maps and native
degree-zero pre/postcomposition. A positive-degree right factor remains a
positive-degree native Ext factor. The original semilinear change has its
ordered composition law, and an exact target functor commutes with that law.
No additional Ext map, coefficient-module action or comparison factory is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uC vC wC uD vD wD uE vE wE uA uB uT

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Every right Yoneda degree commutes with the original source-target change.**
For `α : Ext X Y p`, `β : Ext Y Z q`, `h : p + q = t`, actual
`u : X' ⟶ F X` and `g : F Z ⟶ Z'`, the native change of `α ⌣ β`
is the changed first factor paired with the target-changed native second factor.

Source: derived here.
-/
theorem native_change_right_yoneda {X Y Z : C} {X' Z' : D}
    {p q t : ℕ} (α : Ext.{wC} X Y p) (β : Ext.{wC} Y Z q) (h : p + q = t)
    (u : X' ⟶ F.obj X) (g : F.obj Z ⟶ Z') :
    ((mk₀ u).comp ((α.comp β h).mapExactFunctor F) (zero_add t)).comp
        (mk₀ g) (add_zero t) =
      ((mk₀ u).comp (α.mapExactFunctor F) (zero_add p)).comp
        ((β.mapExactFunctor F).comp (mk₀ g) (add_zero q)) h := by
  rw [mapExactFunctor_comp]
  calc
    _ = (((mk₀ u).comp (α.mapExactFunctor F) (zero_add p)).comp
        (β.mapExactFunctor F) h).comp (mk₀ g) (add_zero t) := by
      exact congrArg (fun γ : Ext.{wD} X' (F.obj Z) t => γ.comp (mk₀ g) (add_zero t))
        (comp_assoc (mk₀ u) (α.mapExactFunctor F) (β.mapExactFunctor F)
          (zero_add p) h (by simpa using h)).symm
    _ = _ := comp_assoc_of_third_deg_zero
      ((mk₀ u).comp (α.mapExactFunctor F) (zero_add p))
      (β.mapExactFunctor F) (mk₀ g) h

/-- **The original degree-zero pre/postchanges compose in their actual order.**
For `β : Ext X Y n`, source maps `u : X' ⟶ X`, `v : X'' ⟶ X'`
and target maps `g : Y ⟶ Y'`, `h : Y' ⟶ Y''`, the combined source
is `v ≫ u` and the combined target is `g ≫ h`.

Source: derived here.
-/
theorem native_prepost_composition {X X' X'' Y Y' Y'' : D} {n : ℕ}
    (β : Ext.{wD} X Y n) (u : X' ⟶ X) (v : X'' ⟶ X')
    (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    ((mk₀ v).comp (((mk₀ u).comp β (zero_add n)).comp
        (mk₀ g) (add_zero n)) (zero_add n)).comp (mk₀ h) (add_zero n) =
      ((mk₀ (v ≫ u)).comp β (zero_add n)).comp (mk₀ (g ≫ h)) (add_zero n) := by
  rw [← comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc,
    comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]

/-- **Exact target transport commutes with the unchanged native pre/postchange.**
For native exact `H : D ⥤ E`, `α : Ext X Y n`, source map `u` and target map `g`,
the native `H`-image is the change formed with `H(u)`, `H(g)` and `F ⋙ H`.

Source: derived here.
-/
theorem native_change_exact_interchange
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {X Y : C} {X' Y' : D} {n : ℕ} (α : Ext.{wC} X Y n)
    (u : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y') :
    (((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ g) (add_zero n)).mapExactFunctor H =
      ((mk₀ (H.map u)).comp (α.mapExactFunctor (F ⋙ H)) (zero_add n)).comp
        (mk₀ (H.map g)) (add_zero n) := by
  simp only [mapExactFunctor_comp, mapExactFunctor_mk₀, comp_mapExactFunctor]

/-- **Successive native exact changes retain the original composite source and target.**
For native exact `F`, `H`, original source maps `u`, `v` and target maps `g`, `h`,
two native changes agree with the `F ⋙ H` change at `v ≫ H(u)` and `H(g) ≫ h`.

Source: derived here.
-/
theorem native_change_composition
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {X Y : C} {X' Y' : D} {X'' Y'' : E} {n : ℕ}
    (α : Ext.{wC} X Y n) (u : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y')
    (v : X'' ⟶ H.obj X') (h : H.obj Y' ⟶ Y'') :
    ((mk₀ v).comp
      ((((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ g) (add_zero n)).mapExactFunctor H) (zero_add n)).comp
        (mk₀ h) (add_zero n) =
      ((mk₀ (v ≫ H.map u)).comp (α.mapExactFunctor (F ⋙ H)) (zero_add n)).comp
        (mk₀ (H.map g ≫ h)) (add_zero n) := by
  rw [native_change_exact_interchange]
  exact native_prepost_composition (α.mapExactFunctor (F ⋙ H))
    (H.map u) v (H.map g) h

/-- **The two actual coefficient-source squares give the composite scalar square.**
For coefficient rings `A`, `B`, `T`, maps `χ : A → B`, `ψ : B → T`,
actual source squares for `u` and `v` imply the square for `v ≫ H(u)`
and `ψ ∘ χ`. No inverse scalar map is an input.

Source: derived here.
-/
theorem native_composite_source_square
    (H : D ⥤ E) [H.Additive]
    {A : Type uA} [Ring A] {B : Type uB} [Ring B] {T : Type uT} [Ring T]
    {X : C} {X' : D} {X'' : E}
    (ρ : A →+* End X) (σ : B →+* End X') (τ : T →+* End X'')
    (χ : A →+* B) (ψ : B →+* T) (u : X' ⟶ F.obj X) (v : X'' ⟶ H.obj X')
    (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom)
    (hv : ∀ b : B, (τ (ψ b)).asHom ≫ v = v ≫ H.map (σ b).asHom) (a : A) :
    (τ ((ψ.comp χ) a)).asHom ≫ (v ≫ H.map u) =
      (v ≫ H.map u) ≫ (F ⋙ H).map (ρ a).asHom := by
  rw [← Category.assoc, hv (χ a), Category.assoc, ← H.map_comp, hu a,
    H.map_comp, Category.assoc]

/-- **The composed native change is semilinear for the actual composed scalar map.**
For the preceding actual `ρ`, `σ`, `τ`, `χ`, `ψ`, source squares and exact `F`, `H`,
the combined native change is semilinear over `(ψ ∘ χ)ᵒᵖ` in every degree.

Source: derived here.
-/
theorem native_change_composition_semilinear
    (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A : Type uA} [Ring A] {B : Type uB} [Ring B] {T : Type uT} [Ring T]
    {X Y : C} {X' Y' : D} {X'' Y'' : E}
    (ρ : A →+* End X) (σ : B →+* End X') (τ : T →+* End X'')
    (χ : A →+* B) (ψ : B →+* T) (u : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y')
    (v : X'' ⟶ H.obj X') (h : H.obj Y' ⟶ Y'')
    (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom)
    (hv : ∀ b : B, (τ (ψ b)).asHom ≫ v = v ≫ H.map (σ b).asHom)
    (n : ℕ) (a : Aᵐᵒᵖ)
    (α : (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X n Y)) :
    let M := (ModuleCat.restrictScalars τ.op).obj (SourceEnd.object X'' n Y'')
    (show M from ((mk₀ (v ≫ H.map u)).comp
      (show Ext.{wC} X Y n from a • α).mapExactFunctor (F ⋙ H) (zero_add n)).comp
      (mk₀ (H.map g ≫ h)) (add_zero n)) =
      (ψ.comp χ).op a • (show M from ((mk₀ (v ≫ H.map u)).comp
        (show Ext.{wC} X Y n from α).mapExactFunctor (F ⋙ H) (zero_add n)).comp
        (mk₀ (H.map g ≫ h)) (add_zero n)) := by
  exact native_change_semilinear (F ⋙ H) ρ τ (ψ.comp χ)
    (v ≫ H.map u) (H.map g ≫ h) (native_composite_source_square F H ρ σ τ χ ψ u v hu hv)
    n a α

end CategoryTheory.Abelian.Ext.CoefficientInterchange
