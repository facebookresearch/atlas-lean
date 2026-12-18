/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Semilinear refinement of the original native Ext change

Use the existing native exact-functor map, degree-zero source precomposition and
degree-zero target postcomposition. The source and target coefficient modules are
the existing intrinsic source-End modules with native scalar restriction.
For \(\chi:A\to B\), an actual source intertwining square gives semilinearity
over \(\chi^{op}\). No invertibility of the scalar map is required.

The native additive composite has a unique semilinear refinement. This file
constructs no second Ext map, module action or coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uC vC wC uD vD wD uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} {X' Y' : D}
  (ρ : A →+* End X) (σ : B →+* End X') (χ : A →+* B)
  (u : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y')
  (hu : ∀ a : A, (σ (χ a)).asHom ≫ u = u ≫ F.map (ρ a).asHom)
  (n : ℕ)

local notation "M₀" =>
  (ModuleCat.restrictScalars ρ.op).obj (SourceEnd.object X n Y)
local notation "M₁" =>
  (ModuleCat.restrictScalars σ.op).obj (SourceEnd.object X' n Y')
local notation "Φ" =>
  ((mk₀ g).postcomp X' (add_zero n)).comp
    (((mk₀ u).precomp (F.obj Y) (zero_add n)).comp (F.mapExtAddHom X Y n))

/-- **The original source square intertwines native Ext precomposition.**
For the displayed `F`, coefficient maps `ρ`, `σ`, `χ`, source map `u`,
`a : A` and `β : Ext (F X) (F Y) n`, the original square gives
\([u]\smile[F\rho(a)]\smile\beta=[\sigma\chi(a)]\smile[u]\smile\beta\).

Source: derived here.
-/
include hu in
theorem native_source_intertwining (a : A) (β : Ext.{wD} (F.obj X) (F.obj Y) n) :
    (mk₀ u).comp ((mk₀ (F.map (ρ a).asHom)).comp β (zero_add n)) (zero_add n) =
      (mk₀ (σ (χ a)).asHom).comp ((mk₀ u).comp β (zero_add n)) (zero_add n) := by
  rw [mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc, hu a]

/-- **Native exact-functor transport retains the original coefficient scalar.**
For `a : Aᵐᵒᵖ` and `α` in the existing module `M₀`,
\(F_*(a\alpha)=[F\rho(a^{unop})]\smile F_*\alpha\).

Source: derived here.
-/
theorem native_exact_source_scalar (a : Aᵐᵒᵖ) (α : M₀) :
    (show Ext.{wC} X Y n from a • α).mapExactFunctor F =
      (mk₀ (F.map (ρ a.unop).asHom)).comp
        (show Ext.{wC} X Y n from α).mapExactFunctor F (zero_add n) := by
  change ((mk₀ (ρ a.unop).asHom).comp
    (show Ext.{wC} X Y n from α) (zero_add n)).mapExactFunctor F = _
  rw [mapExactFunctor_comp, mapExactFunctor_mk₀]

/-- **The original native composite is semilinear under an arbitrary scalar map.**
For the displayed exact `F`, actual source square `hu`, target map `g`,
`a : Aᵐᵒᵖ` and `α : M₀`, one has \(\Phi(a\alpha)=\chi^{op}(a)\Phi(\alpha)\).
The modules are the existing source-End modules with native scalar restriction.

Source: derived here.
-/
include hu in
theorem native_change_semilinear (a : Aᵐᵒᵖ) (α : M₀) :
    (show M₁ from Φ (a • α)) = χ.op a • (show M₁ from Φ α) := by
  change ((mk₀ u).comp (show Ext.{wC} X Y n from a • α).mapExactFunctor F
      (zero_add n)).comp (mk₀ g) (add_zero n) =
    (mk₀ (σ (χ a.unop)).asHom).comp
      (((mk₀ u).comp (show Ext.{wC} X Y n from α).mapExactFunctor F
        (zero_add n)).comp (mk₀ g) (add_zero n)) (zero_add n)
  rw [native_exact_source_scalar]
  calc
    _ = ((mk₀ (σ (χ a.unop)).asHom).comp
        ((mk₀ u).comp (show Ext.{wC} X Y n from α).mapExactFunctor F
          (zero_add n)) (zero_add n)).comp (mk₀ g) (add_zero n) := by
      exact congrArg (fun β : Ext.{wD} X' (F.obj Y) n => β.comp (mk₀ g) (add_zero n))
        (native_source_intertwining F ρ σ χ u hu n a.unop
          (show Ext.{wC} X Y n from α).mapExactFunctor F)
    _ = _ := comp_assoc_of_third_deg_zero (mk₀ (σ (χ a.unop)).asHom)
      ((mk₀ u).comp (show Ext.{wC} X Y n from α).mapExactFunctor F (zero_add n))
      (mk₀ g) (zero_add n)

/-- **The original additive composite has a unique semilinear refinement.**
For `F`, `ρ`, `σ`, `χ`, `u`, `g`, `hu` and `n`, there is exactly one
\(\chi^{op}\)-semilinear map `M₀ → M₁` whose additive map is the existing `Φ`.

Source: derived here.
-/
include hu in
theorem native_change_unique_semilinear :
    ∃! L : M₀ →ₛₗ[χ.op] M₁, L.toAddMonoidHom = Φ := by
  let L : M₀ →ₛₗ[χ.op] M₁ :=
    { toFun := Φ
      map_add' := Φ.map_add
      map_smul' := native_change_semilinear F ρ σ χ u g hu n }
  refine ⟨L, rfl, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro α
  exact congrArg (fun f : M₀ →+ M₁ => f α) hL'

/-- **A source intertwining square remains valid after additive target transport.**
For an additive `H : D ⥤ E`, applying `H` to the actual source
square gives the corresponding square for `F ⋙ H`, with all coefficient maps retained.

Source: derived here.
-/
include hu in
theorem native_source_square_map {E : Type*} [Category* E] [Abelian E]
    (H : D ⥤ E) [H.Additive] (a : A) :
    H.map (σ (χ a)).asHom ≫ H.map u =
      H.map u ≫ (F ⋙ H).map (ρ a).asHom := by
  rw [← H.map_comp, ← H.map_comp, hu a]

/-- **The original native change is additive in the target coefficient map.**
For `g,h : F Y ⟶ Y'` and `α : Ext X Y n`, the actual target change
at `g+h` is the sum of the two unchanged native composites.

Source: derived here.
-/
theorem native_change_target_add (h : F.obj Y ⟶ Y') (α : Ext.{wC} X Y n) :
    ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ (g + h)) (add_zero n) =
      ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n) +
        ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ h) (add_zero n) := by
  rw [mk₀_add, comp_add]

/-- **The original native change is additive in the source map.**
For `u,v : X' ⟶ F X` and `α : Ext X Y n`, precomposition by `u+v`
followed by the same actual `g` is the sum of the two native composites.

Source: derived here.
-/
theorem native_change_source_add (v : X' ⟶ F.obj X) (α : Ext.{wC} X Y n) :
    ((mk₀ (u + v)).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n) =
      ((mk₀ u).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n) +
        ((mk₀ v).comp (α.mapExactFunctor F) (zero_add n)).comp (mk₀ g) (add_zero n) := by
  rw [mk₀_add, add_comp, add_comp]

end CategoryTheory.Abelian.Ext.CoefficientInterchange
