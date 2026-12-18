/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearNativeChange
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractScalarActions

/-!
# The actual source-retract square and the semilinear native Ext change

An exact functor `F` transports an original retract. An actual pair of source
maps from another retract supplies its inclusion and projection squares.
Native source precomposition, exact-functor transport and target postcomposition
then commute with the original restriction, extension and kernel projection.

An independent coefficient-ring map is used only through an actual source
intertwining square. The original kernel comparison is consequently semilinear
on its ambient source-End modules, without assuming any kernel or Ext outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe uC vC wC uD vD wD uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y Z : C} {X' Y' Z' : D} (r : Retract X Y) (s : Retract X' Y')
  (u : X' ⟶ F.obj X) (v : Y' ⟶ F.obj Y) (g : F.obj Z ⟶ Z')
  (hi : s.i ≫ v = u ≫ F.map r.i) (hr : s.r ≫ u = v ≫ F.map r.r)
  (n : ℕ)

local notation "Γ" =>
  ((mk₀ g).postcomp Y' (add_zero n)).comp
    (((mk₀ v).precomp (F.obj Z) (zero_add n)).comp (F.mapExtAddHom Y Z n))
local notation "Γs" =>
  ((mk₀ g).postcomp X' (add_zero n)).comp
    (((mk₀ u).precomp (F.obj Z) (zero_add n)).comp (F.mapExtAddHom X Z n))

/-- **The actual inclusion square commutes with the whole native Ext change.**
For exact `F`, original retracts `r`, `s`, source maps `u`, `v`, target map `g`
and actual square `hi`, \(R_s(\Gamma\alpha)=\Gamma_s(R_r\alpha)\).

Source: derived here.
-/
include hi in
theorem native_change_restriction (α : Ext.{wC} Y Z n) :
    sourceRestriction s n Z' (Γ α) = Γs (sourceRestriction r n Z α) := by
  have hR : sourceRestriction s n (F.obj Z)
      ((mk₀ v).comp (α.mapExactFunctor F) (zero_add n)) =
      (mk₀ u).comp (sourceRestriction (r.map F) n (F.obj Z)
        (α.mapExactFunctor F)) (zero_add n) := by
    change (mk₀ s.i).comp ((mk₀ v).comp (α.mapExactFunctor F) (zero_add n))
      (zero_add n) = (mk₀ u).comp
        ((mk₀ (F.map r.i)).comp (α.mapExactFunctor F) (zero_add n)) (zero_add n)
    rw [mk₀_comp_mk₀_assoc, hi, ← mk₀_comp_mk₀_assoc]
  change sourceRestriction s n Z'
    (((mk₀ v).comp (α.mapExactFunctor F) (zero_add n)).comp
      (mk₀ g) (add_zero n)) = _
  rw [sourceRestriction_comp, hR, sourceRestriction_mapExactFunctor] <;> rfl

/-- **The actual projection square commutes with the whole native Ext change.**
For the same original maps and `hr`, \(\Gamma(E_r\beta)=E_s(\Gamma_s\beta)\).

Source: derived here.
-/
include hr in
theorem native_change_extension (β : Ext.{wC} X Z n) :
    Γ (sourceExtension r n Z β) = sourceExtension s n Z' (Γs β) := by
  have hE : (mk₀ v).comp
      (sourceExtension (r.map F) n (F.obj Z) (β.mapExactFunctor F)) (zero_add n) =
      sourceExtension s n (F.obj Z)
        ((mk₀ u).comp (β.mapExactFunctor F) (zero_add n)) := by
    change (mk₀ v).comp ((mk₀ (F.map r.r)).comp (β.mapExactFunctor F)
      (zero_add n)) (zero_add n) = (mk₀ s.r).comp
        ((mk₀ u).comp (β.mapExactFunctor F) (zero_add n)) (zero_add n)
    rw [mk₀_comp_mk₀_assoc, ← hr, ← mk₀_comp_mk₀_assoc]
  change ((mk₀ v).comp (sourceExtension r n Z β).mapExactFunctor F
    (zero_add n)).comp (mk₀ g) (add_zero n) = _
  rw [← sourceExtension_mapExactFunctor, hE, sourceExtension_comp] <;> rfl

/-- **The original native kernel projection commutes with this combined change.**
For `α : Ext Y Z n`, \(\Gamma((K_r\alpha).val)=(K_s(\Gamma\alpha)).val\).

Source: derived here.
-/
include hi hr in
theorem native_change_kernelPart (α : Ext.{wC} Y Z n) :
    Γ (sourceKernelPart r n Z α).val = (sourceKernelPart s n Z' (Γ α)).val := by
  change Γ (α - sourceExtension r n Z (sourceRestriction r n Z α)) =
    Γ α - sourceExtension s n Z' (sourceRestriction s n Z' (Γ α))
  rw [map_sub, native_change_extension, native_change_restriction]

/-- **The unchanged native composite maps the actual original kernel into the new kernel.**
For `k : ker R_r`, the actual source square gives \(\Gamma(k.val)\in\ker R_s\).

Source: derived here.
-/
include hi in
theorem native_change_kernel_mem (k : sourceKernel r n Z) : Γ k.val ∈ sourceKernel s n Z' := by
  change sourceRestriction s n Z' (Γ k.val) = 0
  rw [native_change_restriction, k.property, map_zero]

/-- **The original split chart intertwines all three actual change operations.**
For `α : Ext Y Z n`, its changed smaller coordinate is \(\Gamma_s(R_r\alpha)\)
and its changed kernel representative is \(\Gamma((K_r\alpha).val)\).

Source: derived here.
-/
include hi hr in
theorem native_change_split_coordinates (α : Ext.{wC} Y Z n) :
    ((sourceSplitEquiv s n Z' (Γ α)).1, (sourceSplitEquiv s n Z' (Γ α)).2.val) =
      (Γs (sourceRestriction r n Z α), Γ (sourceKernelPart r n Z α).val) := by
  apply Prod.ext
  · exact native_change_restriction F r s u v g hi n α
  · exact (native_change_kernelPart F r s u v g hi hr n α).symm

variable {A : Type uA} [Ring A] {B : Type uB} [Ring B]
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

/-- **The combined native retract change is semilinear for the actual source-ring square.**
For `a : Aᵐᵒᵖ` and `α : M₀`, \(\Gamma(a\alpha)=\chi^{op}(a)\Gamma\alpha\)
in `M₁`, using the existing intrinsic source-End modules and actual square `hv`.

Source: derived here.
-/
include hv in
theorem native_retract_change_semilinear (a : Aᵐᵒᵖ) (α : M₀) :
    (show M₁ from Γ (a • α)) = χ.op a • (show M₁ from Γ α) :=
  native_change_semilinear F ρ₀ σ₀ χ v g hv n a α

/-- **The actual original kernel change is semilinear on its retained ambient modules.**
For `k : ker R_r` and `a : Aᵐᵒᵖ`, the source coefficient keeps `a·k.val`
in the original kernel, and its changed value is \(\chi^{op}(a)\Gamma(k.val)\).

Source: derived here.
-/
include hv in
theorem native_kernel_change_semilinear (a : Aᵐᵒᵖ) (k : sourceKernel r n Z) :
    (show M₀ from a • (show M₀ from k.val)) ∈ sourceKernel r n Z ∧
      (show M₁ from Γ (a • (show M₀ from k.val))) =
        χ.op a • (show M₁ from Γ k.val) := by
  exact ⟨sourceKernel_source_scalar_mem r ρ n a k,
    native_retract_change_semilinear F r s v g n ρ σ χ hv a
      (show M₀ from k.val)⟩

end CategoryTheory.Abelian.Ext.CoefficientInterchange
