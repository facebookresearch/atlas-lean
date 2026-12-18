/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearNativeChange
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractWeighted
public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractCentralizerIntertwiners

/-!
# Source coefficients on the existing intrinsic Ext split chart

An actual ring representation in the centralizer of the original retract
projector acts on the larger native Ext group. The existing canonical compression
gives the smaller representation. Restriction and extension are linear for
these intrinsic source-End modules, and the original kernel is an actual
submodule. The proof uses the original inclusion/projection squares.

No new module, compression, Ext map or splitting factory is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Abelian.Ext.CoefficientInterchange

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C} (r : Retract X Y)
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))
  (n : ℕ)

local notation "ρ₀" =>
  (Subring.centralizer ({retractEndProjector r} : Set (End Y))).subtype.comp ρ
local notation "ρ₁" => (retractCentralizerAction r).comp ρ
local notation "M₀" => (ModuleCat.restrictScalars ρ₀.op).obj (SourceEnd.object Y n Z)
local notation "M₁" => (ModuleCat.restrictScalars ρ₁.op).obj (SourceEnd.object X n Z)

/-- **The original split inclusion intertwines canonical compressed source coefficients.**
For `a` in the actual projector centralizer, \(i\circ c(a)=a\circ i\),
written with the native diagrammatic composition order in the statement.
This wrapper reuses the existing public source inclusion intertwiner.

Source: derived here.
-/
theorem centralizer_source_inclusion
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    (retractCentralizerAction r a).asHom ≫ r.i = r.i ≫ a.val.asHom :=
  retractCentralizerAction_inclusion r a

/-- **The original split projection intertwines the same compressed coefficients.**
For `a` in the projector centralizer, \(c(a)\circ r=r\circ a\).
This wrapper reuses the existing public source retraction intertwiner.

Source: derived here.
-/
theorem centralizer_source_projection
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    r.r ≫ (retractCentralizerAction r a).asHom = a.val.asHom ≫ r.r :=
  (retractCentralizerAction_retraction r a).symm

/-- **Existing native Ext restriction is linear for the original source coefficients.**
For actual `r`, centralizer representation `ρ`, `a : Aᵐᵒᵖ` and `α : M₀`,
\(R(a\alpha)=aR\alpha\) in the existing smaller source-End module `M₁`.

Source: derived here.
-/
theorem sourceRestriction_source_scalar (a : Aᵐᵒᵖ) (α : M₀) :
    (show M₁ from sourceRestriction r n Z (a • α)) =
      a • (show M₁ from sourceRestriction r n Z α) := by
  change (mk₀ r.i).comp ((mk₀ (ρ a.unop).val.asHom).comp
      (show Ext.{w} Y Z n from α) (zero_add n)) (zero_add n) =
    (mk₀ (retractCentralizerAction r (ρ a.unop)).asHom).comp
      ((mk₀ r.i).comp (show Ext.{w} Y Z n from α) (zero_add n)) (zero_add n)
  rw [mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc, centralizer_source_inclusion]

/-- **Existing native Ext extension is linear for the same original coefficients.**
For `β : M₁` and `a : Aᵐᵒᵖ`, \(E(a\beta)=aE\beta\) in `M₀`.

Source: derived here.
-/
theorem sourceExtension_source_scalar (a : Aᵐᵒᵖ) (β : M₁) :
    (show M₀ from sourceExtension r n Z (a • β)) =
      a • (show M₀ from sourceExtension r n Z β) := by
  change (mk₀ r.r).comp
      ((mk₀ (retractCentralizerAction r (ρ a.unop)).asHom).comp
        (show Ext.{w} X Z n from β) (zero_add n)) (zero_add n) =
    (mk₀ (ρ a.unop).val.asHom).comp
      ((mk₀ r.r).comp (show Ext.{w} X Z n from β) (zero_add n)) (zero_add n)
  rw [mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc, centralizer_source_projection]

/-- **The original complementary class commutes with source coefficients.**
For `a : Aᵐᵒᵖ` and `α : M₀`, the actual larger representative satisfies
\((K(a\alpha)).val=a(K\alpha).val\).

Source: derived here.
-/
theorem sourceKernelPart_source_scalar (a : Aᵐᵒᵖ) (α : M₀) :
    (show M₀ from (sourceKernelPart r n Z (a • α)).val) =
      a • (show M₀ from (sourceKernelPart r n Z α).val) := by
  change (show M₀ from a • α - sourceExtension r n Z
      (sourceRestriction r n Z (a • α))) =
    a • (show M₀ from α - sourceExtension r n Z (sourceRestriction r n Z α))
  rw [sourceRestriction_source_scalar, sourceExtension_source_scalar, smul_sub]

/-- **The existing actual source kernel is stable under the source coefficient ring.**
For `a : Aᵐᵒᵖ` and `k : ker R`, the original larger scalar class \(a\,k.val\)
still belongs to the same native additive kernel.

Source: derived here.
-/
theorem sourceKernel_source_scalar_mem (a : Aᵐᵒᵖ) (k : sourceKernel r n Z) :
    (show M₀ from a • (show M₀ from k.val)) ∈ sourceKernel r n Z := by
  change sourceRestriction r n Z (a • (show M₀ from k.val)) = 0
  have h := sourceRestriction_source_scalar r ρ n a (show M₀ from k.val)
  simpa only [k.property, smul_zero] using h

/-- **The original restriction has a unique linear refinement on the existing modules.**
For `r`, `ρ` and `n`, there is exactly one `Aᵐᵒᵖ`-linear map `M₀ → M₁`
whose additive map is the already constructed native restriction.

Source: derived here.
-/
theorem sourceRestriction_unique_linear :
    ∃! L : M₀ →ₗ[Aᵐᵒᵖ] M₁, L.toAddMonoidHom = sourceRestriction r n Z := by
  let L : M₀ →ₗ[Aᵐᵒᵖ] M₁ :=
    { toFun := sourceRestriction r n Z
      map_add' := (sourceRestriction r n Z).map_add
      map_smul' := sourceRestriction_source_scalar r ρ n }
  refine ⟨L, rfl, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro α
  exact congrArg (fun f : M₀ →+ M₁ => f α) hL'

/-- **The original extension has its unique linear refinement in the other direction.**
For the same actual modules, exactly one linear map `M₁ → M₀` has
the already constructed native additive extension map.

Source: derived here.
-/
theorem sourceExtension_unique_linear :
    ∃! L : M₁ →ₗ[Aᵐᵒᵖ] M₀, L.toAddMonoidHom = sourceExtension r n Z := by
  let L : M₁ →ₗ[Aᵐᵒᵖ] M₀ :=
    { toFun := sourceExtension r n Z
      map_add' := (sourceExtension r n Z).map_add
      map_smul' := sourceExtension_source_scalar r ρ n }
  refine ⟨L, rfl, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro α
  exact congrArg (fun f : M₁ →+ M₀ => f α) hL'

/-- **Both original split coordinates commute with the same source coefficient.**
For `a : Aᵐᵒᵖ` and `α : M₀`, the smaller coordinate has scalar `a` in `M₁`
and the actual kernel representative has scalar `a` in `M₀`.

Source: derived here.
-/
theorem sourceSplitEquiv_source_scalar (a : Aᵐᵒᵖ) (α : M₀) :
    ((show M₁ from (sourceSplitEquiv r n Z (a • α)).1),
      (show M₀ from (sourceSplitEquiv r n Z (a • α)).2.val)) =
    (a • (show M₁ from (sourceSplitEquiv r n Z α).1),
      a • (show M₀ from (sourceSplitEquiv r n Z α).2.val)) := by
  apply Prod.ext
  · exact sourceRestriction_source_scalar r ρ n a α
  · exact sourceKernelPart_source_scalar r ρ n a α

end CategoryTheory.Abelian.Ext.CoefficientInterchange
