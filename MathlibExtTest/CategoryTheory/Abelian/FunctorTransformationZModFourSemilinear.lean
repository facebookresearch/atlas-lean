/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.FunctorTransformationZModFourKernel
public import MathlibExt.CategoryTheory.Abelian.Ext.SemilinearTransformationCoherence

/-!
# A unique actual noncommutative-coefficient refinement with nonzero kernel

For `V = (ZMod 4)²`, the actual coefficient ring is the full noncommutative
`End V`. The original opposite-End action on `Ext⁰(V,V)` gives one unique
refinement of target doubling and source doubling. The native naturality
law identifies these maps without an inverse transformation. This same
unique refinement kills the proved nonzero mixed class `2E₁₁`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

local notation "M" =>
  (ModuleCat.restrictScalars (RingHom.id (End V)).op).obj (SourceEnd.object V 0 V)

/-- **The actual opposite-End refinement is unique and kills a proved nonzero mixed class.**
For `R = ZMod 4`, `V=R²`, `τ=id+id` and the full noncommutative ring `End V`,
let `M` be the native restricted `SourceEnd.object V 0 V` above. Exactly one
`id.op`-semilinear endomorphism has both the original target/source doubling
normalizations. Its value on `[A]·[τ_V]·[B]=2E₁₁` is zero, and that class is nonzero.

\(M= \operatorname{Res}_{\mathrm{id}^{op}}\operatorname{Ext}_R^0(V, V);
\quad\exists!L:M\to_{\mathrm{id}^{op}}M, \ L(\alpha)= \alpha[\tau_V]= [\tau_V]\alpha, \
L(\xi_{AB})= 0, \ \xi_{AB}\ne0\).

Source: the new simultaneous-refinement theorem and actual mixed-product controls.
-/
theorem actual_unique_semilinear_doubling_with_nonzero_kernel :
    ∃! L : M →ₛₗ[(RingHom.id (End V)).op] M,
      (∀ α : Ext.{0} V V 0, L α = α.comp (mk₀ (doubling.app V)) (add_zero 0)) ∧
      (∀ α : Ext.{0} V V 0, L α = (mk₀ (doubling.app V)).comp α (zero_add 0)) ∧
      L upperLower = 0 ∧ upperLower ≠ 0 := by
  obtain ⟨L, ⟨hF, hG⟩, _⟩ := TransformationInterchange.native_unique_transformation_refinement
    doubling (RingHom.id (End V)) (RingHom.id (End V)) (RingHom.id (End V))
    (𝟙 V) (𝟙 V) (by intro a; simp) 0
  have hp : ∀ α : Ext.{0} V V 0, L α = α.comp (mk₀ (doubling.app V)) (add_zero 0) := by
    intro α
    have hα := congrArg (fun f : M →+ M => f α) hF
    change L α = ((mk₀ (𝟙 V)).comp (α.mapExactFunctor (𝟭 (ModuleCat R)))
      (zero_add 0)).comp (mk₀ (doubling.app V ≫ 𝟙 V)) (add_zero 0) at hα
    simpa only [id_mapExactFunctor, mk₀_id_comp, Category.comp_id] using hα
  have hq : ∀ α : Ext.{0} V V 0, L α = (mk₀ (doubling.app V)).comp α (zero_add 0) := by
    intro α
    have hα := congrArg (fun f : M →+ M => f α) hG
    change L α = ((mk₀ (𝟙 V ≫ doubling.app V)).comp
      (α.mapExactFunctor (𝟭 (ModuleCat R))) (zero_add 0)).comp (mk₀ (𝟙 V))
      (add_zero 0) at hα
    simpa only [id_mapExactFunctor, Category.id_comp, comp_mk₀_id] using hα
  refine ⟨L, ⟨hp, hq, (hp upperLower).trans upperLower_second_doubling, upperLower_ne_zero⟩, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro α
  exact (hL'.1 α).trans (hp α).symm

end CategoryTheory.Abelian.Ext.FunctorTransformationZModFourTests
