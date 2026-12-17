/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.BilinearMap
public import MathlibExt.Analysis.InnerProductSpace.TensorProduct.RankOne

/-!
# Compact factors act compactly on the Hilbert tensor completion

For complete factor spaces, the completed tensor action of two compact operators is
compact. Approximate each factor operator by finite sums of rank-one operators; continuity
in the operator norms allows these approximations to be used successively in the two
factor-map spaces. The resulting operator acts on the inner-product tensor completions.

This supplies compactness for the compact-operator-valued algebraic tensor
action.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open UniformSpace Set
open scoped TensorProduct Topology

namespace TensorProduct

universe u𝕜 uE₁ uE₂ uF₁ uF₂
variable {𝕜 : Type u𝕜} [RCLike 𝕜]
variable {E₁ : Type uE₁} [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
variable {E₂ : Type uE₂} [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
variable {F₁ : Type uF₁} [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
variable {F₂ : Type uF₂} [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

/-- Let `𝕜` be a real or complex scalar field (`RCLike 𝕜`), let `E₁` and `E₂` be
complete inner-product spaces over `𝕜`, let `Z` be a normed space over `𝕜`, and let
`W` be a complete normed space over `𝕜`.
If a continuous linear map `L : (E₁ →L[𝕜] E₂) →L[𝕜] (Z →L[𝕜] W)` sends every
rank-one map `InnerProductSpace.rankOne 𝕜 x y` to a compact operator, then it sends
every compact operator `T : E₁ →L[𝕜] E₂` to a compact operator. -/
private lemma isCompactOperator_apply_of_forall_rankOne
    [CompleteSpace E₁] [CompleteSpace E₂]
    {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (L : (E₁ →L[𝕜] E₂) →L[𝕜] Z →L[𝕜] W)
    (hL : ∀ (x : E₂) (y : E₁), IsCompactOperator (L (InnerProductSpace.rankOne 𝕜 x y)))
    {T : E₁ →L[𝕜] E₂} (hT : IsCompactOperator T) :
    IsCompactOperator (L T) := by
  let J := (compactOperator (RingHom.id 𝕜) Z W).comap L.toLinearMap
  have hJ : IsClosed (J : Set (E₁ →L[𝕜] E₂)) :=
    isClosed_setOfPred_isCompactOperator.preimage L.continuous
  have hP : InnerProductSpace.finiteRankSubmodule (𝕜 := 𝕜) (E := E₁) (F := E₂) ≤ J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact hL x y
  exact _root_.closure_minimal hP hJ hT.mem_topologicalClosure_finiteRankSubmodule

/-- Let `𝕜` be a real or complex scalar field (`RCLike 𝕜`), and let `E₁`, `E₂`, `F₁`
and `F₂` be independent complete normed inner-product spaces over `𝕜`, possibly zero.
For compact bounded maps `f : E₁ →L[𝕜] E₂` and `g : F₁ →L[𝕜] F₂`, their actual
completed tensor action is compact from `Completion (E₁ ⊗[𝕜] F₁)` to
`Completion (E₂ ⊗[𝕜] F₂)`, with the original tensor inner-product norms. -/
theorem _root_.IsCompactOperator.mapLCompletion
    [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₁] [CompleteSpace F₂]
    {f : E₁ →L[𝕜] E₂} {g : F₁ →L[𝕜] F₂}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (mapLCompletion f g) := by
  have hRank (x : E₂) (y : E₁) :
      IsCompactOperator (mapLCompletionBilinear (InnerProductSpace.rankOne 𝕜 x y) g) :=
    isCompactOperator_apply_of_forall_rankOne
      (mapLCompletionContinuousBilinear
        (𝕜 := 𝕜) (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)
        (InnerProductSpace.rankOne 𝕜 x y))
      (fun u v => isCompactOperator_mapLCompletion_rankOne x y u v) hg
  exact isCompactOperator_apply_of_forall_rankOne
    ((mapLCompletionContinuousBilinear
      (𝕜 := 𝕜) (E₁ := E₁) (E₂ := E₂) (F₁ := F₁) (F₂ := F₂)).flip g)
    hRank hf

end TensorProduct
