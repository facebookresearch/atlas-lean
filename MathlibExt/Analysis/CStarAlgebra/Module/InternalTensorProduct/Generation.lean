/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.Generation
public import MathlibExt.Analysis.CStarAlgebra.Module.Compact
public import MathlibExt.Analysis.CStarAlgebra.Module.InternalTensorProduct.Bounds
import MathlibExt.Analysis.CStarAlgebra.Module.Factorization
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Countable generation of coefficient base-change models

The same internal-tensor model supplies its pure map, Gram formula and dense
span. Both opposite-order dictionaries are retained. The shared arbitrary-order
factorization corollary derives Gram positivity, without replacing the caller order.
The target coefficient self-module need not be countably generated.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped CStarModule.Right RightActions

namespace CStarModule.InternalTensorProduct.IsModel

universe uB₁ uB₂ uE uX

variable {B₁ : Type uB₁} {B₂ : Type uB₂} {E : Type uE} {X : Type uX}
variable [NonUnitalCStarAlgebra B₁] [PartialOrder B₁ᵐᵒᵖ] [StarOrderedRing B₁ᵐᵒᵖ]
variable [NonUnitalCStarAlgebra B₂] [PartialOrder B₂ᵐᵒᵖ] [StarOrderedRing B₂ᵐᵒᵖ]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B₁ᵐᵒᵖ E]
  [CStarModule B₁ᵐᵒᵖ E] [CompleteSpace E]
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [SMul B₂ᵐᵒᵖ X]
  [CStarModule B₂ᵐᵒᵖ X] [CompleteSpace X]
variable {g : B₁ →⋆ₙₐ[ℂ] B₂} {pure : E → B₂ → X}

/-- Let `E'` and `X'` be complex modules carrying topologies, let `L : E' →L[ℂ] X'` be a
continuous complex-linear map, let `A ⊆ E'` be a set whose complex linear span is dense in `E'`,
and let `S` be a closed complex submodule of `X'`. If `L a ∈ S` for every `a ∈ A`, then
`L x ∈ S` for every `x ∈ E'`. -/
private lemma mem_of_dense_span_of_mapsTo {E' X' : Type*} [AddCommGroup E'] [Module ℂ E']
    [TopologicalSpace E'] [AddCommGroup X'] [Module ℂ X'] [TopologicalSpace X'] (A : Set E')
    (hA : Dense (Submodule.span ℂ A : Set E')) (L : E' →L[ℂ] X') (S : Submodule ℂ X')
    (hS : IsClosed (S : Set X')) (h : ∀ a ∈ A, L a ∈ S) (x : E') : L x ∈ S :=
  hA.induction (fun _ hy => Submodule.span_le (p := S.comap L.toLinearMap) |>.mpr h hy)
    (hS.preimage L.continuous) x

/--
Let B₁ and B₂ be possibly nonunital complex C*-algebras with star-compatible partial orders on
their opposite algebras. Let E and X be complete normed right inner-product modules over B₁ and
B₂, respectively, with compatible complex normed-space structures. Let g : B₁ → B₂ be a
nonunital complex star homomorphism, and suppose pure : E × B₂ → X satisfies the internal-tensor
laws for the left multiplication representation induced by g and has dense complex-linear span.

If E is countably generated over B₁, then X is countably generated over B₂.
-/
theorem countablyGenerated_baseChange
    (hX : CStarModule.InternalTensorProduct.IsModel
      ((CStarModule.AdjointableOperator.leftRegular (B := B₂)).comp g) pure)
    (hE : CStarModule.IsCountablyGenerated (B := B₁) (E := E)) :
    CStarModule.IsCountablyGenerated (B := B₂) (E := X) := by
  classical
  rcases hE with ⟨s, hs⟩
  have hfactor (n : ℕ) : ∃ y : E, ∃ c : B₁, s n = y <• c := by
    exact CStarModule.exists_right_factor_of_starOrderedRing (B := B₁) (E := E) (s n)
  let y : ℕ → E := fun n => Classical.choose (hfactor n)
  let c : ℕ → B₁ := fun n => Classical.choose (Classical.choose_spec (hfactor n))
  have hy (n : ℕ) : s n = y n <• c n :=
    Classical.choose_spec (Classical.choose_spec (hfactor n))
  let z : ℕ → X := fun n => pure (y n) (g (c n))
  let T : Submodule ℂ X := Submodule.span ℂ
    (Set.range fun p : ℕ × B₂ => z p.1 <• p.2)
  let S : Submodule ℂ X := T.topologicalClosure
  have hSclosed : IsClosed (S : Set X) := T.isClosed_topologicalClosure
  have hbalance (x : E) (b : B₁) (d : B₂) :
      pure (x <• b) d = pure x (g b * d) := by
    simpa only [NonUnitalStarAlgHom.comp_apply,
      CStarModule.AdjointableOperator.leftRegular_apply] using
        hX.2.2.2.2.1 x b d
  have hgen (n : ℕ) (b : B₁) (d : B₂) :
      pure (s n <• b) d = z n <• (g b * d) := by
    calc
      pure (s n <• b) d = pure ((y n <• c n) <• b) d := by rw [hy n]
      _ = pure (y n <• (c n * b)) d := by rw [CStarModule.right_smul_mul]
      _ = pure (y n) (g (c n * b) * d) := hbalance (y n) (c n * b) d
      _ = pure (y n) (g (c n) * (g b * d)) := by rw [map_mul, mul_assoc]
      _ = pure (y n) (g (c n) <• (g b * d)) := by
        rw [CStarModule.Right.right_smul_self]
      _ = pure (y n) (g (c n)) <• (g b * d) :=
        hX.2.2.2.2.2.1 (y n) (g (c n)) (g b * d)
      _ = z n <• (g b * d) := rfl
  have hpure (x : E) (d : B₂) : pure x d ∈ S := by
    have hL : hX.pureLeftCLM d x ∈ S := by
      refine mem_of_dense_span_of_mapsTo _ hs (hX.pureLeftCLM d) S hSclosed ?_ x
      rintro _ ⟨⟨n, b⟩, rfl⟩
      rw [CStarModule.InternalTensorProduct.IsModel.pureLeftCLM_apply hX _ d, hgen n b d]
      exact T.le_topologicalClosure
        (Submodule.subset_span ⟨(n, g b * d), rfl⟩)
    simpa only [CStarModule.InternalTensorProduct.IsModel.pureLeftCLM_apply] using hL
  have hStop : S = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    refine mem_of_dense_span_of_mapsTo _ hX.2.2.2.2.2.2.2 (ContinuousLinearMap.id ℂ X) S
      hSclosed ?_ x
    rintro _ ⟨⟨e, d⟩, rfl⟩
    exact hpure e d
  exact ⟨z, Submodule.dense_iff_topologicalClosure_eq_top.mpr hStop⟩

end CStarModule.InternalTensorProduct.IsModel
