/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation

/-!
# Tensor evaluation after surjective point reindexing

A surjective point map identifies the original scalar subalgebra with its image under
precomposition. The evaluated tensors on the new point type are exactly the functions constant
on the fibers whose descent is in the original evaluation range.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X Y B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (S : Subalgebra R (Y → R)) (g : X → Y)

private def scalarPrecomp : S →ₐ[R] (X → R) :=
  AlgHom.pi fun x ↦ (Pi.evalAlgHom R (fun _ : Y ↦ R) (g x)).comp S.val

/-- The scalar subalgebra on the new point type obtained by precomposition. -/
@[no_expose]
def pointPullback : Subalgebra R (X → R) := (scalarPrecomp S g).range

/-- For a surjective point map, pullback gives an algebra equivalence onto the pulled-back
scalar subalgebra. -/
@[no_expose]
def pointPullbackEquiv (hg : Function.Surjective g) : S ≃ₐ[R] S.pointPullback g :=
  AlgEquiv.ofInjective (scalarPrecomp S g) fun _ _ h ↦
    Subtype.ext (hg.injective_comp_right h)

/-- The scalar equivalence reindexes each function by the original point map. -/
@[simp]
theorem pointPullbackEquiv_apply (hg : Function.Surjective g) (s : S) (x : X) :
    (S.pointPullbackEquiv g hg s).val x = s.val (g x) := by
  unfold pointPullbackEquiv
  exact congrFun (AlgEquiv.ofInjective_apply _ _ s) x

/-- Evaluation of the actual transported tensor is precomposition of the original evaluation. -/
theorem tensorEvalPi_pointPullback (hg : Function.Surjective g) (z : S ⊗[R] B) :
    (S.pointPullback g).tensorEvalPi B
      (Algebra.TensorProduct.congr (S.pointPullbackEquiv g hg) (AlgEquiv.refl : B ≃ₐ[R] B) z) =
    S.tensorEvalPi B z ∘ g := by
  funext x
  have h := S.tensorEval_comp_map (x := g x) (y := x)
    (S.pointPullbackEquiv g hg).toAlgHom (AlgHom.id R B)
    (fun s ↦ S.pointPullbackEquiv_apply g hg s x)
  exact DFunLike.congr_fun h z

/-- A function is in the reindexed evaluation range exactly when it is constant on the fibers
and its descent along the surjection belongs to the original evaluation range. The descended
function is computed at a chosen preimage; fiber constancy makes that choice immaterial. -/
theorem mem_tensorEvalPi_pointPullback_range_iff (hg : Function.Surjective g) (u : X → B) :
    u ∈ ((S.pointPullback g).tensorEvalPi B).range ↔
      (∀ x x', g x = g x' → u x = u x') ∧
        u ∘ Function.surjInv hg ∈ (S.tensorEvalPi B).range := by
  let e : S ⊗[R] B ≃ₐ[R] (S.pointPullback g) ⊗[R] B :=
    Algebra.TensorProduct.congr (S.pointPullbackEquiv g hg) AlgEquiv.refl
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    have hw : (S.pointPullback g).tensorEvalPi B (e w) = S.tensorEvalPi B w ∘ g :=
      S.tensorEvalPi_pointPullback g hg w
    change (∀ x x', g x = g x' →
      (S.pointPullback g).tensorEvalPi B (e w) x = (S.pointPullback g).tensorEvalPi B (e w) x') ∧
      (S.pointPullback g).tensorEvalPi B (e w) ∘ Function.surjInv hg ∈ (S.tensorEvalPi B).range
    rw [hw]
    refine ⟨fun _ _ h ↦ congrArg (S.tensorEvalPi B w) h, ⟨w, ?_⟩⟩
    funext y
    exact congrArg (S.tensorEvalPi B w) (Function.surjInv_eq hg y).symm
  · rintro ⟨hfib, w, hw⟩
    refine ⟨e w, ?_⟩
    have he : (S.pointPullback g).tensorEvalPi B (e w) = S.tensorEvalPi B w ∘ g :=
      S.tensorEvalPi_pointPullback g hg w
    change (S.pointPullback g).tensorEvalPi B (e w) = u
    change S.tensorEvalPi B w = u ∘ Function.surjInv hg at hw
    rw [he, hw]
    funext x
    exact hfib _ _ (Function.surjInv_eq hg (g x))

end Subalgebra
