/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationImage

/-!
# Uniform support in the image of tensor evaluation

For an arbitrary coefficient basis, simultaneous tensor evaluation gives exactly the functions
whose scalar coordinates belong to the function subalgebra and vanish outside a single finite
set of basis indices. The support condition is uniform in the point of evaluation.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X B ι : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (S : Subalgebra R (X → R)) (basis : Module.Basis ι R B)

/-- Reconstruct a tensor from scalar coordinate functions in `S` that vanish off `s`,
using the finitely supported family of those functions in the base-changed basis. -/
def tensorEvalPiReconstruct (f : X → B) (hf : ∀ i, (fun x ↦ basis.repr (f x) i) ∈ S)
    (s : Finset ι) (hs : ∀ i ∉ s, ∀ x, basis.repr (f x) i = 0) : S ⊗[R] B :=
  (basis.baseChange S).repr.symm
    (Finsupp.onFinset s (fun i ↦ ⟨fun x ↦ basis.repr (f x) i, hf i⟩) (by
      classical
      intro i hi
      by_contra his
      exact hi (Subtype.ext (funext (hs i his)))))

/-- Simultaneous evaluation of the reconstructed tensor recovers the original function. -/
@[simp] theorem tensorEvalPi_reconstruct (f : X → B)
    (hf : ∀ i, (fun x ↦ basis.repr (f x) i) ∈ S)
    (s : Finset ι) (hs : ∀ i ∉ s, ∀ x, basis.repr (f x) i = 0) :
    S.tensorEvalPi B (S.tensorEvalPiReconstruct basis f hf s hs) = f := by
  funext x
  apply basis.repr.injective
  apply Finsupp.ext
  intro i
  rw [tensorEvalPi_apply, ← S.baseChange_repr_apply_eval basis]
  simp only [tensorEvalPiReconstruct, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]

/-- A function belongs to the actual tensor evaluation range if and only if each coordinate
function belongs to `S` and all coordinates outside one finite set vanish at every point. -/
theorem mem_tensorEvalPi_range_iff_uniformSupport (f : X → B) :
    f ∈ (S.tensorEvalPi B).range ↔
      (∀ i, (fun x ↦ basis.repr (f x) i) ∈ S) ∧
        ∃ s : Finset ι, ∀ i ∉ s, ∀ x, basis.repr (f x) i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    have hcoord (i : ι) : (fun x ↦ basis.repr (S.tensorEvalPi B z x) i) =
        ((basis.baseChange S).repr z i).val :=
      funext fun x ↦ (S.baseChange_repr_apply_eval basis z x i).symm
    refine ⟨fun i ↦ (hcoord i).symm ▸ ((basis.baseChange S).repr z i).property,
      ⟨((basis.baseChange S).repr z).support, fun i hi x ↦ ?_⟩⟩
    exact (congrFun (hcoord i) x).trans
      (congrArg (fun g : S ↦ g.val x) (Finsupp.notMem_support_iff.mp hi))
  · rintro ⟨hf, s, hs⟩
    exact ⟨S.tensorEvalPiReconstruct basis f hf s hs, S.tensorEvalPi_reconstruct basis f hf s hs⟩

/-- The inverse of the range equivalence uses the reconstruction with any finite support
bound and the corresponding coordinate functions. -/
theorem tensorEvalPiRangeEquiv_symm_apply_of_support (f : (S.tensorEvalPi B).range)
    (hf : ∀ i, (fun x ↦ basis.repr (f.val x) i) ∈ S)
    (s : Finset ι) (hs : ∀ i ∉ s, ∀ x, basis.repr (f.val x) i = 0) :
    (S.tensorEvalPiRangeEquiv basis).symm f = S.tensorEvalPiReconstruct basis f.val hf s hs := by
  apply (S.tensorEvalPiRangeEquiv basis).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (S.tensorEvalPi_reconstruct basis f.val hf s hs).symm

end Subalgebra
