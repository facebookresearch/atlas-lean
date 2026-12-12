/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Finite samples for tensor evaluation

A finite-dimensional algebra of scalar functions over a field has a single finite sample
whose scalar evaluations have a linear left inverse. Base changing this left inverse
recovers tensors from the same sample for any coefficient algebra.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {K X : Type*} [Field K] (S : Subalgebra K (X → K))

private def pointFunctional (x : X) : Module.Dual K S :=
  ((Pi.evalAlgHom K (fun _ : X ↦ K) x).comp S.val).toLinearMap

private theorem pointFunctional_separates {f : S} (hf : f ≠ 0) :
    ∃ x, pointFunctional S x f ≠ 0 := by
  contrapose! hf
  exact Subtype.ext (funext hf)

/-- If the scalar function algebra is finite-dimensional over the field, there is a finite
sample of points such that restriction to the sample has a linear left inverse. -/
theorem exists_finite_sample_leftInverse [FiniteDimensional K S] :
    ∃ (n : ℕ) (points : Fin n → X) (recover : (Fin n → K) →ₗ[K] S),
      Function.LeftInverse recover (fun f : S ↦ fun i ↦ f.val (points i)) := by
  classical
  let forms := pointFunctional S
  have hspan : Submodule.span K (Set.range forms) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    obtain ⟨x, hx⟩ := pointFunctional_separates S hf
    exact ⟨forms x, Set.mem_range_self x, hx⟩
  have hfg : (Submodule.span K (Set.range forms)).FG := by
    rw [hspan]
    exact Module.Finite.fg_top
  obtain ⟨selected, hselected, hgen⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (Set.range forms)).mp hfg
  let labels := Fintype.equivFin ↥selected
  have hpreimage (a : ↥selected) : ∃ x, forms x = a.val := hselected a.property
  choose point hpoint using hpreimage
  let points := point ∘ labels.symm
  let sample : S →ₗ[K] (Fin (Fintype.card ↥selected) → K) :=
    LinearMap.pi (fun i ↦ forms (points i))
  have hker : LinearMap.ker sample = ⊥ := by
    refine le_antisymm (fun f hf ↦ ?_) bot_le
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨x, hx⟩ := pointFunctional_separates S hne
    have hz (a : ↥selected) : a.val f = 0 := by
      have hi := congrFun (LinearMap.mem_ker.1 hf) (labels a)
      change forms (point (labels.symm (labels a))) f = 0 at hi
      rwa [Equiv.symm_apply_apply, hpoint] at hi
    have hle : Submodule.span K (↑selected : Set (Module.Dual K S)) ≤
        LinearMap.ker (Module.Dual.eval K S f) :=
      Submodule.span_le.2 fun φ hφ ↦ LinearMap.mem_ker.2 (hz ⟨φ, hφ⟩)
    have hmem : forms x ∈ Submodule.span K (↑selected : Set (Module.Dual K S)) := by
      rw [← hgen, hspan]
      trivial
    exact hx (LinearMap.mem_ker.1 (hle hmem))
  obtain ⟨recover, hr⟩ := sample.exists_leftInverse_of_injective hker
  refine ⟨_, points, recover, fun f ↦ ?_⟩
  exact DFunLike.congr_fun hr f

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [Semiring B] [Algebra K B]

/-- Base change a linear map from scalar sample values into `S`: reassemble the sample
values as a tensor with the native finite-product equivalence, then tensor the linear map
with the identity on the coefficient algebra. -/
def tensorSampleRecovery (recover : (ι → K) →ₗ[K] S) : (ι → B) →ₗ[K] S ⊗[K] B :=
  (TensorProduct.map recover LinearMap.id).comp
    ((TensorProduct.comm K B (ι → K)).toLinearMap.comp
      (TensorProduct.piScalarRight K K B ι).symm.toLinearMap)

/-- A single nonzero sample entry contributes the tensor of the recovered scalar indicator
with that entry. -/
theorem tensorSampleRecovery_single (recover : (ι → K) →ₗ[K] S)
    (i : ι) (b : B) :
    S.tensorSampleRecovery recover (Pi.single i b) = recover (Pi.single i 1) ⊗ₜ[K] b := by
  simp [tensorSampleRecovery, TensorProduct.piScalarRight_symm_single]

/-- If `recover` is left inverse to scalar restriction at `points`, its base change is left
inverse to restricting the actual simultaneous tensor evaluator at those same points. -/
theorem tensorSampleRecovery_eval (points : ι → X) (recover : (ι → K) →ₗ[K] S)
    (hr : Function.LeftInverse recover (fun f : S ↦ fun i ↦ f.val (points i)))
    (z : S ⊗[K] B) :
    S.tensorSampleRecovery recover (fun i ↦ S.tensorEvalPi B z (points i)) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    simp only [tensorEvalPi_apply, tensorEval_tmul]
    have h := (TensorProduct.piScalarRight K K B ι).symm_apply_apply
      (b ⊗ₜ[K] (fun j ↦ f.val (points j)))
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul] at h
    change TensorProduct.map recover LinearMap.id
      (TensorProduct.comm K B (ι → K) ((TensorProduct.piScalarRight K K B ι).symm
        (fun j ↦ f.val (points j) • b))) = f ⊗ₜ[K] b
    rw [h, TensorProduct.comm_tmul, TensorProduct.map_tmul, hr f, LinearMap.id_apply]
  | add u v hu hv =>
    rw [show (fun i ↦ S.tensorEvalPi B (u + v) (points i)) =
      (fun i ↦ S.tensorEvalPi B u (points i)) + (fun i ↦ S.tensorEvalPi B v (points i)) from
        funext (fun i ↦ by simp only [map_add, Pi.add_apply])]
    rw [map_add, hu, hv]

/-- A finite-dimensional scalar function algebra over a field admits one finite point sample
and one scalar linear left inverse. Base changing that same left inverse recovers every tensor,
regardless of the choice of coefficient algebra. -/
theorem exists_finite_tensor_sample [FiniteDimensional K S] :
    ∃ (n : ℕ) (points : Fin n → X) (recover : (Fin n → K) →ₗ[K] S),
      Function.LeftInverse recover (fun f : S ↦ fun i ↦ f.val (points i)) ∧
        ∀ (B : Type*) [Semiring B] [Algebra K B] (z : S ⊗[K] B),
          S.tensorSampleRecovery recover (fun i ↦ S.tensorEvalPi B z (points i)) = z := by
  obtain ⟨n, points, recover, hr⟩ := S.exists_finite_sample_leftInverse
  exact ⟨n, points, recover, hr, fun _ _ _ z ↦ S.tensorSampleRecovery_eval points recover hr z⟩

end Subalgebra
