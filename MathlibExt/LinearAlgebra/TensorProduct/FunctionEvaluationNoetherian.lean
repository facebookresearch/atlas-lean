/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tensor evaluation on all functions over a Noetherian ring

A tensor involves a finite family of coefficient vectors. Over a Noetherian base,
the relations among that family have a finite generating set. If evaluation vanishes
at every point, expressing each pointwise relation in this same generating set
expresses the tensor as a sum of tensors with zero coefficient vector.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TensorProduct

/-- Over a commutative Noetherian ring, the native tensor comparison with the full
scalar function module is injective for any coefficient module and any point type. -/
theorem piScalarRightHom_injective_of_isNoetherianRing
    (R M X : Type*) [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] :
    Function.Injective (piScalarRightHom R R M X) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset z
  let b (i : t) : M := i.val.1
  let f (i : t) : X → R := i.val.2
  have hsum : z = ∑ i : t, b i ⊗ₜ[R] f i :=
    ht.trans (t.sum_coe_sort (fun p ↦ p.1 ⊗ₜ[R] p.2)).symm
  let L := Fintype.linearCombination R b
  have hrel (x : X) : (fun i ↦ f i x) ∈ L.ker := by
    have h := congrFun hz x
    rw [hsum, map_sum, Finset.sum_apply] at h
    simp only [piScalarRightHom_tmul, Pi.zero_apply] at h
    exact LinearMap.mem_ker.mpr h
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian L.ker
  let r : s → (t → R) := Subtype.val
  have hr : Set.range r = (s : Set (t → R)) := by
    ext p
    simp [r]
  have hex (x : X) : ∃ c : s → R, ∑ j, c j • r j = fun i ↦ f i x := by
    have h := hrel x
    rw [← hs, ← hr] at h
    exact (Submodule.mem_span_range_iff_exists_fun (R := R)).mp h
  choose c hc using hex
  let g (j : s) (x : X) := c x j
  have hf (i : t) : f i = ∑ j : s, r j i • g j := by
    funext x
    have h := congrFun (hc x) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    simpa only [g, mul_comm] using h.symm
  have hzero (j : s) : ∑ i : t, r j i • b i = 0 := by
    apply LinearMap.mem_ker.mp (show r j ∈ L.ker from ?_)
    rw [← hs]
    exact Submodule.subset_span j.property
  calc
    z = ∑ i : t, b i ⊗ₜ[R] f i := hsum
    _ = ∑ i : t, ∑ j : s, (r j i • b i) ⊗ₜ[R] g j := by
      simp_rw [hf, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
    _ = ∑ j : s, (∑ i : t, r j i • b i) ⊗ₜ[R] g j := by
      rw [Finset.sum_comm]
      simp_rw [TensorProduct.sum_tmul]
    _ = 0 := by simp only [hzero, TensorProduct.zero_tmul, Finset.sum_const_zero]

end TensorProduct

namespace Subalgebra

/-- Over a commutative Noetherian base, simultaneous tensor evaluation on the full
scalar function algebra is injective for any coefficient algebra. -/
theorem tensorEvalPi_top_injective_of_isNoetherianRing
    (R B X : Type*) [CommRing R] [IsNoetherianRing R] [Ring B] [Algebra R B] :
    Function.Injective ((⊤ : Subalgebra R (X → R)).tensorEvalPi B) := by
  let S : Subalgebra R (X → R) := ⊤
  let e := (Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor B ≪≫ₗ
    TensorProduct.comm R (X → R) B
  have h : (S.tensorEvalPi B).toLinearMap =
      (TensorProduct.piScalarRightHom R R B X).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro f b
    funext x
    change S.tensorEvalPi B (f ⊗ₜ[R] b) x =
      TensorProduct.piScalarRightHom R R B X (b ⊗ₜ[R] f.val) x
    simp
  change Function.Injective ((S.tensorEvalPi B).toLinearMap)
  rw [h]
  exact (TensorProduct.piScalarRightHom_injective_of_isNoetherianRing R B X).comp e.injective

end Subalgebra
