/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatSubalgebraOrder

/-!
# Faithfully flat descent of subalgebras of a fixed scalar extension

The two extensions of a subalgebra to the double tensor algebra use the two
embeddings of the coefficient algebra into its tensor square. Their ranges agree
exactly when the subalgebra comes from the original algebra. The descended
subalgebra consists of the elements whose tensors with coefficient one lie in
the given subalgebra.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
  [CommRing B] [Algebra R B]

local notation "N" => B ⊗[R] A
local notation "D" => (B ⊗[R] B) ⊗[R] A
local notation "assocB" => Algebra.TensorProduct.assoc R R R B B A

/-- Interchange the two coefficient positions in the double scalar extension. -/
def tensorCoefficientSwap : D ≃ₐ[R] D :=
  Algebra.TensorProduct.congr (Algebra.TensorProduct.comm R B B) (AlgEquiv.refl : A ≃ₐ[R] A)

@[simp] theorem tensorCoefficientSwap_tmul (b c : B) (a : A) :
    tensorCoefficientSwap ((b ⊗ₜ[R] c) ⊗ₜ[R] a) = (c ⊗ₜ[R] b) ⊗ₜ[R] a := rfl

/-- Interchanging the coefficient positions twice leaves the tensor unchanged. -/
theorem tensorCoefficientSwap_involutive (z : D) :
    tensorCoefficientSwap (tensorCoefficientSwap z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul bc a =>
    induction bc using TensorProduct.inductionOn with
    | tmul b c => simp only [tensorCoefficientSwap_tmul]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Extend along the second coefficient embedding `b ↦ 1 ⊗ₜ b`. In the source
`B ⊗[R] U`, the first factor supplies coefficients from the other copy of `B`.
The map is the tensor of the native inclusion followed by the associator. -/
def tensorExtendSecond (U : Subalgebra B N) : B ⊗[R] (U.restrictScalars R) →ₐ[R] D :=
  (assocB).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R B) (U.restrictScalars R).val)

/-- Extend along the first coefficient embedding `b ↦ b ⊗ₜ 1`, using the other copy of `B`
for the free coefficient in the source. -/
def tensorExtendFirst (U : Subalgebra B N) : B ⊗[R] (U.restrictScalars R) →ₐ[R] D :=
  tensorCoefficientSwap.toAlgHom.comp (tensorExtendSecond U)

@[simp] theorem tensorExtendSecond_tmul (U : Subalgebra B N) (b : B) (u : U.restrictScalars R) :
    tensorExtendSecond U (b ⊗ₜ[R] u) = (assocB).symm (b ⊗ₜ[R] (u : N)) := rfl

@[simp] theorem tensorExtendFirst_apply (U : Subalgebra B N) (z : B ⊗[R] (U.restrictScalars R)) :
    tensorExtendFirst U z = tensorCoefficientSwap (tensorExtendSecond U z) := rfl

/-- At coefficient one, the two extension maps apply the native first and second embeddings
to the coefficient of the original element. -/
theorem tensorExtend_unit (U : Subalgebra B N) (u : U.restrictScalars R) :
    tensorExtendFirst U ((1 : B) ⊗ₜ[R] u) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B)
        (AlgHom.id R A) (u : N) ∧
    tensorExtendSecond U ((1 : B) ⊗ₜ[R] u) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B)
        (AlgHom.id R A) (u : N) := by
  rw [tensorExtendFirst_apply, tensorExtendSecond_tmul]
  generalize (u : N) = z
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    simp only [Algebra.TensorProduct.assoc_symm_tmul, tensorCoefficientSwap_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, and_self]
  | add x y hx hy =>
    constructor
    · simp only [TensorProduct.tmul_add, map_add, hx.1, hy.1]
    · simp only [TensorProduct.tmul_add, map_add, hx.2, hy.2]

/-- Contract along the native unit inclusion of the second factor. -/
def tensorContract (U : Subalgebra B N) : Subalgebra R A :=
  (U.restrictScalars R).comap Algebra.TensorProduct.includeRight

@[simp] theorem mem_tensorContract (U : Subalgebra B N) (a : A) :
    a ∈ tensorContract U ↔ (1 : B) ⊗ₜ[R] a ∈ U := Iff.rfl

private theorem tensorContract_baseChange_le (U : Subalgebra B N) :
    (tensorContract U).baseChange B ≤ U := by
  rintro z ⟨y, rfl⟩
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using U.add_mem hx hy
  | tmul b a =>
    change b ⊗ₜ[R] (a : A) ∈ U
    have h := U.smul_mem ((mem_tensorContract U (a : A)).mp a.property) b
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

private theorem swap_unit_tmul (z : N) :
    tensorCoefficientSwap ((assocB).symm ((1 : B) ⊗ₜ[R] z)) =
      (assocB).symm ((Algebra.TensorProduct.includeRight : A →ₐ[R] N).toLinearMap.lTensor B z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul b a =>
    rw [LinearMap.lTensor_tmul]
    change tensorCoefficientSwap ((assocB).symm ((1 : B) ⊗ₜ[R] (b ⊗ₜ[R] a))) =
      (assocB).symm (b ⊗ₜ[R] ((1 : B) ⊗ₜ[R] a))
    simp only [Algebra.TensorProduct.assoc_symm_tmul, tensorCoefficientSwap_tmul]

/-- Agreement of the actual double extensions forces the given subalgebra to be the scalar
extension of its contraction. Flatness preserves the kernel of the map from the original
algebra to the module quotient by the subalgebra. -/
theorem tensorContract_baseChange_of_ranges_eq [Module.Flat R B] (U : Subalgebra B N)
    (h : (tensorExtendFirst U).range = (tensorExtendSecond U).range) :
    (tensorContract U).baseChange B = U := by
  refine le_antisymm (tensorContract_baseChange_le U) ?_
  let Q := (U.restrictScalars R).toSubmodule
  let i : A →ₐ[R] N := Algebra.TensorProduct.includeRight
  let q := Q.mkQ.comp i.toLinearMap
  have hker : q.ker = (tensorContract U).toSubmodule := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hex := Module.Flat.lTensor_exact B q.exact_subtype_ker_map
  have hq := (LinearMap.exact_iff.mp hex).symm
  rw [hker] at hq
  intro z hz
  change z ∈ LinearMap.range ((tensorContract U).toSubmodule.subtype.lTensor B)
  rw [hq, LinearMap.mem_ker]
  have hw : (assocB).symm (i.toLinearMap.lTensor B z) ∈ (tensorExtendFirst U).range := by
    refine ⟨(1 : B) ⊗ₜ[R] ⟨z, hz⟩, ?_⟩
    change tensorExtendFirst U ((1 : B) ⊗ₜ[R] (⟨z, hz⟩ : U.restrictScalars R)) = _
    rw [tensorExtendFirst_apply, tensorExtendSecond_tmul]
    exact swap_unit_tmul z
  rw [h] at hw
  obtain ⟨y, hy⟩ := hw
  have hy' : Q.subtype.lTensor B y = i.toLinearMap.lTensor B z := by
    apply (assocB).symm.injective
    exact hy
  change ((Q.mkQ.comp i.toLinearMap).lTensor B) z = 0
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← hy']
  apply LinearMap.mem_ker.mp
  rw [lTensor_mkQ]
  exact ⟨y, rfl⟩

private theorem swap_baseChange_mem (V : Subalgebra R A) (b : B) (t : B ⊗[R] V) :
    tensorCoefficientSwap ((assocB).symm (b ⊗ₜ[R]
      Algebra.TensorProduct.map (AlgHom.id B B) V.val t)) ∈
      (tensorExtendSecond (V.baseChange B)).range := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [map_add, TensorProduct.tmul_add] using add_mem hx hy
  | tmul c a =>
    let u : (V.baseChange B).restrictScalars R :=
      ⟨b ⊗ₜ[R] (a : A), V.tmul_mem_baseChange a.property b⟩
    refine ⟨c ⊗ₜ[R] u, ?_⟩
    change tensorExtendSecond (V.baseChange B) (c ⊗ₜ[R] u) = _
    simp only [tensorExtendSecond_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (assocB).symm (c ⊗ₜ[R] (b ⊗ₜ[R] (a : A))) =
      tensorCoefficientSwap ((assocB).symm (b ⊗ₜ[R] (c ⊗ₜ[R] (a : A))))
    simp only [Algebra.TensorProduct.assoc_symm_tmul, tensorCoefficientSwap_tmul]

/-- For an original subalgebra the two extensions have the same range. -/
theorem tensorExtend_ranges_eq_of_baseChange (V : Subalgebra R A) :
    (tensorExtendFirst (V.baseChange B)).range = (tensorExtendSecond (V.baseChange B)).range := by
  let U := V.baseChange B
  have h : (tensorExtendFirst U).range ≤ (tensorExtendSecond U).range := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul b u =>
      change tensorExtendFirst U (b ⊗ₜ[R] u) ∈ (tensorExtendSecond U).range
      obtain ⟨t, ht⟩ := u.property
      change Algebra.TensorProduct.map (AlgHom.id B B) V.val t = (u : N) at ht
      rw [tensorExtendFirst_apply, tensorExtendSecond_tmul, ← ht]
      exact swap_baseChange_mem V b t
  refine le_antisymm h ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := h (show tensorExtendFirst U t ∈ (tensorExtendFirst U).range from ⟨t, rfl⟩)
  refine ⟨s, ?_⟩
  change tensorExtendSecond U s = tensorExtendFirst U t at hs
  change tensorExtendFirst U s = tensorExtendSecond U t
  rw [tensorExtendFirst_apply, hs, tensorExtendFirst_apply, tensorCoefficientSwap_involutive]

/-- A subalgebra of a faithfully flat scalar extension descends uniquely exactly when its
actual two extended ranges agree. Its unique preimage is `tensorContract U`. -/
theorem tensorExtend_ranges_eq_iff [Module.FaithfullyFlat R B] (U : Subalgebra B N) :
    (tensorExtendFirst U).range = (tensorExtendSecond U).range ↔
      ∃! V : Subalgebra R A, V.baseChange B = U := by
  constructor
  · intro h
    have he := tensorContract_baseChange_of_ranges_eq U h
    refine ⟨tensorContract U, he, fun V hv ↦ ?_⟩
    apply (tensorProduct_range_eq_iff_of_faithfullyFlat (B := B) V (tensorContract U)).mp
    exact hv.trans he.symm
  · rintro ⟨V, rfl, _⟩
    exact tensorExtend_ranges_eq_of_baseChange V

end Subalgebra
