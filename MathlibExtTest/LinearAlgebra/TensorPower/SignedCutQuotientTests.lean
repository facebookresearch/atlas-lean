/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorPower.Antisymmetrization
public import MathlibExt.LinearAlgebra.TensorPower.ShuffleCuts
public import MathlibExt.LinearAlgebra.TensorPower.Quotient
public import MathlibExt.LinearAlgebra.FiniteDyadicProjectorIntertwining
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Integral signed tensors, quotient kernels and empty cuts

The native exterior lift of the ordered basis of `ℤ²` has signed tensor coordinate one.
The tensor of `2` is a nonzero element of the kernel of the degree-one quotient by `2ℤ`.
In degree zero, the full cut sum fixes a tensor of scalar coordinate three, while the proper
sum kills it. A two-coordinate rational projector fixture also exercises the dyadic
intertwiner on a nonzero diagonal component and a vanishing cross component.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct BigOperators

namespace SignedCutQuotientTests

private abbrev V := Fin 2 → ℤ
private def basisWord (i : Fin 2) : V := fun j => if j = i then 1 else 0

private def tensorCoordinate : TensorPower ℤ 2 V →ₗ[ℤ] ℤ :=
  TensorPower.multilinearMapToDual ℤ V 2 (fun i => LinearMap.proj i)

private lemma perm_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  generalize h : Equiv.Perm.decomposeFin σ = p
  obtain ⟨i, e⟩ := p
  have hσ : σ = Equiv.swap (0 : Fin 2) i := by
    calc
      σ = Equiv.Perm.decomposeFin.symm (i, e) := by
        rw [← h]
        exact (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
      _ = Equiv.swap (0 : Fin 2) i := by
        have he : e = (1 : Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
        rw [he, Equiv.Perm.decomposeFin_symm_of_one]
  fin_cases i
  · left
    apply Equiv.ext
    intro j
    simpa using congrArg (fun e : Equiv.Perm (Fin 2) => e j) hσ
  · right
    exact hσ

private lemma perms_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  classical
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact perm_cases σ

private lemma one_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
  intro h
  have h₀ := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp at h₀

private lemma native_signed_word :
    exteriorPower.toTensorPower ℤ V 2 (exteriorPower.ιMulti ℤ 2 basisWord) =
      PiTensorProduct.tprod ℤ basisWord -
        PiTensorProduct.tprod ℤ (basisWord ∘ Equiv.swap (0 : Fin 2) 1) := by
  classical
  rw [exteriorPower.toTensorPower_apply_ιMulti, perms_univ,
    Finset.sum_insert (by simpa using one_ne_swap), Finset.sum_singleton]
  simp [Function.comp_def, sub_eq_add_neg]

example : tensorCoordinate
    (exteriorPower.toTensorPower ℤ V 2 (exteriorPower.ιMulti ℤ 2 basisWord)) = 1 := by
  rw [native_signed_word]
  simp [tensorCoordinate, basisWord, Fin.prod_univ_two]

example : exteriorPower.toTensorPower ℤ V 2 (exteriorPower.ιMulti ℤ 2 basisWord) ≠ 0 := by
  intro h
  have hc := congrArg tensorCoordinate h
  rw [native_signed_word] at hc
  norm_num [tensorCoordinate, basisWord, Fin.prod_univ_two] at hc

example : TensorPower.exteriorProjection ℤ V 2
    (exteriorPower.toTensorPower ℤ V 2 (exteriorPower.ιMulti ℤ 2 basisWord)) =
      2 • exteriorPower.ιMulti ℤ 2 basisWord := by
  simpa using TensorPower.exteriorProjection_toTensorPower
    ℤ V 2 (exteriorPower.ιMulti ℤ 2 basisWord)

private def evenSubmodule : Submodule ℤ ℤ := Submodule.span ℤ {(2 : ℤ)}
private def twiceTensor : TensorPower ℤ 1 ℤ :=
  PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (2 : ℤ))

private lemma twiceTensor_in_kernel :
    twiceTensor ∈ LinearMap.ker (TensorPower.quotientMap evenSubmodule 1) := by
  rw [TensorPower.quotientMap_ker]
  exact Submodule.subset_span
    ⟨fun _ : Fin 1 => (2 : ℤ), ⟨0, Submodule.subset_span (by simp)⟩, rfl⟩

example : TensorPower.quotientMap evenSubmodule 1 twiceTensor = 0 :=
  twiceTensor_in_kernel

example : twiceTensor ≠ 0 := by
  intro h
  have hc := congrArg
    (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => ℤ) (0 : Fin 1)) h
  norm_num [twiceTensor] at hc

private def emptyTensor : TensorPower ℤ 0 V :=
  (3 : ℤ) • PiTensorProduct.tprod ℤ (fun _ : Fin 0 => basisWord 0)

example : TensorPower.zeroEquiv ℤ V
    (TensorPower.shuffleConvolutionTwo (k := ℤ) (V := V) 0 emptyTensor) = 3 := by
  rw [TensorPower.shuffleConvolutionTwo_zero]
  simp [emptyTensor, TensorPower.zeroEquiv]

example : TensorPower.properShuffleConvolutionTwo (k := ℤ) (V := V) 0 emptyTensor = 0 := by
  rw [TensorPower.properShuffleConvolutionTwo_zero]
  rfl

private def firstProjector : Module.End ℚ (ℚ × ℚ) where
  toFun x := (x.1, 0)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private def secondProjector : Module.End ℚ (ℚ × ℚ) where
  toFun x := (0, x.2)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private def projectors (i : ℕ) : Module.End ℚ (ℚ × ℚ) :=
  if i = 0 then firstProjector else if i = 1 then secondProjector else 0

private def diagonalMap : Module.End ℚ (ℚ × ℚ) where
  toFun x := (3 * x.1, 5 * x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' c x := by ext <;> simp [mul_left_comm]

private lemma projectors_orthogonal (i j : ℕ) :
    (projectors i).comp (projectors j) = if i = j then projectors i else 0 := by
  classical
  unfold projectors
  split_ifs <;> subst_vars <;> ext <;>
    simp_all [firstProjector, secondProjector, LinearMap.comp_apply]

private lemma projectors_support (i : ℕ) (hi : 1 < i) : projectors i = 0 := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [projectors, h0, h1]

private lemma projectors_complete :
    (∑ i : Fin 2, projectors i.val) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;>
    simp [Fin.sum_univ_two, projectors, firstProjector, secondProjector]

private lemma projectors_orthogonal_native : OrthogonalIdempotents projectors :=
  OrthogonalIdempotents.iff_mul_eq.mpr projectors_orthogonal

private lemma projectors_complete_native :
    CompleteOrthogonalIdempotents (fun i : Fin 2 => projectors i.val) where
  toOrthogonalIdempotents :=
    projectors_orthogonal_native.embedding
      ⟨fun i : Fin 2 => i.val, fun _ _ h => Fin.ext h⟩
  complete := projectors_complete

private lemma diagonal_intertwines :
    diagonalMap.comp (LinearMap.dyadicProjectorSum projectors 1) =
      (LinearMap.dyadicProjectorSum projectors 1).comp diagonalMap := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;>
    simp [LinearMap.dyadicProjectorSum, Fin.sum_univ_two, projectors,
      firstProjector, secondProjector, diagonalMap, LinearMap.comp_apply] <;> ring

example : (projectors 1).comp (diagonalMap.comp (projectors 0)) (3, 5) = 0 := by
  have h := LinearMap.dyadicProjectorIntertwiner_cross_zero_of_orthogonalIdempotents
    projectors projectors 1 1
    diagonalMap projectors_orthogonal_native projectors_orthogonal_native projectors_support
    projectors_support diagonal_intertwines 0 1 (by decide)
  exact LinearMap.congr_fun h (3, 5)

example : diagonalMap (projectors 1 (3, 5)) = (0, 25) := by
  have h := LinearMap.dyadicProjectorIntertwiner_comp_of_completeOrthogonalIdempotents
    projectors projectors 1 1
    diagonalMap projectors_complete_native projectors_complete_native projectors_support
    projectors_support diagonal_intertwines 1
  calc
    _ = projectors 1 (diagonalMap (3, 5)) := LinearMap.congr_fun h (3, 5)
    _ = (0, 25) := by norm_num [projectors, secondProjector, diagonalMap]

example : Fintype.card (TensorPower.ShuffleDegreeCut 2) = 3 := by decide

example : Fintype.card (TensorPower.ProperShuffleDegreeCut 2) = 1 := by decide

end SignedCutQuotientTests
