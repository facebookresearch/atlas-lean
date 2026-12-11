/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Change of basis for mixed tensor components

A scalar-valued multilinear form may have both vector and covector arguments. A component
is obtained by evaluating the form on basis vectors and dual basis vectors, respectively.

## Main results

- `MultilinearMap.mixedTensor_changeOfBasis`: express a component in the new bases as a sum of
  components in the old bases, using opposite change-of-basis matrices for the two kinds of slot.
-/

public section

open Module

namespace MultilinearMap

private lemma expandBasis {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    {E : Type*} [AddCommMonoid E] [Module R E] {α : I → Type*} [∀ i, Fintype (α i)]
    (T : (∀ i, V i) →ₘₗ[R] E) (b : ∀ i, Basis (α i) R (V i)) (x : ∀ i, V i) :
    T x = ∑ p : (∀ i, α i), (∏ i, (b i).repr (x i) (p i)) • T (fun i ↦ b i (p i)) := by
  classical
  calc
    T x = T (fun i ↦ ∑ j, (b i).repr (x i) j • b i j) :=
      congrArg T (funext fun i ↦ ((b i).sum_repr (x i)).symm)
    _ = _ := by simp only [T.map_sum, T.map_smul_univ, RingHom.id_apply]

/-- **Change of basis for mixed tensor components.** Let $R$ be a commutative ring and $I,J$ finite
sets. Let $T$ be an $R$-valued form multilinear in vector arguments indexed by $I$ and covector
arguments indexed by $J$.
Give each underlying module an old and a new finite basis, using their dual bases in covector
slots. Write $P_i$ and $Q_j$ for the matrices taking old vector coordinates to new vector
coordinates in the respective slots. If $t_{a,b}$ denotes an old component, the new component
with labels $p,q$ is

$$\sum_{a,b}\left(\prod_{i\in I}(P_i^{-1})_{a_i,p_i}\right)
\left(\prod_{j\in J}(Q_j)_{q_j,b_j}\right)t_{a,b}.$$

Each multi-index in the sum ranges independently over the old basis labels in its slots.

Source: S. Treil, *Linear Algebra Done Wrong* (2017), Ch. 8, Proposition 6.2, p. 249
(https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf). Treil presents the formula
for finite-dimensional vector spaces over arbitrary fields (preface, p. vi). Its proof on p. 250
includes tensors with only vector slots or only covector slots. The commutative-ring version,
empty bases, and the case with no slots of either kind are derived here. -/
theorem mixedTensor_changeOfBasis {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {V : I → Type*} {W : J → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    {α : I → Type*} {β : J → Type*} [∀ i, Fintype (α i)] [∀ j, Fintype (β j)]
    [∀ i, DecidableEq (α i)] [∀ j, DecidableEq (β j)]
    (T : (∀ i, V i) →ₘₗ[R] ((∀ j, Dual R (W j)) →ₘₗ[R] R))
    (vOld vNew : ∀ i, Basis (α i) R (V i)) (wOld wNew : ∀ j, Basis (β j) R (W j))
    (p : ∀ i, α i) (q : ∀ j, β j) :
    T (fun i ↦ vNew i (p i)) (fun j ↦ (wNew j).dualBasis (q j)) =
      ∑ a : (∀ i, α i), ∑ b : (∀ j, β j),
        (∏ i, ((vNew i).toMatrix (vOld i))⁻¹ (a i) (p i)) *
        (∏ j, (wNew j).toMatrix (wOld j) (q j) (b j)) *
        T (fun i ↦ vOld i (a i)) (fun j ↦ (wOld j).dualBasis (b j)) := by
  classical
  have hinv (i : I) : ((vNew i).toMatrix (vOld i))⁻¹ = (vOld i).toMatrix (vNew i) :=
    Matrix.inv_eq_right_inv ((vNew i).toMatrix_mul_toMatrix_flip (vOld i))
  rw [expandBasis T vOld (fun i ↦ vNew i (p i))]
  simp only [sum_apply, smul_apply, smul_eq_mul, hinv, Basis.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [expandBasis (T fun i ↦ vOld i (a i)) (fun j ↦ (wOld j).dualBasis)
    (fun j ↦ (wNew j).dualBasis (q j)), Finset.mul_sum]
  simp only [Basis.dualBasis_repr, Basis.dualBasis_apply, smul_eq_mul, mul_assoc]

end MultilinearMap
