/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Contractions with spectrum on the unit circle -/

open Module LinearMap Polynomial
open scoped InnerProductSpace

namespace Module.End

/-- **A complex contraction with all eigenvalues on the unit circle is unitary.**
Let $T$ be a linear endomorphism of a finite-dimensional complex inner product space. If
$\|T x\|\le \|x\|$ for every vector $x$ and every eigenvalue of $T$ has modulus one, then
$T$ is unitary.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7D, Exercise 9, p. 268](https://linear.axler.net/LADR4e.pdf#page=282), for nonzero
finite-dimensional complex inner product spaces. The zero-dimensional case is derived here. -/
public theorem mem_unitary_of_contraction_of_forall_eigenvalue_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : End ℂ E)
    (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (he : ∀ μ, T.HasEigenvalue μ → ‖μ‖ = 1) :
    T ∈ unitary (End ℂ E) := by
  classical
  have hdet : ‖T.det‖ = 1 := by
    rw [det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), Multiset.norm_prod]
    apply Multiset.prod_eq_one
    intro r hr
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    exact he μ ((T.hasEigenvalue_iff_isRoot_charpoly μ).mpr (Polynomial.isRoot_of_mem_roots hμ))
  let n := finrank ℂ E
  let hG := T.isSymmetric_adjoint_comp_self
  let e := hG.eigenvectorBasis (n := n) rfl
  let s (i : Fin n) := T.singularValues i
  -- Test on each right singular vector, not on an assumed eigenbasis of T.
  have hnorm (i : Fin n) : s i = ‖T (e i)‖ := by
    have h := hG.apply_eigenvectorBasis (n := n) rfl i
    change T.adjoint (T (e i)) = _ at h
    have hi := congrArg (fun z => inner ℂ (e i) z) h
    rw [adjoint_inner_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one (e.norm_eq_one i),
      mul_one, inner_self_eq_norm_sq_to_K, ← T.sq_singularValues_fin] at hi
    apply (sq_eq_sq₀ (T.singularValues_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast hi.symm
  have hle (i : Fin n) : s i ≤ 1 := by
    rw [hnorm]; exact (hc _).trans_eq (e.norm_eq_one i)
  have hprod : ∏ i, s i = 1 := by
    rw [Fin.prod_univ_eq_prod_range T.singularValues n, ← T.normDet_eq_prod_singularValues,
      T.normDet_eq_norm_det, hdet]
  -- The product is one, so no individual singular value can be strictly less than one.
  have hs (i : Fin n) : s i = 1 := by
    have hrest : ∏ j ∈ Finset.univ.erase i, s j ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => T.singularValues_nonneg _) (fun j _ => hle j)
    have hmul := Finset.prod_erase_mul (s := Finset.univ) s (Finset.mem_univ i)
    rw [hprod] at hmul
    refine le_antisymm (hle i) ?_
    calc
      1 = (∏ j ∈ Finset.univ.erase i, s j) * s i := hmul.symm
      _ ≤ s i := mul_le_of_le_one_left (T.singularValues_nonneg _) hrest
  have hu : IsUnit T := (LinearMap.isUnit_iff_isUnit_det T).mpr <| isUnit_iff_ne_zero.mpr (by
    intro h; simp [h] at hdet)
  apply hu.mem_unitary_of_star_mul_self
  apply e.toBasis.ext; intro i
  change (T.adjoint ∘ₗ T) (e i) = e i
  rw [hG.apply_eigenvectorBasis, ← T.sq_singularValues_fin, show T.singularValues i = 1 from hs i]
  simp [e]

end Module.End
