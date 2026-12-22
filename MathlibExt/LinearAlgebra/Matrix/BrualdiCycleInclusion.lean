/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brualdi's cycle inclusion for eigenvalues

Taking moduli in a complex eigenvector equation gives a nonnegative subsolution for a real
comparison matrix. Strictly positive comparison weights avoid division by vanishing entries
of an eigenvector. Following a neighbor of largest weight gives a simple cycle on which the
weights cancel from the product of the row bounds.
-/

public section

namespace Matrix
namespace CycleInclusion

open Finset Function MetaMathlibExt.Matrix

private lemma cycle_of_map {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ι)
    (move : ∀ i, f i ≠ i) : ∃ d : ℕ, ∃ c : Fin (d + 2) ↪ ι, ∀ j, c (j + 1) = f (c j) := by
  let x := Classical.arbitrary ι
  have repeatAt : ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x := by
    obtain ⟨a, b, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ f^[k] x)
    exact (lt_or_gt_of_ne ne).elim (fun h ↦ ⟨a, b, h, eq⟩) (fun h ↦ ⟨b, a, h, eq.symm⟩)
  obtain ⟨a, b, lt, eq⟩ := repeatAt
  let y := f^[a] x
  have per : IsPeriodicPt f (b - a) y := by
    change f^[b - a] (f^[a] x) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]; exact eq.symm
  let m := minimalPeriod f y
  have pos : 0 < m := per.minimalPeriod_pos (Nat.sub_pos_of_lt lt)
  have ne : m ≠ 1 := fun h ↦ move y (minimalPeriod_eq_one_iff_isFixedPt.mp h)
  obtain ⟨d, hd⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  let c : Fin (d + 2) ↪ ι := ⟨fun j ↦ f^[j.val] y, fun i j h ↦ Fin.ext <|
    iterate_injOn_Iio_minimalPeriod (show i.val < m by rw [hd]; exact i.isLt)
      (show j.val < m by rw [hd]; exact j.isLt) h⟩
  refine ⟨d, c, fun j ↦ ?_⟩
  change f^[(j + 1).val] y = f (f^[j.val] y)
  have modEq (k : ℕ) : f^[k % (d + 2)] y = f^[k] y := by
    rw [← hd]; exact iterate_mod_minimalPeriod_eq
  rw [Fin.val_add, Fin.val_one, modEq, iterate_succ_apply']

private lemma positive_weights {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (irr : IsSupportIrreducible A) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i,
      ‖z - A i i‖ * v i ≤ ∑ j ∈ univ.erase i, ‖A i j‖ * v j := by
  let W : Matrix ι ι ℝ := of fun i j ↦ if i = j then -‖z - A i i‖ else ‖A i j‖
  have hw : IsSupportIrreducible W := IsSupportIrreducible.of_reachable irr fun i j h ↦
    ⟨h.1, by simpa [W, h.1] using h.2⟩
  obtain ⟨r, u, v, hu, hv, right, left⟩ := hw.exists_perron (fun i j ne ↦ by simp [W, ne])
  have row (w : ι → ℝ) (i) : (W *ᵥ w) i =
      (∑ j ∈ univ.erase i, ‖A i j‖ * w j) - ‖z - A i i‖ * w i := by
    change (∑ j, W i j * w j) = _; rw [← sum_erase_add _ _ (mem_univ i)]
    have e : ∀ j ∈ univ.erase i, W i j = ‖A i j‖ := fun j hj ↦ by
      simp [W, (ne_of_mem_erase hj).symm]
    rw [sum_congr rfl (fun j hj ↦ congrArg (· * w j) (e j hj))]; simp [W, sub_eq_add_neg]
  have root := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff] at root
  obtain ⟨x, xn, xe⟩ := root
  let w (i : ι) := ‖x i‖
  have sub (i) : 0 ≤ (W *ᵥ w) i := by
    rw [row, sub_nonneg]
    have h := congrFun xe i
    rw [sub_mulVec] at h
    change (scalar ι z *ᵥ x) i - (A *ᵥ x) i = 0 at h
    simp only [scalar_apply, mulVec_diagonal] at h
    have e : (z - A i i) * x i = ∑ j ∈ univ.erase i, A i j * x j := by
      rw [sum_erase_eq_sub (mem_univ i), sub_mul]; change _ = (A *ᵥ x) i - _; linear_combination h
    change ‖z - A i i‖ * ‖x i‖ ≤ _
    rw [← norm_mul, e]; simpa [w, norm_mul] using norm_sum_le (univ.erase i) (fun j ↦ A i j * x j)
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by by_contra! h; exact xn (funext h)
  have dot : 0 < u ⬝ᵥ w := sum_pos' (fun i _ ↦ mul_nonneg (hu i).le (norm_nonneg _))
    ⟨k, mem_univ k, mul_pos (hu k) (norm_pos_iff.mpr hk)⟩
  have nonneg : 0 ≤ u ⬝ᵥ (W *ᵥ w) := sum_nonneg fun i _ ↦ mul_nonneg (hu i).le (sub i)
  rw [dotProduct_mulVec, left, smul_dotProduct, smul_eq_mul] at nonneg
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left nonneg dot
  refine ⟨v, hv, fun i ↦ ?_⟩
  have h := congrFun right i; rw [row] at h; change _ = r * v i at h
  linarith [mul_nonneg hr (hv i).le]

end CycleInclusion

open Finset CycleInclusion MetaMathlibExt.Matrix in
/-- **Brualdi's cycle refinement of Gershgorin's theorem.** For a support-irreducible complex
matrix $A$ of order at least two, let $R_i=\sum_{j\ne i}|a_{ij}|$. Every eigenvalue $z$ has a
simple directed cycle $C$ of length at least two in the off-diagonal support satisfying
$\prod_{i\in C}|z-a_{ii}|\le\prod_{i\in C}R_i$. Each radius uses the entire off-diagonal row.

Source: L. A. Bunimovich and B. Z. Webb, *Isospectral graph reductions and improved estimates
of matrices’ spectra*, Linear Algebra Appl. 437 (2012), 1429–1457,
[DOI](https://doi.org/10.1016/j.laa.2012.04.031), read in
[arXiv:0911.2453v1](https://arxiv.org/pdf/0911.2453v1), (2) p. 4 and §3.3 pp. 7–8,
Theorem 3.7 p. 8. They attribute the component-wise extension to Varga [17] and the original
result to Brualdi [4] (neither read). Here there is only one strongly connected component. -/
theorem exists_cycle_prod_le_row_radii {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (A : Matrix ι ι ℂ) (irr : IsSupportIrreducible A) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ d : ℕ, ∃ c : Fin (d + 2) ↪ ι, (∀ i, A (c i) (c (i + 1)) ≠ 0) ∧
      (∏ i, ‖z - A (c i) (c i)‖) ≤ ∏ i, ∑ j ∈ univ.erase (c i), ‖A (c i) j‖ := by
  classical
  obtain ⟨v, hv, row⟩ := positive_weights irr hz
  let S (i : ι) := (univ.erase i).filter fun j ↦ A i j ≠ 0
  have nonempty (i) : (S i).Nonempty := by
    obtain ⟨j, ne⟩ := exists_ne i
    obtain ⟨u, hu, v, hv', edge⟩ := (isSupportIrreducible_iff_cut A).mp irr ({i}ᶜ)
      ⟨j, ne⟩ ⟨i, by simp⟩
    have ui : u = i := by simpa using hu
    subst u; exact ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨hv', mem_univ _⟩, edge⟩⟩
  choose f mem maximal using fun i ↦ (S i).exists_max_image v (nonempty i)
  have move (i) : f i ≠ i := ne_of_mem_erase (mem_filter.mp (mem i)).1
  have bound (i) : ‖z - A i i‖ * v i ≤ (∑ j ∈ univ.erase i, ‖A i j‖) * v (f i) := by
    apply (row i).trans; rw [sum_mul]; apply sum_le_sum; intro j hj
    by_cases edge : A i j = 0
    · simp [edge]
    · exact mul_le_mul_of_nonneg_left (maximal i j (mem_filter.mpr ⟨hj, edge⟩)) (norm_nonneg _)
  obtain ⟨d, c, step⟩ := cycle_of_map f move
  refine ⟨d, c, fun i ↦ ?_, ?_⟩
  · rw [step]; exact (mem_filter.mp (mem _)).2
  · have le := prod_le_prod₀ (s := (univ : Finset (Fin (d + 2))))
      (fun i _ ↦ mul_nonneg (norm_nonneg _) (hv (c i)).le) (fun i _ ↦ bound (c i))
    simp only [prod_mul_distrib] at le
    have perm : (∏ i, v (f (c i))) = ∏ i, v (c i) := by
      simp_rw [← step, ← finRotate_apply]; exact Equiv.prod_comp (finRotate _) (fun i ↦ v (c i))
    rw [perm] at le; exact le_of_mul_le_mul_right le (prod_pos fun i _ ↦ hv (c i))

end Matrix
