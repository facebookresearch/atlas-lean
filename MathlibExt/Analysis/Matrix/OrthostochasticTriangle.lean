/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith

/-!
# Saturated triangle equalities for three-by-three orthostochastic matrices

The first two columns of an orthogonal realization give three signed real lengths summing to
zero. Conversely, signs closing the triangle give two orthonormal real columns. Their cross
product completes the matrix, and the stochastic row sums force all remaining squares.
-/

@[expose] public section

open Finset

namespace Matrix
namespace OrthostochasticTriangle

private abbrev Idx := Fin 3
private abbrev Sq := Matrix Idx Idx ℝ

private lemma abs_sum_cases (x y : ℝ) : |x + y| = abs (|x| - |y|) ∨ |x + y| = |x| + |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · right; rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · left; rw [abs_of_nonneg hx, abs_of_nonpos hy, sub_neg_eq_add]
  · left; rw [abs_of_nonpos hx, abs_of_nonneg hy, show -x - y = -(x + y) by ring, abs_neg]
  · right; rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]; ring

private lemma signs (L : Idx → ℝ) (h : L 0 = |L 1 - L 2| ∨ L 0 = L 1 + L 2) :
    ∃ t : Idx → ℝ, (∀ i, t i ^ 2 = 1) ∧ ∑ i, L i * t i = 0 := by
  rcases h with h | h
  · rcases le_total (L 2) (L 1) with h' | h'
    · refine ⟨![-1, 1, -1], ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
        norm_num [Fin.sum_univ_three, h]
    · refine ⟨![-1, -1, 1], ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
        norm_num [Fin.sum_univ_three, h]
        ring
  · refine ⟨![-1, 1, 1], ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three, h]

private lemma complete (x y : Idx → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) :
    ∃ Q : Sq, Q ∈ orthogonalGroup Idx ℝ ∧ (∀ i, Q i 0 = x i) ∧ ∀ i, Q i 1 = y i := by
  let z := x ⨯₃ y
  have hxz : x ⬝ᵥ z = 0 := dot_self_cross ..
  have hyz : y ⬝ᵥ z = 0 := dot_cross_self ..
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm ..).trans hxy
  have hzx : z ⬝ᵥ x = 0 := (dotProduct_comm ..).trans hxz
  have hzy : z ⬝ᵥ y = 0 := (dotProduct_comm ..).trans hyz
  have hzz : z ⬝ᵥ z = 1 := by rw [show z = x ⨯₃ y from rfl, cross_dot_cross, hx, hy, hxy]; ring
  let V : Sq := ![x, y, z]
  refine ⟨Vᵀ, (mem_orthogonalGroup_iff' _ _).mpr ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [transpose_transpose]
  ext i j
  have hh : (V * Vᵀ) i j = V i ⬝ᵥ V j := rfl
  rw [hh]
  fin_cases i <;> fin_cases j <;> simp [V, hx, hy, hxy, hyx, hxz, hyz, hzx, hzy, hzz]

end OrthostochasticTriangle

open OrthostochasticTriangle in
/-- **Orthostochasticity by a degenerate triangle in dimension three.**
Let $B$ be a real doubly stochastic matrix of size three. For the fixed columns $0,1$, set
$L_i=\sqrt{B_{i0}}\sqrt{B_{i1}}$ for each row $i$. There is a real orthogonal matrix $Q$
with $Q_{ij}^2=B_{ij}$ for all entries exactly when $L_0=|L_1-L_2|$ or $L_0=L_1+L_2$.
This includes zero lengths.

Source: I. Bengtsson, Å. Ericsson, M. Kuś, W. Tadej and K. Życzkowski, *Birkhoff’s Polytope
and Unistochastic Matrices, N = 3 and N = 4*, Communications in Mathematical Physics 259
(2005), no. 2, 307–324 (https://doi.org/10.1007/s00220-005-1392-8), read in arXiv:math/0402325v2,
(22)–(23) and the saturation statement on p. 13, and Theorem 3 and its explanation on p. 14
(https://arxiv.org/pdf/math/0402325v2#page=13). The equivalence combines saturation with the
identification of the boundary as the orthostochastic matrices. For the chain-links test the
authors cite Y.-H. Au-Yeung and Y.-T. Poon (1979) and C. Jarlskog and R. Stora (1988);
neither paper was read. -/
theorem orthostochastic_fin_three_iff_triangle_eq {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hb : B ∈ doublyStochastic ℝ (Fin 3)) :
    let L := fun i ↦ Real.sqrt (B i 0) * Real.sqrt (B i 1)
    (∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q ∈ orthogonalGroup (Fin 3) ℝ ∧
      ∀ i j, Q i j ^ 2 = B i j) ↔ L 0 = |L 1 - L 2| ∨ L 0 = L 1 + L 2 := by
  intro L
  constructor
  · rintro ⟨Q, hq, he⟩
    let z (i : Fin 3) := Q i 0 * Q i 1
    have len (i : Fin 3) : L i = |z i| := by
      dsimp [L, z]
      rw [← he, ← he, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]
    have hh := congrArg (fun D : Sq ↦ D 0 1) ((mem_orthogonalGroup_iff' _ _).mp hq)
    change (∑ i, z i) = (1 : Sq) 0 1 at hh
    rw [Fin.sum_univ_three, one_apply_ne (by decide : (0 : Idx) ≠ 1)] at hh
    have hz : z 0 = -(z 1 + z 2) := by linarith only [hh]
    rw [len, len, len, hz, abs_neg]
    exact abs_sum_cases ..
  · intro h
    obtain ⟨t, ht, htsum⟩ := signs L h
    let x (i : Fin 3) := Real.sqrt (B i 0)
    let y (i : Fin 3) := Real.sqrt (B i 1) * t i
    have hx (i) : x i ^ 2 = B i 0 := Real.sq_sqrt (hb.1 ..)
    have hy (i) : y i ^ 2 = B i 1 := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (hb.1 ..), ht, mul_one]
    have hxx : x ⬝ᵥ x = 1 := by
      simp only [dotProduct, ← sq, hx]
      exact sum_col_of_mem_doublyStochastic hb 0
    have hyy : y ⬝ᵥ y = 1 := by
      simp only [dotProduct, ← sq, hy]
      exact sum_col_of_mem_doublyStochastic hb 1
    have hxy : x ⬝ᵥ y = 0 := by simpa only [dotProduct, x, y, L, mul_assoc] using htsum
    obtain ⟨Q, hq, h₀, h₁⟩ := complete x y hxx hyy hxy
    refine ⟨Q, hq, ?_⟩
    intro i j
    fin_cases j
    · change Q i 0 ^ 2 = B i 0
      rw [h₀, hx]
    · change Q i 1 ^ 2 = B i 1
      rw [h₁, hy]
    · change Q i 2 ^ 2 = B i 2
      have qr := congrArg (fun D : Sq ↦ D i i) ((mem_orthogonalGroup_iff _ _).mp hq)
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq, ← sq, Fin.sum_univ_three,
        h₀, h₁, hx, hy] at qr
      have br := sum_row_of_mem_doublyStochastic hb i
      rw [Fin.sum_univ_three] at br
      linarith only [qr, br]

end Matrix
