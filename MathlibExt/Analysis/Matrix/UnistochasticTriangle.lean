/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# The triangle criterion for a three-by-three unistochastic matrix

Only the first two columns enter the test. Closing a triangle supplies their relative phases;
after orthonormal completion, the stochastic row sums force the third column's squared moduli.
-/

@[expose] public section

open Finset

namespace Matrix
namespace UnistochasticTriangle

private abbrev Idx := Fin 3
private abbrev Sq (K : Type*) := Matrix Idx Idx K

private lemma triangle {L : Idx → ℝ} {z : Idx → ℂ} (hn : ∀ i, ‖z i‖ = L i)
    (hs : ∑ i, z i = 0) : |L 1 - L 2| ≤ L 0 ∧ L 0 ≤ L 1 + L 2 := by
  rw [Fin.sum_univ_three] at hs
  have h : z 1 + z 2 = -z 0 := by linear_combination hs
  have he : ‖z 1 + z 2‖ = L 0 := by rw [h, norm_neg, hn]
  have lo := abs_norm_sub_norm_le (z 1) (-z 2)
  simp only [norm_neg, sub_neg_eq_add, hn, he] at lo
  exact ⟨lo, by simpa only [hn, he] using norm_add_le (z 1) (z 2)⟩

-- Rotating one summand through half a circle realizes both endpoints and everything
-- between them. When the target length vanishes, no division by that length is needed.
private lemma phases (L : Idx → ℝ) (hp : ∀ i, 0 ≤ L i)
    (hc : |L 1 - L 2| ≤ L 0 ∧ L 0 ≤ L 1 + L 2) :
    ∃ v : Idx → ℂ, (∀ i, ‖v i‖ = 1) ∧ ∑ i, (L i : ℂ) * v i = 0 := by
  let f (t : ℝ) := ‖(L 1 : ℂ) + (L 2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
  have cont : Continuous f := by unfold f; fun_prop
  have hπ : f Real.pi = |L 1 - L 2| := by
    dsimp [f]
    rw [Complex.exp_pi_mul_I]
    simp only [mul_neg, mul_one, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have h₀ : f 0 = L 1 + L 2 := by
    dsimp [f]
    simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hp _) (hp _))]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le cont.continuousOn
    (show L 0 ∈ Set.Icc (f Real.pi) (f 0) from by rwa [hπ, h₀])
  let w := Complex.exp ((t : ℂ) * Complex.I)
  let s := (L 1 : ℂ) + (L 2 : ℂ) * w
  have hs : ‖s‖ = L 0 := ht
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  by_cases hz : L 0 = 0
  · have he : s = 0 := norm_eq_zero.mp (hs.trans hz)
    refine ⟨![1, 1, w], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hw]
    · simpa [Fin.sum_univ_three, hz] using he
  · have hn : ‖-s / (L 0 : ℂ)‖ = 1 := by
      rw [norm_div, norm_neg, hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _),
        div_self hz]
    refine ⟨![-s / (L 0 : ℂ), 1, w], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hn
      · exact norm_one
      · exact hw
    · have hne : (L 0 : ℂ) ≠ 0 := by exact_mod_cast hz
      rw [Fin.sum_univ_three]
      change (L 0 : ℂ) * (-s / (L 0 : ℂ)) + (L 1 : ℂ) * 1 + (L 2 : ℂ) * w = 0
      dsimp only [s]
      field_simp
      ring

private lemma complete (x y : EuclideanSpace ℂ Idx) (hxx : inner ℂ x x = 1)
    (hyy : inner ℂ y y = 1) (hxy : inner ℂ x y = 0) :
    ∃ U : Sq ℂ, U ∈ unitaryGroup Idx ℂ ∧ (∀ i, U i 0 = x i) ∧ ∀ i, U i 1 = y i := by
  classical
  let w : Idx → EuclideanSpace ℂ Idx := ![x, y, 0]
  let S : Set Idx := {0, 1}
  have hyx : inner ℂ y x = 0 := by rw [← inner_conj_symm, hxy]; simp
  have hh : Orthonormal ℂ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change i = 0 ∨ i = 1 at hi
    change j = 0 ∨ j = 1 at hj
    have wx : w 0 = x := rfl
    have wy : w 1 = y := rfl
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [Set.domRestrict_apply, wx, wy, hxx, hyy, hxy, hyx, ite_true]
    · rw [ite_eq_right (fun he ↦ (show (0 : Idx) ≠ 1 by decide) (congrArg Subtype.val he))]
    · rw [ite_eq_right (fun he ↦ (show (1 : Idx) ≠ 0 by decide) (congrArg Subtype.val he))]
  obtain ⟨b, hb⟩ := hh.exists_orthonormalBasis_extension_of_card_eq (by simp [Idx])
  let e := EuclideanSpace.basisFun Idx ℂ
  refine ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b, ?_, ?_⟩
  · intro i; change b 0 i = x i; rw [hb 0 (by simp [S])]; rfl
  · intro i; change b 1 i = y i; rw [hb 1 (by simp [S])]; rfl

private lemma inner_self (x : EuclideanSpace ℂ Idx) (h : ∑ i, ‖x i‖ ^ 2 = 1) :
    inner ℂ x x = 1 := by
  change (∑ i, x i * star (x i)) = 1
  simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, h]
  norm_num

private lemma row_norm {U : Sq ℂ} (hu : U ∈ unitaryGroup Idx ℂ) (i : Idx) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have hh : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have eq := congrArg (fun V : Sq ℂ ↦ V i i) hh
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at eq
  simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at eq
  rw [← Complex.ofReal_sum] at eq
  exact_mod_cast eq

end UnistochasticTriangle

open UnistochasticTriangle in
/-- **Triangle criterion for a three-by-three unistochastic matrix.**
Let $B$ be a real doubly stochastic matrix of size three. Using columns $0$ and $1$ only, put
$L_i=\sqrt{B_{i0}}\sqrt{B_{i1}}$ for each row $i$. A complex unitary matrix $U$ with
$B_{ij}=|U_{ij}|^2$ exists if and only if $|L_1-L_2|\le L_0\le L_1+L_2$. Equality and zero
lengths are allowed. No second pair of columns needs to be tested.

Source: I. Bengtsson, Å. Ericsson, M. Kuś, W. Tadej and K. Życzkowski, *Birkhoff’s Polytope
and Unistochastic Matrices, N = 3 and N = 4*, Communications in Mathematical Physics 259
(2005), no. 2, 307–324 (https://doi.org/10.1007/s00220-005-1392-8), read in arXiv:math/0402325v2,
(21)–(23), p. 13 (https://arxiv.org/pdf/math/0402325v2#page=13). They state the criterion,
citing Y.-H. Au-Yeung and Y.-T. Poon (1979) and C. Jarlskog and R. Stora (1988); neither
paper was read. -/
theorem unistochastic_fin_three_iff_triangle {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hb : B ∈ doublyStochastic ℝ (Fin 3)) :
    let L := fun i ↦ Real.sqrt (B i 0) * Real.sqrt (B i 1)
    (∃ U : Matrix (Fin 3) (Fin 3) ℂ, U ∈ unitaryGroup (Fin 3) ℂ ∧
      ∀ i j, ‖U i j‖ ^ 2 = B i j) ↔ |L 1 - L 2| ≤ L 0 ∧ L 0 ≤ L 1 + L 2 := by
  intro L
  let r (i j : Fin 3) := Real.sqrt (B i j)
  have hr (i j) : 0 ≤ r i j := Real.sqrt_nonneg _
  have hsq (i j) : (r i j) ^ 2 = B i j := Real.sq_sqrt (hb.1 ..)
  constructor
  · rintro ⟨U, hu, he⟩
    let z (i : Fin 3) := star (U i 0) * U i 1
    apply triangle (z := z)
    · intro i
      change ‖star (U i 0) * U i 1‖ = _
      simp only [norm_mul, norm_star]
      dsimp only [L]
      rw [← he, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    · have hh : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
      have h := congrArg (fun V : Sq ℂ ↦ V 0 1) hh
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_ne (by decide :
        (0 : Idx) ≠ 1), z] using h
  · intro h
    obtain ⟨v, hv, hs⟩ := phases L (fun i ↦ mul_nonneg (hr i 0) (hr i 1)) h
    let x : EuclideanSpace ℂ Idx := WithLp.toLp 2 fun i ↦ (r i 0 : ℂ)
    let y : EuclideanSpace ℂ Idx := WithLp.toLp 2 fun i ↦ (r i 1 : ℂ) * v i
    have hx (i) : ‖x i‖ ^ 2 = B i 0 := by
      change ‖(r i 0 : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr ..), hsq]
    have hy (i) : ‖y i‖ ^ 2 = B i 1 := by
      change ‖(r i 1 : ℂ) * v i‖ ^ 2 = _
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr ..), hsq]
    have hxx := inner_self x (by simp only [hx]; exact sum_col_of_mem_doublyStochastic hb 0)
    have hyy := inner_self y (by simp only [hy]; exact sum_col_of_mem_doublyStochastic hb 1)
    have hxy : inner ℂ x y = 0 := by
      change (∑ i, ((r i 1 : ℂ) * v i) * star (r i 0 : ℂ)) = 0
      convert hs using 1
      apply sum_congr rfl
      intro i _
      dsimp only [L, r]
      push_cast
      simp
      ring
    obtain ⟨U, hu, h₀, h₁⟩ := complete x y hxx hyy hxy
    refine ⟨U, hu, ?_⟩
    intro i j
    fin_cases j
    · change ‖U i 0‖ ^ 2 = B i 0
      rw [h₀]; exact hx i
    · change ‖U i 1‖ ^ 2 = B i 1
      rw [h₁]; exact hy i
    · change ‖U i 2‖ ^ 2 = B i 2
      have hrow := row_norm hu i
      have brow := sum_row_of_mem_doublyStochastic hb i
      rw [Fin.sum_univ_three, h₀, h₁, hx, hy] at hrow
      rw [Fin.sum_univ_three] at brow
      linarith only [hrow, brow]

end Matrix
