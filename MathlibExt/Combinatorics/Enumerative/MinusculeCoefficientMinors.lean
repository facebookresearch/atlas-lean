/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
public import MathlibExt.LinearAlgebra.Matrix.NonnegativeMinors
import all MathlibExt.Combinatorics.Enumerative.BellRiordanTotalPositivity
import all MathlibExt.Combinatorics.Enumerative.MinusculePolynomialLogConcavity
import all MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIff
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMinusculePolynomialAIsRealRooted
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Topology.Instances.Matrix

/-!
# Nonnegative minors of the type-A minuscule coefficient matrix

Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Theorem 19,
pp. 13–14, remove positive row and column factors from (1.1). The resulting lower
Toeplitz matrix has diagonal sequence `k / (2 * k + 1)!`. It is a coefficientwise limit of
rescalings of the minuscule polynomials themselves. This proof uses their real-rootedness
(Theorem 5) in place of the multiplier-sequence argument in Theorem 19. Each splits into linear
factors with nonnegative coefficients, whose lower bidiagonal matrices have nonnegative
minors. Multiplication on finite truncations and continuity of each determinant give the result.
-/

namespace MetaMathlibExt
namespace MinusculeMinors

open Polynomial Filter Topology Finset

private abbrev nonnegTruncations (p : ℝ[X]) := ∀ N,
  (BellRiordan.truncation N (p : PowerSeries ℝ) PowerSeries.X).IsTotallyNonneg

private lemma linear (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    nonnegTruncations (Polynomial.C a + Polynomial.C b * X) := by
  intro N
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X] using
    BellRiordan.bidiagonal_totallyNonneg a b ha hb N

private lemma mul {p q : ℝ[X]} (hp : nonnegTruncations p) (hq : nonnegTruncations q) :
    nonnegTruncations (p * q) := by
  intro N
  have eqn := BellRiordan.truncation_mul N (p : PowerSeries ℝ) PowerSeries.X
    (q : PowerSeries ℝ) PowerSeries.X (by simp)
  simp only [PowerSeries.X_subst] at eqn
  rw [Polynomial.coe_mul, eqn]
  exact BellRiordan.totallyNonneg_mul (hp N) (hq N)

private lemma factors (s : Multiset ℝ) (h : ∀ a ∈ s, a ≤ 0) :
    nonnegTruncations ((s.map (fun a => X - C a)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using linear 1 0 zero_le_one le_rfl
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    apply mul _ (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
    simpa [sub_eq_add_neg, add_comm] using
      linear (-a) 1 (neg_nonneg.mpr (h a (by simp))) zero_le_one

private lemma toeplitz_of_splits (p : ℝ[X]) (hs : p.Splits) (hc : ∀ k, 0 ≤ p.coeff k) :
    Matrix.HasNonnegativeMinors (_root_.Matrix.lowerToeplitz p.coeff) := by
  have hC : nonnegTruncations (C p.leadingCoeff) := by
    simpa using linear p.leadingCoeff 0 (hc p.natDegree) le_rfl
  have h : nonnegTruncations p := hs.eq_prod_roots ▸ mul hC
    (factors p.roots (roots_nonpos_of_coeff_nonneg p hc))
  apply BellRiordan.nonnegativeMinors_of_truncations
  intro N; simpa only [BellRiordan.truncation_X, Polynomial.coeff_coe] using h N

private noncomputable abbrev P (n : ℕ) := (minusculePolynomialA n).map (algebraMap ℚ ℝ)

private lemma splits (n : ℕ) : (P n).Splits := by
  have eqn : (P n).map (algebraMap ℝ ℂ) = (minusculePolynomialA n).map (algebraMap ℚ ℂ) := by
    rw [P, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
  intro z hz; rw [eqn] at hz
  refine ⟨z.re, Complex.ext rfl ?_⟩
  exact (minusculePolynomialA_isRealRooted n z hz).symm

private lemma coeff (n k : ℕ) : (P n).coeff k =
    if k ∈ Finset.Icc 1 (n - 1) then
      (k : ℝ) * (n - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2) else 0 := by
  rw [P, coeff_map, coeff_minusculePolynomialA]; split <;> simp

private lemma coeff_nonneg (n k : ℕ) : 0 ≤ (P n).coeff k := by
  rw [coeff]; split_ifs with h
  · have hk : k ≤ n := (Finset.mem_Icc.mp h).2.trans (Nat.sub_le ..)
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    positivity
  · exact le_rfl

-- A positive geometric rescaling of diagonal coefficients is just a row and column scaling.
private lemma scales {A : Matrix ℕ ℕ ℝ} (hA : Matrix.HasNonnegativeMinors A)
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    Matrix.HasNonnegativeMinors (_root_.Matrix.of fun i j => u i * (v j * A i j)) := by
  intro k r c hr hc
  let D := A.submatrix r c
  let V := _root_.Matrix.of fun i j : Fin k => v (c j) * D i j
  change 0 ≤ (_root_.Matrix.of fun i j : Fin k => u (r i) * V i j).det
  rw [_root_.Matrix.det_mul_column]
  change 0 ≤ _ * (_root_.Matrix.of fun i j : Fin k => v (c j) * D i j).det
  rw [_root_.Matrix.det_mul_row]
  exact mul_nonneg (prod_nonneg fun _ _ => hu _) (mul_nonneg (prod_nonneg fun _ _ => hv _)
    (hA k r c hr hc))

private lemma scale_toeplitz {a : ℕ → ℝ}
    (h : Matrix.HasNonnegativeMinors (_root_.Matrix.lowerToeplitz a))
    (b z : ℝ) (hb : 0 ≤ b) (hz : 0 < z) :
    Matrix.HasNonnegativeMinors (_root_.Matrix.lowerToeplitz fun k => b * z ^ k * a k) := by
  convert scales h (fun i => b * z ^ i) (fun j => (z ^ j)⁻¹) (fun _ => by positivity)
    (fun _ => by positivity) using 1
  ext i j; simp only [_root_.Matrix.lowerToeplitz, _root_.Matrix.of_apply]
  split_ifs with hij
  · rw [show i = (i - j) + j by omega]
    simp [pow_add, hz.ne', mul_assoc]
  · ring

private lemma coeff_below {n k : ℕ} (hk : k ≤ n) : (P n).coeff k =
    (k : ℝ) * (n - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2) := by
  rw [coeff]; split_ifs with h
  · rfl
  · have e : k = 0 ∨ k = n := by simp only [Finset.mem_Icc] at h; omega
    rcases e with rfl | rfl <;> simp

private lemma choose_limit (d : ℕ) :
    Tendsto (fun m : ℕ => (m.choose d : ℝ) / (m : ℝ) ^ d) atTop (𝓝 (1 / (d.factorial : ℝ))) := by
  have e := (isEquivalent_choose d).div
    (Asymptotics.IsEquivalent.refl (u := fun m : ℕ => (m : ℝ) ^ d))
  apply e.symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  change 1 / (d.factorial : ℝ) = (m : ℝ) ^ d / d.factorial / (m : ℝ) ^ d
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

-- For fixed k, the normalized binomial term tends to 1/(2k+1)!; the
-- remaining factor k(1-k/n) tends to k.
private abbrev size (n : ℕ) := 2 * n + 2
private noncomputable abbrev approx (n k : ℕ) : ℝ :=
  ((4 * (n : ℝ) + 2) / (n * (size n : ℝ))) * (1 / (size n : ℝ) ^ 2) ^ k * (P n).coeff k

private lemma approx_nonneg (n : ℕ) :
    Matrix.HasNonnegativeMinors (_root_.Matrix.lowerToeplitz (approx n)) :=
  scale_toeplitz (toeplitz_of_splits _ (splits n) (coeff_nonneg n)) _ _
    (by positivity) (by dsimp [size]; positivity)

private lemma approx_limit (k : ℕ) : Tendsto (fun n => approx n k) atTop
    (𝓝 ((k : ℝ) / ((2 * k + 1).factorial : ℝ))) := by
  let d := 2 * k + 1
  have hs : Tendsto size atTop atTop := tendsto_atTop.mpr fun m =>
    (eventually_ge_atTop m).mono fun n hn => by dsimp [size]; omega
  have ch := (choose_limit d).comp hs
  have small : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (((tendsto_const_nhds (x := (1 : ℝ))).sub small).const_mul (k : ℝ)).mul ch
  simp only [sub_zero, mul_one, mul_one_div, d] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ht : (size n : ℝ) ≠ 0 := by dsimp [size]; positivity
  have hden : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
  change (k : ℝ) * (1 - k / n) * ((size n).choose (2 * k + 1) / (size n : ℝ) ^ (2 * k + 1)) = _
  rw [approx, coeff_below (by omega : k ≤ n), pow_succ, pow_mul, div_pow, one_pow]
  change _ = (4 * (n : ℝ) + 2) / (n * (size n : ℝ)) * _ *
    ((k : ℝ) * (n - k) * (size n).choose (2 * k + 1) / (4 * n + 2))
  field_simp

private noncomputable abbrev core : Matrix ℕ ℕ ℝ :=
  _root_.Matrix.lowerToeplitz fun k => (k : ℝ) / ((2 * k + 1).factorial : ℝ)

private lemma core_nonneg : Matrix.HasNonnegativeMinors core := by
  intro k r c hr hc
  let M (n) := (_root_.Matrix.lowerToeplitz (approx n)).submatrix r c
  have lim : Tendsto M atTop (𝓝 (core.submatrix r c)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [M, core, _root_.Matrix.submatrix_apply, _root_.Matrix.lowerToeplitz]
    split_ifs
    · exact approx_limit _
    · exact tendsto_const_nhds
  have cont : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ => A.det) := continuous_id.matrix_det
  exact ge_of_tendsto' (cont.continuousAt.tendsto.comp lim) fun n => approx_nonneg n k r c hr hc

private noncomputable abbrev rowFactor (i : ℕ) : ℝ :=
  ((2 * (i + 1) + 2).factorial : ℝ) / (4 * ((i : ℝ) + 1) + 2)
private noncomputable abbrev colFactor (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) / ((2 * (j + 1) + 1).factorial : ℝ)

private lemma entry (i j : ℕ) :
    (P (i + 1)).coeff (j + 1) = rowFactor i * (colFactor j * core i j) := by
  by_cases h : j ≤ i
  · rw [coeff_below (by omega : j + 1 ≤ i + 1), core, _root_.Matrix.lowerToeplitz_apply_of_le _ h]
    have le : 2 * (j + 1) + 1 ≤ 2 * (i + 1) + 2 := by omega
    have eqn := Nat.choose_mul_factorial_mul_factorial le
    rw [show 2 * (i + 1) + 2 - (2 * (j + 1) + 1) = 2 * (i - j) + 1 by omega] at eqn
    have castEq := congrArg (fun t : ℕ => (t : ℝ)) eqn
    push_cast at castEq
    dsimp only [rowFactor, colFactor]; rw [Nat.cast_sub h]; push_cast
    rw [← castEq]; field_simp; ring
  · rw [coeff, core, _root_.Matrix.lowerToeplitz_apply_of_gt _ (by omega : i < j),
      ite_eq_right (by simp [Finset.mem_Icc]; omega), mul_zero, mul_zero]

end MinusculeMinors

open MinusculeMinors in
/-- **Total positivity of the coefficient matrix of the minuscule polynomials.** Let $N_{n,k}$
be the coefficient of $x^k$ in the type-A minuscule polynomial $N_n(x)$. The infinite real matrix
$[N_{n,k}]_{n,k \ge 1}$, whose entry in row $i$ and column $j$ ($i, j \ge 0$) is
$N_{i+1,j+1}$, has nonnegative minors: every square submatrix obtained by choosing finitely many
rows and finitely many columns, each in increasing order, has nonnegative determinant.

The matrix vanishes on and above its diagonal, since $N_n$ has degree at most $n - 1$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Theorem 19. -/
public theorem minusculePolynomialA_coeffMatrix_hasNonnegativeMinors :
    Matrix.HasNonnegativeMinors
      (Matrix.of fun i j : ℕ => ((minusculePolynomialA (i + 1)).coeff (j + 1) : ℝ)) := by
  convert scales core_nonneg rowFactor colFactor (fun _ => by dsimp [rowFactor]; positivity)
    (fun _ => by dsimp [colFactor]; positivity) using 1
  ext i j; simpa [P] using entry i j

end MetaMathlibExt
