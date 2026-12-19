/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The theorem statement (not its proof) is adapted from
`lean/ComparatorChallenges/FourRowPermanent.lean`, lines 37–44, in `openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`. Copyright holder: not separately identified in
the source file or its repository license. Authors: OpenAI, as credited in
`lean/formalization.yaml`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-!
# A robust four-row permanent inequality

For rows with sum of squares four, measure their deviation from the constant row by the sum of
squared distances of their entries from one. Three estimates use this same quantity: a loss in
the uniform permanent, the cost of perturbing the law, and the cost of lowering the exponent.
-/

public section

namespace MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage

open Finset

private abbrev Row := Fin 4 → ℝ
private abbrev FourMatrix := Matrix (Fin 4) (Fin 4) ℝ

private def deviation (a : Row) := ∑ j, (a j - 1) ^ 2
private def energy (A : FourMatrix) := ∑ i, deviation (A i)

/-! ## Pairing the rows of the uniform permanent -/

-- Symmetrized products on the six column pairs in lexicographic order. Reversing this list
-- exchanges each pair with its complement.
private def pairs (a b : Row) : Fin 6 → ℝ :=
  let p i j := a i * b j + a j * b i
  ![p 0 1, p 0 2, p 0 3, p 1 2, p 1 3, p 2 3]

private def permSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

private lemma permSum_step {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    permSum A = ∑ j, A 0 j * permSum (A.submatrix Fin.succ j.succAbove) := by
  unfold permSum
  rw [← (Equiv.Perm.decomposeFin' (n := n)).symm.sum_comp (fun σ => ∏ i, A i (σ i)),
    Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ, Finset.mul_sum, Matrix.submatrix]

private lemma permSum_one (A : Matrix (Fin 1) (Fin 1) ℝ) : permSum A = A 0 0 := by
  simp [permSum, Subsingleton.elim (default : Fin 1) 0]

private lemma pair_expansion (A : FourMatrix) :
    24 * Law.uniform.average A = ∑ k, pairs (A 0) (A 1) k * pairs (A 2) (A 3) k.rev := by
  have h : 24 * Law.uniform.average A = permSum A := by
    simp only [Law.average_def, Law.uniform_mass, permSum, ← Finset.mul_sum]; ring
  rw [h]
  simp only [permSum_step, permSum_one, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.submatrix_apply, add_zero]
  dsimp [pairs, Fin.rev, Fin.succAbove]
  ring

private lemma entry_le_two (a : Row) (h : ∑ i, a i ^ 2 = 4) (i : Fin 4) : a i ≤ 2 := by
  have hi := single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith

-- Compare a row's deviation with the discrepancy between the two rows and between their
-- pointwise product and one.
private lemma scalar_deviation {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    (a - 1) ^ 2 ≤ 8 * (a - b) ^ 2 + 2 * (a * b - 1) ^ 2 := by
  have h₀ : (a - 1) ^ 2 ≤ (a ^ 2 - 1) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a - 1)) (mul_nonneg ha (show 0 ≤ a + 2 by linarith))]
  have h₁ : (a * (a - b)) ^ 2 ≤ 4 * (a - b) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a - b))
      (mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 2 + a by linarith))]
  nlinarith [sq_nonneg (a * (a - b) - (a * b - 1))]

private lemma pair_gap (a b : Row) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : ∑ i, a i ^ 2 = 4) (hB : ∑ i, b i ^ 2 = 4) :
    deviation a + deviation b ≤ 18 * (24 - ∑ k, (pairs a b k) ^ 2) := by
  let t := ∑ i, a i * b i
  let D := 24 - ∑ k, (pairs a b k) ^ 2
  have ht : 0 ≤ t := sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
  have hdiff : ∑ i, (a i - b i) ^ 2 = 8 - 2 * t := by
    calc
      _ = (∑ i, a i ^ 2) + (∑ i, b i ^ 2) - 2 * t := by simp [t, Fin.sum_univ_succ]; ring
      _ = _ := by rw [hA, hB]; ring
  have ht4 : t ≤ 4 := by linarith [sum_nonneg (s := univ) fun i _ => sq_nonneg (a i - b i)]
  have hD : D = 8 - t ^ 2 + 2 * ∑ i, (a i * b i) ^ 2 := by
    have h : ∑ k, (pairs a b k) ^ 2 =
        (∑ i, a i ^ 2) * (∑ i, b i ^ 2) + t ^ 2 - 2 * ∑ i, (a i * b i) ^ 2 := by
      simp [pairs, t, Fin.sum_univ_succ]; ring
    dsimp [D]; rw [h, hA, hB]; ring
  -- The variance of the four products bounds the squared difference of the two rows by D.
  have hdiffD : ∑ i, (a i - b i) ^ 2 ≤ D := by
    have hvar : 0 ≤ ∑ i : Fin 4, (a i * b i - t / 4) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hv : ∑ i : Fin 4, (a i * b i - t / 4) ^ 2 = (∑ i, (a i * b i) ^ 2) - t ^ 2 / 4 := by
      simp [t, Fin.sum_univ_succ]; ring
    rw [hv] at hvar
    rw [hdiff, hD]; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht4)]
  have hprodD : 2 * (∑ i, (a i * b i - 1) ^ 2) ≤ D := by
    have hd : ∑ i, (a i * b i - 1) ^ 2 = (∑ i, (a i * b i) ^ 2) - 2 * t + 4 := by
      simp [t, Fin.sum_univ_succ]; ring
    rw [hd, hD]; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht4)]
  have bound (i : Fin 4) : (a i - 1) ^ 2 + (b i - 1) ^ 2 ≤
      16 * (a i - b i) ^ 2 + 4 * (a i * b i - 1) ^ 2 := by
    nlinarith [scalar_deviation (b := b i) (ha i) (entry_le_two a hA i),
      scalar_deviation (b := a i) (hb i) (entry_le_two b hB i)]
  have hs := sum_le_sum (s := univ) fun i _ => bound i
  simp only [sum_add_distrib, ← mul_sum] at hs
  change (∑ i, (a i - 1) ^ 2) + (∑ i, (b i - 1) ^ 2) ≤ 18 * D
  linarith

private lemma uniform_gap (A : FourMatrix) (hn : ∀ i j, 0 ≤ A i j)
    (h : ∀ i, ∑ j, A i j ^ 2 = 4) : Law.uniform.average A ≤ 1 - energy A / 864 := by
  have hsum := sum_nonneg (s := (univ : Finset (Fin 6)))
    (fun k _ => sq_nonneg (pairs (A 0) (A 1) k - pairs (A 2) (A 3) k.rev))
  have hi : ∑ k, (pairs (A 0) (A 1) k - pairs (A 2) (A 3) k.rev) ^ 2 =
      (∑ k, (pairs (A 0) (A 1) k) ^ 2) + (∑ k, (pairs (A 2) (A 3) k) ^ 2) -
      2 * (∑ k, pairs (A 0) (A 1) k * pairs (A 2) (A 3) k.rev) := by
    simp only [Fin.sum_univ_succ]; dsimp [Fin.rev]; ring
  rw [hi, ← pair_expansion] at hsum
  have he : energy A = deviation (A 0) + deviation (A 1) + deviation (A 2) + deviation (A 3) := by
    simp [energy, Fin.sum_univ_succ]; ring
  rw [he]
  linarith [pair_gap (A 0) (A 1) (hn 0) (hn 1) (h 0) (h 1),
    pair_gap (A 2) (A 3) (hn 2) (hn 3) (h 2) (h 3)]

/-! ## Cancellation of the first-order perturbation -/

private lemma marginal_moment (ν : Law) (i : Fin 4) (g : Row) :
    ∑ σ, ν.mass σ * g (σ i) = ∑ j, ν.marginal i j * g j := by
  simp only [Law.marginal_def, sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private lemma affine_moment (ν : Law) (hν : ν.UniformMarginals) (g : FourMatrix) :
    ∑ σ, ν.mass σ * (1 + ∑ i, g i (σ i)) = 1 + ∑ i, ∑ j, (1 / 4 : ℝ) * g i j := by
  simp only [mul_add, mul_one, sum_add_distrib, ν.sum_mass, mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _; rw [marginal_moment]
  exact sum_congr rfl fun j _ => congrArg (· * g i j) ((ν.uniformMarginals_iff.mp hν) i j)

private lemma prod_remainder (a b c d D : ℝ) (hc : |1 + c| ≤ 2) (hd : |1 + d| ≤ 2)
    (hab : |a * b| ≤ D) (hac : |a * c| ≤ D) (had : |a * d| ≤ D) (hbc : |b * c| ≤ D)
    (hbd : |b * d| ≤ D) (hcd : |c * d| ≤ D) :
    |(1 + a) * (1 + b) * (1 + c) * (1 + d) - (1 + a + b + c + d)| ≤ 11 * D := by
  have h0 : 0 ≤ D := (abs_nonneg _).trans hab
  have hab' : |a * b * (1 + c) * (1 + d)| ≤ 4 * D := by
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul (mul_le_mul hab hc (abs_nonneg _) h0) hd (abs_nonneg _)
      (by positivity : 0 ≤ D * 2)]
  have hpair (t : ℝ) (ht : |t| ≤ D) : |t * (1 + d)| ≤ 2 * D := by
    rw [abs_mul]; simpa [mul_comm] using mul_le_mul ht hd (abs_nonneg _) h0
  have he : (1 + a) * (1 + b) * (1 + c) * (1 + d) - (1 + a + b + c + d) =
      a * b * (1 + c) * (1 + d) + a * c * (1 + d) + b * c * (1 + d) + a * d + b * d + c * d := by
    ring
  rw [he]
  calc
    _ ≤ |a * b * (1 + c) * (1 + d)| + |a * c * (1 + d)| + |b * c * (1 + d)| +
        |a * d| + |b * d| + |c * d| := by
      grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le, abs_add_le]
    _ ≤ _ := by linarith [hpair (a * c) hac, hpair (b * c) hbc]

private lemma perturb (ν : Law) (hν : ν.UniformMarginals) (A : FourMatrix)
    (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, A i j ≤ 2) :
    ν.average A - Law.uniform.average A ≤ 22 * ν.totalVariation * energy A := by
  let g : FourMatrix := fun i j => A i j - 1
  let L (σ : Equiv.Perm (Fin 4)) := 1 + ∑ i, g i (σ i)
  let r (σ : Equiv.Perm (Fin 4)) := (∏ i, A i (σ i)) - L σ
  let Δ (σ : Equiv.Perm (Fin 4)) := ν.mass σ - Law.uniform.mass σ
  have hg (i j : Fin 4) : (g i j) ^ 2 ≤ energy A := by
    exact (single_le_sum (f := fun k => (g i k) ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, (g k l) ^ 2) (fun k _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mem_univ i))
  have hp (i j k l : Fin 4) : |g i j * g k l| ≤ energy A := by
    rw [abs_le]; constructor <;> nlinarith [hg i j, hg k l, sq_nonneg (g i j + g k l),
      sq_nonneg (g i j - g k l)]
  have hr (σ) : |r σ| ≤ 11 * energy A := by
    let x (i : Fin 4) := g i (σ i)
    have hx (i : Fin 4) : 1 + x i = A i (σ i) := by simp [x, g]
    have h := prod_remainder (x 0) (x 1) (x 2) (x 3) (energy A)
      (by rw [hx, abs_of_nonneg (hn _ _)]; exact hb _ _)
      (by rw [hx, abs_of_nonneg (hn _ _)]; exact hb _ _) (hp ..) (hp ..) (hp ..) (hp ..) (hp ..)
      (hp ..)
    apply le_trans (le_of_eq ?_) h
    congr 1
    simp [r, L, x, g, Fin.prod_univ_succ, Fin.sum_univ_succ]; ring
  have hl : ∑ σ, Δ σ * L σ = 0 := by
    simp only [Δ, sub_mul, sum_sub_distrib, L, affine_moment ν hν,
      affine_moment Law.uniform Law.uniform_uniformMarginals, sub_self]
  have hdiff : ν.average A - Law.uniform.average A = ∑ σ, Δ σ * r σ := by
    calc
      _ = ∑ σ, Δ σ * (∏ i, A i (σ i)) := by simp only [Δ, Law.average_def, sub_mul, sum_sub_distrib]
      _ = (∑ σ, Δ σ * r σ) + ∑ σ, Δ σ * L σ := by
        rw [← sum_add_distrib]; congr 1; ext σ; dsimp [r]; ring
      _ = _ := by rw [hl, add_zero]
  rw [hdiff]
  calc
    _ ≤ ∑ σ, |Δ σ| * (11 * energy A) := sum_le_sum fun σ _ => (le_abs_self _).trans (by
      rw [abs_mul]; gcongr; exact hr σ)
    _ = _ := by rw [← sum_mul, ν.totalVariation_def]; simp only [Δ, Law.uniform_mass]; ring

/-! ## Lowering the row exponent -/

-- The exponential tangent bound, followed by log(x) ≤ x − 1, controls the loss by a
-- linear term and a quadratic term. The row normalization absorbs the linear term.
private lemma power_lower (x δ : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) (hδ : 0 ≤ δ) (hp : 0 < 2 - δ) :
    x ^ 2 - δ * ((x - 1) + 3 * (x - 1) ^ 2) ≤ x ^ (2 - δ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hp.ne']; linarith
  have hl : x ^ 2 * Real.log x ≤ (x - 1) + 3 * (x - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (sq_nonneg x)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sq_nonneg (x - 1))]
  have hexp : 1 - δ * Real.log x ≤ x ^ (-δ) := by
    rw [Real.rpow_def_of_pos hpos]; linarith [Real.add_one_le_exp (Real.log x * (-δ))]
  rw [sub_eq_add_neg (2 : ℝ) δ, Real.rpow_add hpos, Real.rpow_two]
  nlinarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg x), mul_le_mul_of_nonneg_left hl hδ]

private lemma row_power_lower (a : Row) (hn : ∀ j, 0 ≤ a j) (hb : ∀ j, a j ≤ 2)
    (hrow : ∑ j, a j ^ 2 = 4) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    1 - (5 / 8) * δ * deviation a ≤ rowPowerMean (2 - δ) a := by
  let μ := (∑ j, a j ^ (2 - δ)) / 4
  have hlin : ∑ j, (a j - 1) = -deviation a / 2 := by
    dsimp [deviation]; simp [Fin.sum_univ_succ] at hrow ⊢; nlinarith
  have ht := sum_le_sum (s := (univ : Finset (Fin 4))) fun j _ =>
    power_lower (a j) δ (hn j) (hb j) hd (by linarith)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hlin, hrow] at ht
  have hm : 1 - 5 / 8 * δ * deviation a ≤ μ := by dsimp [μ]; unfold deviation at *; linarith
  have he : 0 ≤ deviation a := sum_nonneg fun _ _ => sq_nonneg _
  have hμ : 0 ≤ μ := div_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (hn j) _) (by norm_num)
  have hp : 0 < 2 - δ := by linarith
  rw [rowPowerMean_def]
  change _ ≤ μ ^ (1 / (2 - δ))
  by_cases hμ' : μ ≤ 1
  · refine hm.trans ?_
    calc
      μ = μ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hμ hμ' (by positivity)
        (by rw [div_le_one hp]; linarith)
  · exact (show 1 - 5 / 8 * δ * deviation a ≤ 1 by nlinarith [mul_nonneg hd he]).trans
      (Real.one_le_rpow (le_of_not_ge hμ') (by positivity))

private lemma product_loss {ι : Type*} (s : Finset ι) (f d : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, 1 - d i ≤ f i) :
    1 - ∑ i ∈ s, d i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    let t := ∑ i ∈ s, d i
    have ht : 0 ≤ t := sum_nonneg fun j _ => hd j
    by_cases h : 1 - t ≤ 0
    · exact (by linarith [hd a] : 1 - (d a + t) ≤ 0).trans
        (mul_nonneg (hf a) (prod_nonneg fun j _ => hf j))
    · calc
        _ ≤ (1 - d a) * (1 - t) := by nlinarith [mul_nonneg (hd a) ht]
        _ ≤ f a * (1 - t) := mul_le_mul_of_nonneg_right (hl a) (le_of_not_ge h)
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (hf a)

private lemma rowMean_nonneg (p : ℝ) (a : Row) (h : ∀ j, 0 ≤ a j) : 0 ≤ rowPowerMean p a := by
  rw [rowPowerMean_def]
  exact Real.rpow_nonneg
    (div_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (h j) _) (by norm_num)) _

private lemma power_gap (A : FourMatrix) (hn : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, A i j ≤ 2)
    (h : ∀ i, ∑ j, A i j ^ 2 = 4) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    1 - 5 / 8 * δ * energy A ≤ ∏ i, rowPowerMean (2 - δ) (A i) := by
  have hh := product_loss univ (fun i => rowPowerMean (2 - δ) (A i))
    (fun i => 5 / 8 * δ * deviation (A i)) (fun i => rowMean_nonneg _ _ (hn i))
    (fun i => by dsimp [deviation]; positivity)
    (fun i => row_power_lower _ (hn i) (hb i) (h i) δ hd hd')
  simpa [energy, ← mul_sum] using hh

/-! ## Row normalization and the uniform choice of parameters -/

private lemma mean_scale {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (f : Row) (hf : ∀ j, 0 ≤ f j) :
    rowPowerMean p (fun j => c * f j) = c * rowPowerMean p f := by
  simp only [rowPowerMean_def]
  simp only [Real.mul_rpow hc (hf _), ← mul_sum, mul_div_assoc]
  rw [Real.mul_rpow (Real.rpow_nonneg hc p) (div_nonneg (sum_nonneg fun j _ =>
    Real.rpow_nonneg (hf j) _) (by norm_num)), ← Real.rpow_mul hc, mul_one_div_cancel hp.ne',
    Real.rpow_one]

private lemma avg_scale (ν : Law) (c : Fin 4 → ℝ) (B : FourMatrix) :
    ν.average (fun i j => c i * B i j) = (∏ i, c i) * ν.average B := by
  rw [ν.average_def (fun i j => c i * B i j), ν.average_def B]
  simp only [prod_mul_distrib, mul_sum]
  exact sum_congr rfl fun σ _ => by ring

private lemma remove_normalization (ν : Law) (p : ℝ) (hp : 0 < p)
    (ih : ∀ A : FourMatrix, (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j ^ 2 = 4) →
      ν.average A ≤ ∏ i, rowPowerMean p (A i))
    (A : FourMatrix) (hn : ∀ i j, 0 ≤ A i j) : ν.average A ≤ ∏ i, rowPowerMean p (A i) := by
  by_cases hz : ∃ i, ∀ j, A i j = 0
  · obtain ⟨i, hi⟩ := hz
    rw [ν.average_eq_zero_of_zero_row i hi]
    exact prod_nonneg fun k _ => rowMean_nonneg p _ (hn k)
  push Not at hz
  let s (i : Fin 4) := Real.sqrt ((∑ j, A i j ^ 2) / 4)
  have hs (i : Fin 4) : 0 < s i := by
    obtain ⟨j, hj⟩ := hz i
    apply Real.sqrt_pos_of_pos; apply div_pos _ (by norm_num)
    exact (sq_pos_of_ne_zero hj).trans_le
      (single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j))
  let B : FourMatrix := fun i j => (s i)⁻¹ * A i j
  have hB (i j : Fin 4) : 0 ≤ B i j := mul_nonneg (inv_nonneg.mpr (hs i).le) (hn i j)
  have hBs (i : Fin 4) : ∑ j, B i j ^ 2 = 4 := by
    calc
      _ = ((s i) ^ 2)⁻¹ * ∑ j, A i j ^ 2 := by simp only [B, mul_pow, inv_pow, mul_sum]
      _ = 4 := by
        have he : (s i) ^ 2 = (∑ j, A i j ^ 2) / 4 := Real.sq_sqrt (by positivity)
        rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (sq_pos_of_pos (hs i)).ne']; linarith
  have hA : A = fun i j => s i * B i j := by
    ext i j; dsimp only [B]; rw [← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul]
  have hmeans (i : Fin 4) : rowPowerMean p (A i) = s i * rowPowerMean p (B i) := by
    conv_lhs => rw [hA]
    exact mean_scale hp (hs i).le _ (hB i)
  calc
    ν.average A = (∏ i, s i) * ν.average B := (congrArg ν.average hA).trans (avg_scale ν s B)
    _ ≤ (∏ i, s i) * (∏ i, rowPowerMean p (B i)) :=
      mul_le_mul_of_nonneg_left (ih B hB hBs) (prod_nonneg fun k _ => (hs k).le)
    _ = _ := by simp_rw [hmeans]; rw [prod_mul_distrib]

/-- **A robust four-row permanent inequality.** There exist $4/3<p<2$ and $\varepsilon>0$ such
that for every probability law on permutations of four columns with uniform coordinate marginals
and total-variation distance less than $\varepsilon$ from uniform, the expected permutation product
of any nonnegative four-by-four matrix is at most the product of its four row $L^p$ norms. The row
norms use uniform probability on the four columns. The same $p$ and $\varepsilon$ work for every
such law and matrix.

Source: OpenAI, *A strict four-row permanent inequality and permutation moments*, unpublished
preprint (26 September 2026), Theorem 1.1, p. 2
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-strict-four-row-permanent-inequality-and-permutation-moments-September-26-2026/main.pdf#page=2). -/
theorem robust_four_row_permanent : ∃ p : ℝ, 4 / 3 < p ∧ p < 2 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ ν : Law, ν.totalVariation < ε → ν.UniformMarginals →
    ∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ A i j) →
      ν.average A ≤ ∏ i, rowPowerMean p (A i) := by
  let δ : ℝ := 1 / 100000
  refine ⟨2 - δ, by norm_num [δ], by norm_num [δ], δ, by norm_num [δ], ?_⟩
  intro ν htv hν A hn
  apply remove_normalization ν (2 - δ) (by norm_num [δ]) _ A hn
  intro B hB hrow
  have hb (i j : Fin 4) := entry_le_two (B i) (hrow i) j
  have hE : 0 ≤ energy B := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have h₁ := uniform_gap B hB hrow
  have h₂ := perturb ν hν B hB hb
  have h₃ := power_gap B hB hb hrow δ (by norm_num [δ]) (by norm_num [δ])
  have h₄ := mul_le_mul_of_nonneg_right htv.le hE
  dsimp [δ] at h₃ h₄ ⊢
  linarith

end MathlibExt.LinearAlgebra.Matrix.WeightedPermutationAverage
