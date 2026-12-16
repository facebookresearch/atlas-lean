/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinPoissonApproximationDefs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-!
# Chen–Stein Poisson approximation for the number of occurrences

The first part of Theorem 1 of Arratia, Goldstein and Gordon: in the dependent Bernoulli setting
(`ProbabilityTheory.ChenStein.BernoulliSetting`) under a probability measure, the law of the count
`W = ∑_α X_α` (taken through `ENat.toNat`) and the Poisson law of mean `λ = ∑_α p_α` satisfy
`‖L(W) - L(Z)‖ ≤ 2[(b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})] ≤ 2(b₁ + b₂ + b₃)`.

The proof is the Chen–Stein argument. For a set `A ⊆ ℕ`, the solution `f` of the Stein equation
`λ f(k + 1) - k f(k) = 1_A(k) - P(Z ∈ A)` with `f(0) = 0` satisfies `|f| ≤ 1 ∧ 1.4 λ^{-1/2}` and
`|f(k + 1) - f(k)| ≤ (1 - e^{-λ})/λ` for `k ≥ 1`, as Lemma 1 gives for `h = 1_A`. Then
`P(W ∈ A) - P(Z ∈ A) = ∑_α E(p_α f(W + 1) - X_α f(W))`, and splitting each term at
`V_α = ∑_{β ∉ B_α} X_β`, a regrouping of the decomposition (12) in the proof of Theorem 1, bounds
it by the `α`-terms of `b₁`, `b₂` and `b₃'`. A Hahn decomposition turns the bound for sets into
the bound for `tvDist`, where the source takes the supremum over functions `h` with `‖h‖ = 1`.

## Main statement

* `tvDist_lawWToNat_poisson_le`: the bound of Theorem 1 on the total variation distance.

## Implementation notes

The source refers to Barbour and Eagleson (1983) for the proof of Lemma 1; the argument here is
different. The bound `|f| ≤ 1` comes from `P(Z ≤ k) P(Z > k) ≤ λ P(Z = k)`. When `√λ ≥ 1.4`
(otherwise `1 ∧ 1.4 λ^{-1/2} = 1`), the bound `|f| ≤ 1.4 λ^{-1/2}` comes from
`P(Z ≤ k) P(Z > k) ≤ 1.4 √λ P(Z = k)`: away from the mean through
`λ P(Z = k) ≥ (λ - k) P(Z ≤ k)` and `λ P(Z = k) ≥ (k + 1 - λ) P(Z > k)`, and near it through
Stirling's bound `k! ≤ e √k (k / e)^k`. The bound on `f(k + 1) - f(k)` follows from the signs of
the coefficients of the masses of `A` below, at and above `k`.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (Theorem 1, p. 11; Lemma 1, p. 20; §5, pp. 21–22)][arratia1989two]
-/

public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.ChenStein
open scoped ENNReal

section ENatSums

/-- The coercion `ℕ∞ → ℝ≥0∞` commutes with sums. -/
private theorem toENNReal_tsum {ι : Type*} (f : ι → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) :=
  CompleteLattice.summable.map_tsum ENat.toENNRealRingHom ENat.continuous_toENNReal

/-- The real value of `ENat.toNat` of a sum of natural numbers is their real sum: both are `0`
when the sum is infinite. -/
private theorem toNat_tsum_natCast {ι : Type*} (n : ι → ℕ) :
    (((∑' i, (n i : ℕ∞)).toNat : ℕ) : ℝ) = ∑' i, (n i : ℝ) := by
  have h1 : ∑' i, (n i : ℝ) = (∑' i, (n i : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.natCast_ne_top _]
    simp
  have h2 : ∑' i, (n i : ℝ≥0∞) = ((∑' i, (n i : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
    rw [toENNReal_tsum]; simp
  rw [h1, h2]
  cases (∑' i, (n i : ℕ∞)) using ENat.recTopCoe <;> simp

private theorem natCast_toNat_le_toENNReal (s : ℕ∞) : ((s.toNat : ℕ) : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
  cases s using ENat.recTopCoe <;> simp

/-- A countable sum of measurable `ℕ`-valued functions is measurable as an `ℕ∞`-valued one. -/
private theorem measurable_tsum_natCast {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {f : ι → Ω → ℕ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑' i, (f i ω : ℕ∞) := by
  have : PolishSpace ℕ∞ := ENat.isClosedEmbedding_toENNReal.polishSpace
  have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  exact Measurable.tsum fun i => (measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp (hf i)

end ENatSums

section Analytic

/-- The Poisson probability `P(Z = k) = e^{-λ} λ^k / k!`. -/
private noncomputable def ppmf (l : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-l) * l ^ k / (k.factorial : ℝ)

private theorem ppmf_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < ppmf l k := by
  unfold ppmf; positivity

private theorem ppmf_succ (l : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * ppmf l (k + 1) = l * ppmf l k := by
  unfold ppmf
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp
  push_cast
  ring

private theorem hasSum_ppmf {l : ℝ} (hl : 0 ≤ l) : HasSum (ppmf l) 1 := by
  have := hasSum_one_poissonMeasure l.toNNReal
  rw [Real.coe_toNNReal l hl] at this
  exact this

/-- `λ F(k - 1) ≤ k F(k)`, i.e. `E(Z; Z ≤ k) ≤ k P(Z ≤ k)`. -/
private theorem lam_mul_sum_range_le {l : ℝ} (hl : 0 < l) (k : ℕ) :
    l * ∑ i ∈ Finset.range k, ppmf l i ≤ k * ∑ i ∈ Finset.range (k + 1), ppmf l i := by
  have h1 : ∑ i ∈ Finset.range (k + 1), (i : ℝ) * ppmf l i =
      l * ∑ i ∈ Finset.range k, ppmf l i := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_add, Nat.cast_one, ppmf_succ, Nat.cast_zero, zero_mul, add_zero]
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_right hik (ppmf_pos hl i).le

/-- `λ F(k - 1) ≤ k (F(k) - P(Z = 0))`. -/
private theorem lam_mul_sum_range_le_sub {l : ℝ} (hl : 0 < l) (k : ℕ) :
    l * ∑ i ∈ Finset.range k, ppmf l i ≤
      k * (∑ i ∈ Finset.range (k + 1), ppmf l i - ppmf l 0) := by
  rw [Finset.sum_range_succ', add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := ppmf_succ l i
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hi
  nlinarith [ppmf_pos hl (i + 1)]

/-- `(k + 1) P(Z > k) ≤ λ P(Z ≥ k)`, i.e. `(k + 1) P(Z > k) ≤ E(Z; Z > k)`. -/
private theorem succ_mul_tail_le {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ((k : ℝ) + 1) * ∑' i, ppmf l (i + (k + 1)) ≤
      l * (ppmf l k + ∑' i, ppmf l (i + (k + 1))) := by
  have hs := (hasSum_ppmf hl.le).summable
  have hsk : Summable fun i => ppmf l (i + k) := (summable_nat_add_iff k).mpr hs
  have hsk1 : Summable fun i => ppmf l (i + (k + 1)) := (summable_nat_add_iff (k + 1)).mpr hs
  have h1 : ∑' i, ppmf l (i + k) = ppmf l k + ∑' i, ppmf l (i + (k + 1)) := by
    rw [hsk.tsum_eq_zero_add]
    simp only [zero_add]
    congr 1
    exact tsum_congr fun i => by rw [add_right_comm, add_assoc]
  have h2 : ∀ i : ℕ, ((i : ℝ) + ((k : ℝ) + 1)) * ppmf l (i + (k + 1)) = l * ppmf l (i + k) := by
    intro i
    have := ppmf_succ l (i + k)
    rw [Nat.add_assoc] at this
    push_cast at this
    linarith
  calc ((k : ℝ) + 1) * ∑' i, ppmf l (i + (k + 1))
      = ∑' i, ((k : ℝ) + 1) * ppmf l (i + (k + 1)) := (tsum_mul_left).symm
    _ ≤ ∑' i : ℕ, ((i : ℝ) + ((k : ℝ) + 1)) * ppmf l (i + (k + 1)) := by
        refine Summable.tsum_le_tsum (fun i => ?_) (hsk1.mul_left _) ?_
        · exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
            (ppmf_pos hl _).le
        · simp_rw [h2]; exact hsk.mul_left l
    _ = ∑' i : ℕ, l * ppmf l (i + k) := tsum_congr h2
    _ = l * ∑' i, ppmf l (i + k) := tsum_mul_left
    _ = _ := by rw [h1]

/-- Stirling's bound `k! ≤ e √k (k / e)^k` for `k ≥ 1`. -/
private theorem factorial_le_stirling {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h2 : √(2 * ((j + 1 : ℕ) : ℝ)) = √2 * √((j + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
  rw [h2] at h
  have h3 : (0 : ℝ) < √2 := by positivity
  nlinarith

/-- `e^{74/49} ≤ 5.6`. -/
private theorem exp_center_le : Real.exp (1 + 25 / 49) ≤ 28 / 5 := by
  rw [Real.exp_add]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (25 / 49) ≤ 1 / (1 - 25 / 49) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h3 : 0 < Real.exp (25 / 49) := Real.exp_pos _
  calc Real.exp 1 * Real.exp (25 / 49) ≤ 2.7182818286 * (1 / (1 - 25 / 49)) := by
        gcongr
    _ ≤ 28 / 5 := by norm_num

/-- Stirling's bound near the mean: if `k ≥ 1` and `(k - λ)² + (k - λ) / 2 ≤ 25 λ / 49`, then
`P(Z = k) ≥ 1 / (5.6 √λ)`. -/
private theorem one_le_ppmf_center {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k)
    (hc : ((k : ℝ) - l) ^ 2 + ((k : ℝ) - l) / 2 ≤ 25 / 49 * l) :
    1 ≤ 28 / 5 * √l * ppmf l k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set u : ℝ := k / l with hu
  have hu0 : 0 < u := div_pos hk0 hl
  have hku : (k : ℝ) = u * l := by rw [hu]; field_simp
  have e1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have e2 : u ^ k ≤ Real.exp (k * (u - 1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hu0.le e1 k
  have e3 : √u ≤ Real.exp ((u - 1) / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt e1
  have hexp : 1 + (u - 1) / 2 + k * (u - 1) + (l - k) ≤ 1 + 25 / 49 := by
    have h1 : (u - 1) / 2 + k * (u - 1) + (l - k) =
        (((k : ℝ) - l) ^ 2 + ((k : ℝ) - l) / 2) / l := by
      rw [hu]; field_simp; ring
    have h2 : (((k : ℝ) - l) ^ 2 + ((k : ℝ) - l) / 2) / l ≤ 25 / 49 := by
      rw [div_le_iff₀ hl]; linarith
    linarith
  have key : Real.exp 1 * √u * u ^ k * Real.exp (l - k) ≤ 28 / 5 := by
    calc Real.exp 1 * √u * u ^ k * Real.exp (l - k)
        ≤ Real.exp 1 * Real.exp ((u - 1) / 2) * Real.exp (k * (u - 1)) * Real.exp (l - k) := by
          gcongr
      _ = Real.exp (1 + (u - 1) / 2 + k * (u - 1) + (l - k)) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp (1 + 25 / 49) := Real.exp_le_exp.mpr hexp
      _ ≤ 28 / 5 := exp_center_le
  have hst := factorial_le_stirling hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsplit : Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k =
      (Real.exp 1 * √u * u ^ k * Real.exp (l - k)) * (√l * Real.exp (-l) * l ^ k) := by
    have hek : Real.exp 1 ^ k = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
    have hlk : Real.exp (l - k) * Real.exp (-l) = (Real.exp k)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have hsk : √(k : ℝ) = √u * √l := by rw [hku, Real.sqrt_mul hu0.le]
    have hpk : (k : ℝ) ^ k = u ^ k * l ^ k := by rw [hku, mul_pow]
    rw [div_pow, hek, hsk, hpk]
    calc Real.exp 1 * (√u * √l) * (u ^ k * l ^ k / Real.exp k)
        = Real.exp 1 * √u * u ^ k * √l * l ^ k * (Real.exp k)⁻¹ := by ring
      _ = _ := by rw [← hlk]; ring
  have hpos : 0 ≤ √l * Real.exp (-l) * l ^ k := by positivity
  have hfin : (k.factorial : ℝ) ≤ 28 / 5 * (√l * Real.exp (-l) * l ^ k) := by
    calc (k.factorial : ℝ) ≤ _ := hst
      _ = _ := hsplit
      _ ≤ 28 / 5 * (√l * Real.exp (-l) * l ^ k) := mul_le_mul_of_nonneg_right key hpos
  unfold ppmf
  rw [show 28 / 5 * √l * (Real.exp (-l) * l ^ k / (k.factorial : ℝ)) =
    (28 / 5 * (√l * Real.exp (-l) * l ^ k)) / k.factorial by ring]
  rw [le_div_iff₀ hfac, one_mul]
  exact hfin

/-- For `λ > 0`, `F(k) G(k) ≤ λ P(Z = k)` and, if `√λ ≥ 1.4`, `F(k) G(k) ≤ 1.4 √λ P(Z = k)`, where
`F(k) = P(Z ≤ k)` and `G(k) = P(Z > k)`. -/
private theorem cdf_mul_tail_le {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ppmf l i) * ∑' i, ppmf l (i + (k + 1)) ≤ l * ppmf l k ∧
      (7 / 5 ≤ √l → (∑ i ∈ Finset.range (k + 1), ppmf l i) * ∑' i, ppmf l (i + (k + 1)) ≤
        7 / 5 * √l * ppmf l k) := by
  set F := ∑ i ∈ Finset.range (k + 1), ppmf l i with hF
  set G := ∑' i, ppmf l (i + (k + 1)) with hG
  set π := ppmf l k
  have hs := (hasSum_ppmf hl.le).summable
  have hFG : F + G = 1 := by
    rw [hF, hG, hs.sum_add_tsum_nat_add (k + 1), (hasSum_ppmf hl.le).tsum_eq]
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => (ppmf_pos hl i).le
  have hG0 : 0 ≤ G := tsum_nonneg fun i => (ppmf_pos hl _).le
  have hπ0 : 0 < π := ppmf_pos hl k
  have hE1 : (l - k) * F ≤ l * π := by
    have h := lam_mul_sum_range_le hl k
    rw [Finset.sum_range_succ] at h
    rw [hF, Finset.sum_range_succ]
    linarith
  have hE2 : ((k : ℝ) + 1 - l) * G ≤ l * π := by
    have h := succ_mul_tail_le hl k
    linarith
  refine ⟨?_, fun hs7 => ?_⟩
  · calc F * G = G * ((l - k) * F) + F * (((k : ℝ) + 1 - l) * G) := by ring
      _ ≤ G * (l * π) + F * (l * π) :=
        add_le_add (mul_le_mul_of_nonneg_left hE1 hG0) (mul_le_mul_of_nonneg_left hE2 hF0)
      _ = (F + G) * (l * π) := by ring
      _ = l * π := by rw [hFG, one_mul]
  · set s := √l
    have hls : l = s ^ 2 := (Real.sq_sqrt hl.le).symm
    have hs0 : 0 < s := by positivity
    by_cases hA : 5 / 7 * s ≤ l - k
    · have h1 : 5 / 7 * s * F ≤ s ^ 2 * π := by
        rw [← hls]; exact (mul_le_mul_of_nonneg_right hA hF0).trans hE1
      have h2 : F ≤ 7 / 5 * s * π := by nlinarith
      nlinarith
    by_cases hB : 5 / 7 * s ≤ (k : ℝ) + 1 - l
    · have h1 : 5 / 7 * s * G ≤ s ^ 2 * π := by
        rw [← hls]; exact (mul_le_mul_of_nonneg_right hB hG0).trans hE2
      have h2 : G ≤ 7 / 5 * s * π := by nlinarith
      nlinarith
    push Not at hA hB
    have hk : 1 ≤ k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.cast_zero, sub_zero, hls] at hA
      nlinarith
    have hc : ((k : ℝ) - l) ^ 2 + ((k : ℝ) - l) / 2 ≤ 25 / 49 * l := by
      have hw : 25 / 49 * l = (5 / 7 * s) ^ 2 := by rw [hls]; ring
      rw [hw]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 7 * s - ((k : ℝ) - l) - 1)
        (by linarith : (0 : ℝ) ≤ 5 / 7 * s + ((k : ℝ) - l))]
    have hcen := one_le_ppmf_center hl hk hc
    nlinarith [sq_nonneg (F - G)]

/-- The solution of the Stein equation `λ f(k + 1) - k f(k) = 1_A(k) - c` with `f(0) = 0`. -/
private noncomputable def steinF (l : ℝ) (A : Set ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (∑ i ∈ Finset.range (k + 1), (A.indicator 1 i - c) * ppmf l i) / (l * ppmf l k)

/-- The **Stein equation** `λ f(k + 1) - k f(k) = 1_A(k) - c`. -/
private theorem steinF_eq {l : ℝ} (hl : 0 < l) (A : Set ℕ) (c : ℝ) (k : ℕ) :
    l * steinF l A c (k + 1) - k * steinF l A c k = A.indicator 1 k - c := by
  have hp := ppmf_pos hl
  cases k with
  | zero =>
    simp only [steinF, zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    field_simp [(hp 0).ne']
  | succ j =>
    simp only [steinF]
    rw [Finset.sum_range_succ, ← ppmf_succ l j]
    push_cast
    field_simp [(hp j).ne', (hp (j + 1)).ne']
    ring

/-- `∑_{i < n} (1_A(i) - c) P(Z = i) = P(Z ∈ A, Z < n) - c P(Z < n)`. -/
private theorem sum_indicator_sub (l : ℝ) (A : Set ℕ) (c : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (A.indicator 1 i - c) * ppmf l i =
      ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i - c * ∑ i ∈ Finset.range n, ppmf l i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `0 ≤ 1_A(i) ≤ 1`. -/
private theorem indicator_bounds (A : Set ℕ) (i : ℕ) :
    0 ≤ A.indicator (1 : ℕ → ℝ) i ∧ A.indicator (1 : ℕ → ℝ) i ≤ 1 := by
  by_cases h : i ∈ A <;> simp [h]

/-- The tail `c - P(Z ∈ A, Z < n)` lies in `[0, P(Z ≥ n)]` when `c = P(Z ∈ A)`. -/
private theorem tail_bounds {l : ℝ} (hl : 0 < l) (A : Set ℕ) {c : ℝ}
    (hc : HasSum (fun i => A.indicator 1 i * ppmf l i) c) (n : ℕ) :
    0 ≤ c - ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i ∧
      c - ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i ≤ ∑' i, ppmf l (i + n) := by
  have hs := (hasSum_ppmf hl.le).summable
  have h := hc.summable.sum_add_tsum_nat_add n
  rw [hc.tsum_eq] at h
  have ht : c - ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i =
      ∑' i, A.indicator 1 (i + n) * ppmf l (i + n) := by linarith
  rw [ht]
  have hsn : Summable fun i => ppmf l (i + n) := (summable_nat_add_iff n).mpr hs
  have hsa : Summable fun i => A.indicator 1 (i + n) * ppmf l (i + n) :=
    (summable_nat_add_iff n).mpr hc.summable
  refine ⟨tsum_nonneg fun i => mul_nonneg (indicator_bounds A _).1 (ppmf_pos hl _).le, ?_⟩
  refine Summable.tsum_le_tsum (fun i => ?_) hsa hsn
  exact mul_le_of_le_one_left (ppmf_pos hl _).le (indicator_bounds A _).2

/-- `0 ≤ P(Z ∈ A, Z < n) ≤ P(Z < n)`. -/
private theorem sum_indicator_bounds {l : ℝ} (hl : 0 < l) (A : Set ℕ) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i ∧
      ∑ i ∈ Finset.range n, A.indicator 1 i * ppmf l i ≤ ∑ i ∈ Finset.range n, ppmf l i :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (indicator_bounds A i).1 (ppmf_pos hl i).le,
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (ppmf_pos hl i).le (indicator_bounds A i).2⟩

/-- **Bound on the Stein solution** (Arratia, Goldstein and Gordon 1989, Lemma 1, for
`h = 1_A`): for `λ > 0` and `c = P(Z ∈ A)`, `|f(k + 1)| ≤ 1 ∧ 1.4 λ^{-1/2}`. -/
private theorem abs_steinF_succ_le {l : ℝ} (hl : 0 < l) (A : Set ℕ) {c : ℝ}
    (hc : HasSum (fun i => A.indicator 1 i * ppmf l i) c) (k : ℕ) :
    |steinF l A c (k + 1)| ≤ min 1 (1.4 / √l) := by
  simp only [steinF]
  rw [sum_indicator_sub]
  set a := ∑ i ∈ Finset.range (k + 1), A.indicator 1 i * ppmf l i
  set F := ∑ i ∈ Finset.range (k + 1), ppmf l i
  set G := ∑' i, ppmf l (i + (k + 1))
  have hs := (hasSum_ppmf hl.le).summable
  have hFG : F + G = 1 := by
    simp only [F, G]; rw [hs.sum_add_tsum_nat_add (k + 1), (hasSum_ppmf hl.le).tsum_eq]
  obtain ⟨hr0, hrG⟩ := tail_bounds hl A hc (k + 1)
  obtain ⟨ha0, haF⟩ := sum_indicator_bounds hl A (k + 1)
  have hπ := ppmf_pos hl k
  have hnum : |a - c * F| ≤ F * G := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ha0 (show 0 ≤ G by linarith),
      mul_nonneg hr0 (show 0 ≤ F by linarith), mul_le_mul_of_nonneg_right haF
        (show 0 ≤ G by linarith), mul_le_mul_of_nonneg_right hrG (show 0 ≤ F by linarith)]
  obtain ⟨h1, h2⟩ := cdf_mul_tail_le hl k
  have hd : 0 < l * ppmf l k := by positivity
  rw [abs_div, abs_of_pos hd]
  refine le_min ?_ ?_
  · rw [div_le_one hd]; exact hnum.trans h1
  · have hsl : 0 < √l := Real.sqrt_pos.mpr hl
    by_cases hs7 : 7 / 5 ≤ √l
    · rw [div_le_div_iff₀ hd hsl]
      have hls : l = √l * √l := (Real.mul_self_sqrt hl.le).symm
      calc |a - c * F| * √l ≤ 7 / 5 * √l * ppmf l k * √l :=
            mul_le_mul_of_nonneg_right (hnum.trans (h2 hs7)) hsl.le
        _ = 7 / 5 * (√l * √l) * ppmf l k := by ring
        _ = 1.4 * (l * ppmf l k) := by rw [← hls]; norm_num; ring
    · push Not at hs7
      have : 1 ≤ 1.4 / √l := by rw [le_div_iff₀ hsl]; norm_num; linarith
      exact (div_le_one hd |>.mpr (hnum.trans h1)).trans this

/-- Real-arithmetic core of the bound on `Δ f`. -/
private theorem abs_delta_aux {l K π π' p0 F' G x e r : ℝ} (hl : 0 < l) (hK : 0 < K)
    (hπ : 0 < π) (hlK : l * π' = K * π) (hx0 : 0 ≤ x) (hxF : x ≤ F') (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hr0 : 0 ≤ r) (hrG : r ≤ G) (hF'0 : 0 ≤ F') (hsum : F' + π + G = 1)
    (hE1 : l * F' ≤ K * (F' + π)) (hE2 : (K + 1) * G ≤ l * (π + G))
    (hP5 : l * F' ≤ K * (F' + π - p0)) :
    |((x + e * π) - (x + e * π + r) * (F' + π)) / (l * π) -
        (x - (x + e * π + r) * F') / (l * π')| ≤ (1 - p0) / l := by
  rw [hlK]
  set D := K * ((x + e * π) - (x + e * π + r) * (F' + π)) - l * (x - (x + e * π + r) * F')
  have hDeq : ((x + e * π) - (x + e * π + r) * (F' + π)) / (l * π) -
      (x - (x + e * π + r) * F') / (K * π) = D / (l * K * π) := by
    simp only [D]; field_simp
  rw [hDeq, abs_div, abs_of_pos (show (0 : ℝ) < l * K * π by positivity),
    div_le_div_iff₀ (by positivity) hl]
  have hG : G = 1 - F' - π := by linarith
  have hD : D = x * (K * G - l * G - l * π) + e * (π * (K * G + l * F')) +
      r * (l * F' - K * (F' + π)) := by
    simp only [D]; rw [hG]; ring
  have cx : K * G - l * G - l * π ≤ 0 := by nlinarith
  have cr : l * F' - K * (F' + π) ≤ 0 := by linarith
  have hG0 : 0 ≤ G := hr0.trans hrG
  have cP : 0 ≤ π * (K * G + l * F') := by positivity
  have hup : D ≤ π * (K * G + l * F') := by
    rw [hD]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0 cx, mul_nonpos_of_nonneg_of_nonpos hr0 cr,
      mul_le_of_le_one_left cP he1]
  have hlo : -(π * (K * G + l * F')) ≤ D := by
    rw [hD]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxF) cx,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrG) cr, mul_nonneg he0 cP]
  have hP : π * (K * G + l * F') ≤ K * π * (1 - p0) := by
    have : K * G + l * F' ≤ K * (1 - p0) := by rw [hG]; linarith
    calc π * (K * G + l * F') ≤ π * (K * (1 - p0)) := mul_le_mul_of_nonneg_left this hπ.le
      _ = K * π * (1 - p0) := by ring
  have hDabs : |D| ≤ K * π * (1 - p0) := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |D| * l ≤ K * π * (1 - p0) * l := mul_le_mul_of_nonneg_right hDabs hl.le
    _ = (1 - p0) * (l * K * π) := by ring

/-- **Bound on the increments of the Stein solution** (Arratia, Goldstein and Gordon 1989,
Lemma 1, for `h = 1_A`): for `λ > 0` and `c = P(Z ∈ A)`,
`|f(k + 2) - f(k + 1)| ≤ (1 - e^{-λ}) / λ`. -/
private theorem abs_steinF_sub_le {l : ℝ} (hl : 0 < l) (A : Set ℕ) {c : ℝ}
    (hc : HasSum (fun i => A.indicator 1 i * ppmf l i) c) (k : ℕ) :
    |steinF l A c (k + 2) - steinF l A c (k + 1)| ≤ (1 - Real.exp (-l)) / l := by
  simp only [steinF]
  rw [sum_indicator_sub, sum_indicator_sub, Finset.sum_range_succ _ (k + 1),
    Finset.sum_range_succ (fun i => ppmf l i) (k + 1)]
  set x := ∑ i ∈ Finset.range (k + 1), A.indicator 1 i * ppmf l i
  set F' := ∑ i ∈ Finset.range (k + 1), ppmf l i
  set G := ∑' i, ppmf l (i + (k + 2))
  set e := A.indicator (1 : ℕ → ℝ) (k + 1)
  set r := c - (x + e * ppmf l (k + 1)) with hr
  have hs := (hasSum_ppmf hl.le).summable
  have hc' : c = x + e * ppmf l (k + 1) + r := by rw [hr]; ring
  have hsum : F' + ppmf l (k + 1) + G = 1 := by
    have h := hs.sum_add_tsum_nat_add (k + 2)
    rw [(hasSum_ppmf hl.le).tsum_eq, Finset.sum_range_succ] at h
    exact h
  obtain ⟨hr0, hrG⟩ := tail_bounds hl A hc (k + 2)
  rw [Finset.sum_range_succ] at hr0 hrG
  obtain ⟨hx0, hxF⟩ := sum_indicator_bounds hl A (k + 1)
  obtain ⟨he0, he1⟩ := indicator_bounds A (k + 1)
  have hE1 := lam_mul_sum_range_le hl (k + 1)
  rw [Finset.sum_range_succ (fun i => ppmf l i) (k + 1)] at hE1
  have hE2 := succ_mul_tail_le hl (k + 1)
  have hP5 := lam_mul_sum_range_le_sub hl (k + 1)
  rw [Finset.sum_range_succ (fun i => ppmf l i) (k + 1)] at hP5
  have hlK := ppmf_succ l k
  have hpk : ppmf l 0 = Real.exp (-l) := by simp [ppmf]
  rw [← hpk, hc']
  push_cast at hE1 hE2 hP5 hlK ⊢
  exact abs_delta_aux hl (by positivity) (ppmf_pos hl _) hlK.symm hx0 hxF he0 he1 hr0 hrG
    (Finset.sum_nonneg fun i _ => (ppmf_pos hl i).le) hsum hE1 hE2 hP5

end Analytic

section Setting

private theorem pr_le_one {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B)
    (a : I) : pr P X a ≤ 1 :=
  calc pr P X a = ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := rfl
    _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by exact_mod_cast hX.le_one a ω
    _ = 1 := by simp

private theorem pr_ne_top {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B)
    (a : I) : pr P X a ≠ ⊤ :=
  ((pr_le_one hX a).trans_lt ENNReal.one_lt_top).ne

/-- Positive means with a finite sum have countable support, which here is all of `I`. -/
private theorem countable_of_bernoulliSetting {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    Countable I :=
  Set.countable_univ_iff.mp
    ((Summable.countable_support_ennreal hX.sum_ne_top).mono fun a _ => (hX.pos a).ne')

private theorem lam_eq_tsum {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    lam P X = ∑' a, (pr P X a).toReal :=
  ENNReal.tsum_toReal_eq fun a => pr_ne_top hX a

private theorem lam_pos {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) : 0 < lam P X := by
  obtain ⟨a⟩ := hX.nonempty
  exact ENNReal.toReal_pos ((hX.pos a).trans_le (le_tsum (pr P X) a)).ne' hX.sum_ne_top

private theorem measurable_natCast_comp {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℕ}
    (hY : Measurable Y) : Measurable fun ω => (Y ω : ℝ) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hY

private theorem measurable_toNat_W {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    Measurable fun ω => (W X ω).toNat :=
  (measurable_of_countable ENat.toNat).comp (measurable_tsum_natCast hX.measurable)

private theorem toENNReal_W {Ω I : Type*} (X : I → Ω → ℕ) (ω : Ω) :
    ((W X ω : ℕ∞) : ℝ≥0∞) = ∑' a, (X a ω : ℝ≥0∞) := by
  rw [W, toENNReal_tsum]; simp

private theorem lintegral_W {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    ∫⁻ ω, (W X ω : ℝ≥0∞) ∂P = ∑' a, pr P X a := by
  simp_rw [toENNReal_W]
  exact lintegral_tsum fun a =>
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hX.measurable a)).aemeasurable

private theorem ae_W_lt_top {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {P : Measure Ω}
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    ∀ᵐ ω ∂P, W X ω < ⊤ := by
  have hm : Measurable fun ω => ((W X ω : ℕ∞) : ℝ≥0∞) :=
    (measurable_of_countable (fun s : ℕ∞ => (s : ℝ≥0∞))).comp
      (measurable_tsum_natCast hX.measurable)
  filter_upwards [ae_lt_top' hm.aemeasurable (by rw [lintegral_W hX]; exact hX.sum_ne_top)]
    with ω hω
  rwa [← ENat.toENNReal_lt, ENat.toENNReal_top]

private theorem integrable_toNat_W {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) :
    Integrable (fun ω => ((W X ω).toNat : ℝ)) P := by
  refine ⟨(measurable_natCast_comp (measurable_toNat_W hX)).aestronglyMeasurable, ?_⟩
  have h : ∫⁻ ω, ‖((W X ω).toNat : ℝ)‖ₑ ∂P ≤ ∫⁻ ω, (W X ω : ℝ≥0∞) ∂P :=
    lintegral_mono fun ω => by rw [Real.eNorm_natCast]; exact natCast_toNat_le_toENNReal _
  exact h.trans_lt (by rw [lintegral_W hX]; exact hX.sum_ne_top.lt_top)

private theorem lawWToNat_real {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B)
    (A : Set ℕ) :
    (lawWToNat P X).real A = ∫ ω, A.indicator 1 (W X ω).toNat ∂P := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := A)), lawWToNat,
    integral_map (measurable_toNat_W hX).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

private theorem hasSum_poissonMeasure_real {l : ℝ} (hl : 0 ≤ l) (A : Set ℕ) :
    HasSum (fun i => A.indicator 1 i * ppmf l i) ((poissonMeasure l.toNNReal).real A) := by
  have hi : Integrable (A.indicator (1 : ℕ → ℝ)) (poissonMeasure l.toNNReal) :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have h := hasSum_integral_poissonMeasure hi
  rw [integral_indicator_one MeasurableSet.of_discrete, Real.coe_toNNReal l hl] at h
  convert h using 1
  ext i
  simp only [ppmf, smul_eq_mul]
  ring

end Setting

section Stein

private theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ ω, |g ω| ≤ C) :
    Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (h ω))

/-- Where `W < ⊤`: `W = U_α + V_α` and `U_α = X_α + Y_α` (through `ENat.toNat`), for the sums
`U_α`, `V_α` and `Y_α` over `B_α`, its complement and `B_α \ {α}`. -/
private theorem toNat_W_split {Ω I : Type*} {X : I → Ω → ℕ} {B : I → Set I}
    (hB : ∀ a, a ∈ B a) (a : I) {ω : Ω} (hω : W X ω < ⊤) :
    (W X ω).toNat = (∑' b : B a, (X b ω : ℕ∞)).toNat +
        (∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞)).toNat ∧
      (∑' b : B a, (X b ω : ℕ∞)).toNat =
        X a ω + (∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞)).toNat := by
  have h1 : W X ω = (∑' b : B a, (X b ω : ℕ∞)) + ∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞) :=
    (CompleteLattice.summable.tsum_add_tsum_compl CompleteLattice.summable).symm
  have h2 : (∑' b : B a, (X b ω : ℕ∞)) =
      (X a ω : ℕ∞) + ∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞) := by
    have h := tsum_union_of_disjoint (f := fun b => (X b ω : ℕ∞))
      (Set.disjoint_sdiff_right (s := ({a} : Set I)) (t := B a))
    have hs : ∑' (x : ({a} : Set I)), (X x ω : ℕ∞) = X a ω :=
      tsum_singleton a (fun b => (X b ω : ℕ∞))
    rw [Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr (hB a))] at h
    rw [h, hs]
  rw [h1] at hω
  obtain ⟨hU, hV⟩ := WithTop.add_ne_top.mp hω.ne
  have hY := (WithTop.add_ne_top.mp (h2 ▸ hU)).2
  refine ⟨by rw [h1, ENat.toNat_add hU hV], ?_⟩
  rw [h2, ENat.toNat_add (ENat.natCast_ne_top _) hY, ENat.toNat_natCast]

/-- The **Chen–Stein bound for one index** (Arratia, Goldstein and Gordon 1989, proof of
Theorem 1, with its terms regrouped): for `c₁ ≥ 0` and `f` with `|f| ≤ 1`, `|f(k + 1)| ≤ c₂` and
`|f(n + 1 + j) - f(n + 1)| ≤ c₁ j`, the term `|p_α E f(W + 1) - E X_α f(W)|` is at most
`c₁ p_α ∑_{β ∈ B_α} p_β + c₁ ∑_{β ∈ B_α \ {α}} E X_α X_β + c₂ E |E(X_α - p_α | V_α)|`, with
`V_α = ∑_{β ∉ B_α} X_β`. -/
private theorem eNorm_term_le {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Countable I]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℕ} {B : I → Set I}
    (hX : BernoulliSetting P X B) {f : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hf : ∀ k, |f k| ≤ 1) (hf₂ : ∀ k, |f (k + 1)| ≤ c₂)
    (hlip : ∀ n j : ℕ, |f (n + 1 + j) - f (n + 1)| ≤ c₁ * j) (a : I) :
    ‖(pr P X a).toReal * ∫ ω, f ((W X ω).toNat + 1) ∂P -
        ∫ ω, (X a ω : ℝ) * f (W X ω).toNat ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) +
        ENNReal.ofReal c₁ * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P +
        ENNReal.ofReal c₂ *
          ∫⁻ ω, ‖P[fun ω => (X a ω : ℝ) - (pr P X a).toReal | outsideSumSigma X B a] ω‖ₑ ∂P := by
  set p := (pr P X a).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hp]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pr_le_one hX a)
  have hofp : ENNReal.ofReal p = pr P X a := ENNReal.ofReal_toReal (pr_ne_top hX a)
  set N : Ω → ℕ := fun ω => (W X ω).toNat
  set Vf : Ω → ℕ∞ := fun ω => ∑' b : ((B a)ᶜ : Set I), (X b ω : ℕ∞)
  set V : Ω → ℕ := fun ω => (Vf ω).toNat
  set U : Ω → ℕ := fun ω => (∑' b : B a, (X b ω : ℕ∞)).toNat
  set Y : Ω → ℕ := fun ω => (∑' b : (B a \ {a} : Set I), (X b ω : ℕ∞)).toNat
  have hNm : Measurable N := measurable_toNat_W hX
  have hVfm : Measurable Vf := measurable_tsum_natCast fun b => hX.measurable b
  have hVm : Measurable V := (measurable_of_countable ENat.toNat).comp hVfm
  have hXa : Measurable fun ω => (X a ω : ℝ) := measurable_natCast_comp (hX.measurable a)
  have hfN : Measurable fun ω => f (N ω) := (measurable_of_countable f).comp hNm
  have hfN1 : Measurable fun ω => f (N ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hNm
  have hfV1 : Measurable fun ω => f (V ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hVm
  have hX1 : ∀ ω, (X a ω : ℝ) ≤ 1 := fun ω => by exact_mod_cast hX.le_one a ω
  have hX0 : ∀ ω, (0 : ℝ) ≤ X a ω := fun ω => Nat.cast_nonneg _
  have hsplit : ∀ ω, W X ω < ⊤ → N ω = U ω + V ω ∧ U ω = X a ω + Y ω :=
    fun ω hω => toNat_W_split hX.mem a hω
  -- integrability of the pieces, all bounded
  have iU : Integrable (fun ω => p * (f (N ω + 1) - f (V ω + 1))) P :=
    integrable_of_abs_le (measurable_const.mul (hfN1.sub hfV1)) 2 fun ω => by
      rw [abs_mul, abs_of_nonneg hp0]
      have := (abs_sub _ _).trans (add_le_add (hf (N ω + 1)) (hf (V ω + 1)))
      nlinarith [abs_nonneg (f (N ω + 1) - f (V ω + 1))]
  have iV : Integrable (fun ω => (p - X a ω) * f (V ω + 1)) P :=
    integrable_of_abs_le ((measurable_const.sub hXa).mul hfV1) 1 fun ω => by
      rw [abs_mul]
      have h1 : |p - X a ω| ≤ 1 := abs_le.mpr ⟨by linarith [hX1 ω], by linarith [hX0 ω]⟩
      nlinarith [abs_nonneg (p - X a ω), abs_nonneg (f (V ω + 1)), hf (V ω + 1)]
  have iY : Integrable (fun ω => (X a ω : ℝ) * (f (V ω + 1) - f (N ω))) P :=
    integrable_of_abs_le (hXa.mul (hfV1.sub hfN)) 2 fun ω => by
      rw [abs_mul, abs_of_nonneg (hX0 ω)]
      have := (abs_sub _ _).trans (add_le_add (hf (V ω + 1)) (hf (N ω)))
      nlinarith [abs_nonneg (f (V ω + 1) - f (N ω)), hX1 ω, hX0 ω]
  have iN1 : Integrable (fun ω => f (N ω + 1)) P :=
    integrable_of_abs_le hfN1 1 fun ω => hf _
  have iXN : Integrable (fun ω => (X a ω : ℝ) * f (N ω)) P :=
    integrable_of_abs_le (hXa.mul hfN) 1 fun ω => by
      rw [abs_mul, abs_of_nonneg (hX0 ω)]
      nlinarith [abs_nonneg (f (N ω)), hf (N ω), hX1 ω, hX0 ω]
  -- a regrouping of the decomposition (12) of Arratia, Goldstein and Gordon
  have hdec : p * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (X a ω : ℝ) * f (N ω) ∂P =
      (∫ ω, p * (f (N ω + 1) - f (V ω + 1)) ∂P +
          ∫ ω, (X a ω : ℝ) * (f (V ω + 1) - f (N ω)) ∂P) +
        ∫ ω, (p - X a ω) * f (V ω + 1) ∂P := by
    have iUY : Integrable (fun ω => p * (f (N ω + 1) - f (V ω + 1)) +
        (X a ω : ℝ) * (f (V ω + 1) - f (N ω))) P := iU.add iY
    rw [← integral_add iU iY, ← integral_add iUY iV, ← integral_const_mul,
      ← integral_sub (iN1.const_mul p) iXN]
    congr 1; ext ω; ring
  -- the `b₁` term
  have hU_le : ∀ ω, (U ω : ℝ≥0∞) ≤ ∑' b : B a, (X b ω : ℝ≥0∞) := fun ω => by
    refine (natCast_toNat_le_toENNReal _).trans_eq ?_
    rw [toENNReal_tsum]; simp
  have hbU : ‖∫ ω, p * (f (N ω + 1) - f (V ω + 1)) ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ ω, ‖p * (f (N ω + 1) - f (V ω + 1))‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, (X b ω : ℝ≥0∞)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_W_lt_top hX] with ω hω
          obtain ⟨hs1, -⟩ := hsplit ω hω
          have hl := hlip (V ω) (U ω)
          rw [show V ω + 1 + U ω = N ω + 1 by omega] at hl
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hp0]
          calc ENNReal.ofReal (p * |f (N ω + 1) - f (V ω + 1)|)
              ≤ ENNReal.ofReal (c₁ * (p * U ω)) :=
                ENNReal.ofReal_le_ofReal (by nlinarith)
            _ = ENNReal.ofReal c₁ * (pr P X a * (U ω : ℝ≥0∞)) := by
                rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hp0, hofp, ENNReal.ofReal_natCast]
            _ ≤ _ := by gcongr; exact hU_le ω
      _ = ENNReal.ofReal c₁ * (pr P X a * ∑' b : B a, pr P X b) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (pr_ne_top hX a),
            lintegral_tsum (f := fun (b : B a) ω => (X b ω : ℝ≥0∞)) fun b =>
              ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
                (hX.measurable b)).aemeasurable]
          rfl
  -- the `b₂` term
  have hY_le : ∀ ω, (Y ω : ℝ≥0∞) ≤ ∑' b : (B a \ {a} : Set I), (X b ω : ℝ≥0∞) := fun ω => by
    refine (natCast_toNat_le_toENNReal _).trans_eq ?_
    rw [toENNReal_tsum]; simp
  have hbY : ‖∫ ω, (X a ω : ℝ) * (f (V ω + 1) - f (N ω)) ∂P‖ₑ ≤
      ENNReal.ofReal c₁ * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ ω, ‖(X a ω : ℝ) * (f (V ω + 1) - f (N ω))‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal c₁ *
            ∑' b : (B a \ {a} : Set I), (X a ω * X b ω : ℝ≥0∞) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_W_lt_top hX] with ω hω
          obtain ⟨hs1, hs2⟩ := hsplit ω hω
          rw [ENNReal.tsum_mul_left]
          rcases (show X a ω = 0 ∨ X a ω = 1 by have := hX.le_one a ω; omega) with h0 | h1
          · simp [h0]
          · have hl := hlip (V ω) (Y ω)
            rw [show V ω + 1 + Y ω = N ω by omega] at hl
            rw [h1, Nat.cast_one, one_mul, Nat.cast_one, one_mul, Real.eNorm_eq_ofReal_abs,
              abs_sub_comm]
            calc ENNReal.ofReal |f (N ω) - f (V ω + 1)| ≤ ENNReal.ofReal (c₁ * Y ω) :=
                  ENNReal.ofReal_le_ofReal hl
              _ = ENNReal.ofReal c₁ * (Y ω : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_mul hc₁, ENNReal.ofReal_natCast]
              _ ≤ _ := by gcongr; exact hY_le ω
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum (f := fun (b : (B a \ {a} : Set I)) ω =>
              (X a ω : ℝ≥0∞) * (X b ω : ℝ≥0∞)) fun b =>
            (((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
              (hX.measurable a)).mul ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
                (hX.measurable b))).aemeasurable]
  -- the `b₃'` term, through the conditional expectation given `V_α`
  have hm : outsideSumSigma X B a ≤ mΩ := hVfm.comap_le
  set ψ : Ω → ℝ := fun ω => (X a ω : ℝ) - p
  have hψi : Integrable ψ P :=
    integrable_of_abs_le (hXa.sub measurable_const) 1 fun ω =>
      abs_le.mpr ⟨by linarith [hX0 ω], by linarith [hX1 ω]⟩
  have hφm : StronglyMeasurable[outsideSumSigma X B a] fun ω => f (V ω + 1) := by
    have : Measurable[outsideSumSigma X B a] fun ω => f (V ω + 1) :=
      (measurable_of_countable fun s : ℕ∞ => f (s.toNat + 1)).comp (comap_measurable Vf)
    exact this.stronglyMeasurable
  have hce := condExp_stronglyMeasurable_mul_of_bound hm hφm hψi 1
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hf _))
  have hT2 : ∫ ω, (p - X a ω) * f (V ω + 1) ∂P =
      -∫ ω, f (V ω + 1) * P[ψ | outsideSumSigma X B a] ω ∂P := by
    calc ∫ ω, (p - X a ω) * f (V ω + 1) ∂P
        = -∫ ω, ((fun ω => f (V ω + 1)) * ψ) ω ∂P := by
          rw [← integral_neg]; congr 1; ext ω; simp only [Pi.mul_apply, ψ]; ring
      _ = -∫ ω, P[(fun ω => f (V ω + 1)) * ψ | outsideSumSigma X B a] ω ∂P := by
          rw [integral_condExp hm]
      _ = -∫ ω, f (V ω + 1) * P[ψ | outsideSumSigma X B a] ω ∂P := by
          rw [integral_congr_ae hce]; rfl
  have hbV : ‖∫ ω, (p - X a ω) * f (V ω + 1) ∂P‖ₑ ≤
      ENNReal.ofReal c₂ * ∫⁻ ω, ‖P[ψ | outsideSumSigma X B a] ω‖ₑ ∂P := by
    rw [hT2, eNorm_neg]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (f _)]
    gcongr
    exact hf₂ _
  rw [hdec]
  exact (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add hbU hbY)) hbV)

end Stein

section Main

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- The **Chen–Stein bound for one set** (Arratia, Goldstein and Gordon 1989, proof of
Theorem 1): `|P(W ∈ A) - P(Z ∈ A)| ≤ (b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})`. -/
private theorem ofReal_abs_lawWToNat_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : I → Ω → ℕ} {B : I → Set I} (hX : BernoulliSetting P X B) (A : Set ℕ) :
    ENNReal.ofReal |(lawWToNat P X).real A - (poissonMeasure (lam P X).toNNReal).real A| ≤
      (b₁ P X B + b₂ P X B) * ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
        b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X))) := by
  have : Countable I := countable_of_bernoulliSetting hX
  have hl : 0 < lam P X := lam_pos hX
  have hc := hasSum_poissonMeasure_real hl.le A
  set c := (poissonMeasure (lam P X).toNNReal).real A
  set f := steinF (lam P X) A c
  set c₁ := (1 - Real.exp (-lam P X)) / lam P X
  set c₂ := min 1 (1.4 / Real.sqrt (lam P X))
  have hc₁ : 0 ≤ c₁ :=
    div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))) hl.le
  have hf₂ : ∀ k, |f (k + 1)| ≤ c₂ := abs_steinF_succ_le hl A hc
  have hf : ∀ k, |f k| ≤ 1 := by
    intro k
    cases k with
    | zero => simp [f, steinF]
    | succ k => exact (hf₂ k).trans (min_le_left _ _)
  have hlip : ∀ n j : ℕ, |f (n + 1 + j) - f (n + 1)| ≤ c₁ * j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := abs_steinF_sub_le hl A hc (n + j)
      rw [show n + j + 2 = n + 1 + (j + 1) by omega, show n + j + 1 = n + 1 + j by omega] at h
      calc |f (n + 1 + (j + 1)) - f (n + 1)|
          ≤ |f (n + 1 + (j + 1)) - f (n + 1 + j)| + |f (n + 1 + j) - f (n + 1)| :=
            abs_sub_le _ _ _
        _ ≤ c₁ + c₁ * j := add_le_add h ih
        _ = c₁ * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  -- the Stein identity `P(W ∈ A) - P(Z ∈ A) = ∑_α (p_α E f(W + 1) - E X_α f(W))`
  set N : Ω → ℕ := fun ω => (W X ω).toNat
  have hNm : Measurable N := measurable_toNat_W hX
  have hfN : Measurable fun ω => f (N ω) := (measurable_of_countable f).comp hNm
  have hfN1 : Measurable fun ω => f (N ω + 1) :=
    (measurable_of_countable fun n => f (n + 1)).comp hNm
  have iA : Integrable (fun ω => A.indicator (1 : ℕ → ℝ) (N ω)) P :=
    integrable_of_abs_le ((measurable_of_countable (A.indicator (1 : ℕ → ℝ))).comp hNm) 1
      fun ω => by
        obtain ⟨h0, h1⟩ := indicator_bounds A (N ω)
        rw [abs_of_nonneg h0]; exact h1
  have iN1 : Integrable (fun ω => f (N ω + 1)) P := integrable_of_abs_le hfN1 1 fun ω => hf _
  have iNf : Integrable (fun ω => (N ω : ℝ) * f (N ω)) P := by
    refine Integrable.mono' (integrable_toNat_W hX)
      ((measurable_natCast_comp hNm).mul hfN).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hf _)
  have hXf : ∀ a ω, ‖(X a ω : ℝ) * f (N ω)‖ₑ ≤ (X a ω : ℝ≥0∞) := fun a ω => by
    rw [eNorm_mul, Real.eNorm_natCast]
    calc (X a ω : ℝ≥0∞) * ‖f (N ω)‖ₑ ≤ (X a ω : ℝ≥0∞) * 1 := by
          gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr (hf _)
      _ = (X a ω : ℝ≥0∞) := mul_one _
  have h1 : (lawWToNat P X).real A - c =
      lam P X * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (N ω : ℝ) * f (N ω) ∂P := by
    calc (lawWToNat P X).real A - c = ∫ ω, (A.indicator (1 : ℕ → ℝ) (N ω) - c) ∂P := by
          rw [lawWToNat_real hX A, integral_sub iA (integrable_const c), integral_const,
            probReal_univ, one_smul]
      _ = ∫ ω, (lam P X * f (N ω + 1) - (N ω : ℝ) * f (N ω)) ∂P := by
          congr 1; ext ω; exact (steinF_eq hl A c (N ω)).symm
      _ = lam P X * ∫ ω, f (N ω + 1) ∂P - ∫ ω, (N ω : ℝ) * f (N ω) ∂P := by
          rw [integral_sub (iN1.const_mul _) iNf, integral_const_mul]
  have h2 : ∫ ω, (N ω : ℝ) * f (N ω) ∂P = ∑' a, ∫ ω, (X a ω : ℝ) * f (N ω) ∂P := by
    have hpt : ∀ ω, (N ω : ℝ) * f (N ω) = ∑' a, (X a ω : ℝ) * f (N ω) := fun ω => by
      rw [tsum_mul_right, ← toNat_tsum_natCast]; rfl
    simp_rw [hpt]
    refine integral_tsum (fun a =>
      ((measurable_natCast_comp (hX.measurable a)).mul hfN).aestronglyMeasurable) ?_
    exact ne_top_of_le_ne_top hX.sum_ne_top
      (tsum_le_tsum fun a => lintegral_mono fun ω => hXf a ω)
  have hs1 : Summable fun a => (pr P X a).toReal * ∫ ω, f (N ω + 1) ∂P :=
    (ENNReal.summable_toReal hX.sum_ne_top).mul_right _
  have hs2 : Summable fun a => ∫ ω, (X a ω : ℝ) * f (N ω) ∂P := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hX.sum_ne_top) fun a => ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (pr_ne_top hX a)
      ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => hXf a ω))
  have hid : (lawWToNat P X).real A - c = ∑' a, ((pr P X a).toReal * ∫ ω, f (N ω + 1) ∂P -
      ∫ ω, (X a ω : ℝ) * f (N ω) ∂P) := by
    rw [h1, h2, hs1.tsum_sub hs2, tsum_mul_right, ← lam_eq_tsum hX]
  -- summing the bounds of `eNorm_term_le`
  rw [← Real.eNorm_eq_ofReal_abs, hid]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  refine (tsum_le_tsum fun a => eNorm_term_le hX hc₁ hf hf₂ hlip a).trans (le_of_eq ?_)
  have e1 : ∑' a, pr P X a * ∑' b : B a, pr P X b = b₁ P X B := by
    simp only [b₁, ENNReal.tsum_mul_left]
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, e1]
  simp only [b₂, b₃']
  ring

/-- **Poisson approximation for the number of occurrences** (Arratia, Goldstein and Gordon 1989,
Theorem 1, first part): in the dependent Bernoulli setting under a probability measure
(nonempty countable `I`, measurable `X_α ∈ {0, 1}`, every `p_α > 0`, `λ = ∑ p_α < ∞`,
`α ∈ B_α`; then `λ > 0`), with `Z` Poisson of mean `λ` and `L(W)` the law of `W.toNat` (equal to
the law of `W`, as `W < ⊤` almost surely),
`‖L(W) - L(Z)‖ ≤ 2[(b₁ + b₂)(1 - e^{-λ})/λ + b₃'(1 ∧ 1.4 λ^{-1/2})] ≤ 2(b₁ + b₂ + b₃)`.

Source: Arratia, Goldstein and Gordon (1989), Theorem 1. -/
public theorem tvDist_lawWToNat_poisson_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) :
    ENNReal.ofReal (tvDist (lawWToNat P X) (poissonMeasure (lam P X).toNNReal)) ≤
        2 * ((b₁ P X B + b₂ P X B) *
            ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
          b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))) ∧
      2 * ((b₁ P X B + b₂ P X B) *
            ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
          b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))) ≤
        2 * (b₁ P X B + b₂ P X B + b₃ P X B) := by
  have hl : 0 < lam P X := lam_pos hX
  refine ⟨?_, ?_⟩
  · have : IsProbabilityMeasure (lawWToNat P X) := by unfold lawWToNat; infer_instance
    obtain ⟨s, hs⟩ :=
      exists_isHahnDecomposition (lawWToNat P X) (poissonMeasure (lam P X).toNNReal)
    have h1 := ofReal_abs_lawWToNat_sub_le hX s
    have h2 := ofReal_abs_lawWToNat_sub_le hX sᶜ
    rw [hs.tvDist_eq]
    set R := (b₁ P X B + b₂ P X B) * ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) +
      b₃' P X B * ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X)))
    set μ := lawWToNat P X
    set ν := poissonMeasure (lam P X).toNNReal
    calc ENNReal.ofReal (ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ))
        ≤ ENNReal.ofReal (|μ.real s - ν.real s| + |μ.real sᶜ - ν.real sᶜ|) := by
          refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (le_abs_self _))
          rw [abs_sub_comm]; exact le_abs_self _
      _ = ENNReal.ofReal |μ.real s - ν.real s| + ENNReal.ofReal |μ.real sᶜ - ν.real sᶜ| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ R + R := add_le_add h1 h2
      _ = 2 * R := (two_mul R).symm
  · have h₁ : ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, div_le_one hl]
      linarith [Real.add_one_le_exp (-lam P X)]
    have h₂ : ENNReal.ofReal (min 1 (1.4 / Real.sqrt (lam P X))) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (min_le_left _ _)
    have h₃ := b₃'_le_b₃ P X B hX
    refine mul_le_mul_right (add_le_add ?_ ?_) 2
    · exact mul_le_of_le_one_right zero_le h₁
    · exact (mul_le_of_le_one_right zero_le h₂).trans h₃

end Main

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
