/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CramerUpperBound
public import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Relative deviations of empirical Gaussian second moments -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Real
open MathlibExt.Probability.CramerUpperBound

/-- For `s>0`, `k>0` and measurable independent random variables `X i`, each distributed
as the square of a standard normal under a probability measure `μ`, bound the tail of their
empirical mean `A` on the far side of `s` from `1`: `P((s−1)(A−s) ≥ 0)` is at most
`exp(-k (s−1−log s)/2)`. This includes both tails and gives `1` at `s=1`.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*,
Proposition 1, (11) (arXiv:1109.4668); the optimized Chernoff bound is derived here. -/
theorem empirical_gaussian_square_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hX : ∀ i, IdentDistrib (X i) (fun x : ℝ => x ^ 2) μ (gaussianReal 0 1))
    {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | 0 ≤ (s - 1) * ((k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, X i ω) - s)} ≤
      exp (-(k : ℝ) * ((s - 1 - log s) / 2)) := by
  let t := (s - 1) / (2 * s)
  have hden : 0 < 2 * s := by positivity
  have ht : t < 1 / 2 := (div_lt_iff₀ hden).2 (by linarith)
  have hInt : Integrable (fun ω => exp (t * X 0 ω)) μ :=
    ((hX 0).comp (show Measurable (fun z : ℝ => exp (t * z)) by fun_prop)).integrable_iff.2
      (integrable_exp_mul_sq_stdGaussian ht)
  have hcg : log (mgf (X 0) μ t) = log s / 2 := by
    rw [mgf_congr_of_identDistrib _ _ (hX 0), mgf_sq_stdGaussian]
    have hsub : 1 - 2 * t = s⁻¹ := by dsimp [t]; field_simp; ring
    rw [hsub, Real.log_inv, Real.log_sqrt (inv_nonneg.mpr hs.le), Real.log_inv]
    ring
  apply measure_empiricalMean_le_of_threshold hm hi (fun i => (hX i).trans (hX 0).symm) hInt hk
  intro ω hω
  let A := (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω
  change 0 ≤ (s - 1) * (A - s) at hω
  change _ ≤ t * A - _
  rw [hcg]
  have hgap : 0 ≤ t * (A - s) := by
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    exact div_nonneg hω hden.le
  have hts : t * s = (s - 1) / 2 := by dsimp [t]; field_simp
  nlinarith

/-- The Gaussian-square tail rate `(s−1−log s)/2` is strictly positive for every `s>0`
other than `1`. Thus either nontrivial relative deviation has an exponentially small tail.

Sources: Mossel, Roch and Sly, Proposition 1, (11) (arXiv:1109.4668); derived here. -/
theorem gaussian_square_rate_pos {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) :
    0 < (s - 1 - log s) / 2 := by linarith [Real.log_lt_sub_one_of_pos hs hne]

/-- For `0<δ<1`, there is a `c>0` depending only on `δ` such that, for every probability
space, every measurable independent sample of standard-normal squares, and every `k>0`,
the probability that its empirical mean differs from one by at least `δ` is at most
`2 exp(-k c)`.

Sources: Mossel, Roch and Sly, Proposition 1, (11) (arXiv:1109.4668); derived here. -/
theorem gaussian_square_deviation {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, IdentDistrib (X i) (fun x : ℝ => x ^ 2) μ (gaussianReal 0 1)) → ∀ k : ℕ, 0 < k →
      μ.real {ω | δ ≤ |(k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, X i ω) - 1|} ≤
        2 * exp (-(k : ℝ) * c) := by
  let rate := fun s : ℝ => (s - 1 - log s) / 2
  refine ⟨min (rate (1 - δ)) (rate (1 + δ)), lt_min
    (gaussian_square_rate_pos (by linarith) (by linarith))
    (gaussian_square_rate_pos (by linarith) (by linarith)), ?_⟩
  intro Ω _ μ _ X hm hi hd k hk
  let A := fun ω => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω
  let F := fun s : ℝ => {ω | 0 ≤ (s - 1) * (A ω - s)}
  have hF (s : ℝ) (hs : 0 < s) : μ.real (F s) ≤ exp (-(k : ℝ) * rate s) :=
    empirical_gaussian_square_tail X hm hi hd hs hk
  have hsub : {ω | δ ≤ |A ω - 1|} ⊆ F (1 - δ) ∪ F (1 + δ) := by
    intro ω hω
    change δ ≤ |A ω - 1| at hω
    rcases le_total (A ω) 1 with h | h
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hω
      change 0 ≤ ((1 - δ) - 1) * (A ω - (1 - δ))
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hω
      change 0 ≤ ((1 + δ) - 1) * (A ω - (1 + δ))
      exact mul_nonneg (by linarith) (by linarith)
  calc
    _ ≤ μ.real (F (1 - δ) ∪ F (1 + δ)) := measureReal_mono hsub
    _ ≤ μ.real (F (1 - δ)) + μ.real (F (1 + δ)) := measureReal_union_le _ _
    _ ≤ exp (-(k : ℝ) * rate (1 - δ)) + exp (-(k : ℝ) * rate (1 + δ)) :=
      add_le_add (hF _ (by linarith)) (hF _ (by linarith))
    _ ≤ _ := by
      rw [two_mul]
      have hn : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
      exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) hn))
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) hn))

/-- Fix `0<δ<1`. For independent sites with centered Gaussian sum and difference projections
of positive variances `v,w`, suppose explicitly that the normalized projection squares
`Pᵢ=(Xᵢ+Yᵢ)²/v`, `Mᵢ=(Xᵢ−Yᵢ)²/w` are each a measurable independent sequence of standard
normal squares. No independence between the two sequences is needed. The empirical mean of
`XᵢYᵢ` departs from `(v−w)/4` by at least `δ(v+w)/4` with probability at most `4 exp(-kc)`,
for `k>0` and some `c>0` depending only on `δ`. Only the stated square-law properties enter.

Sources: Mossel, Roch and Sly, *Robust estimation of latent tree graphical models*, proof of
Proposition 1 and (11) (arXiv:1109.4668); using the two-square polarization identity. -/
theorem gaussian_product_deviation {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : ℕ → Ω → ℝ) (v w : ℝ), 0 < v → 0 < w →
      let P := fun i ω => (X i ω + Y i ω) ^ 2 / v
      let M := fun i ω => (X i ω - Y i ω) ^ 2 / w
      (∀ i, Measurable (P i)) → (∀ i, Measurable (M i)) → iIndepFun P μ → iIndepFun M μ →
      (∀ i, IdentDistrib (P i) (fun z : ℝ => z ^ 2) μ (gaussianReal 0 1)) →
      (∀ i, IdentDistrib (M i) (fun z : ℝ => z ^ 2) μ (gaussianReal 0 1)) → ∀ k : ℕ, 0 < k →
      μ.real {ω | δ * (v + w) / 4 ≤
        |(k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, X i ω * Y i ω) - (v - w) / 4|} ≤
        4 * exp (-(k : ℝ) * c) := by
  obtain ⟨c, hc, hbound⟩ := gaussian_square_deviation hδ hδ₁
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ X Y v w hv hw P M hp hm hip him hdp hdm k hk
  let avg := fun (Z : ℕ → Ω → ℝ) ω => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, Z i ω
  let bad := fun (Z : ℕ → Ω → ℝ) => {ω | δ ≤ |avg Z ω - 1|}
  have hP := hbound μ P hp hip hdp k hk
  have hM := hbound μ M hm him hdm k hk
  have hpol (ω : Ω) : 4 * (avg (fun i z => X i z * Y i z) ω - (v - w) / 4) =
      v * (avg P ω - 1) - w * (avg M ω - 1) := by
    have hs : 4 * (∑ i ∈ Finset.range k, X i ω * Y i ω) =
        v * (∑ i ∈ Finset.range k, P i ω) - w * (∑ i ∈ Finset.range k, M i ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [P, M]
      field_simp
      ring
    dsimp only [avg]
    linear_combination (k : ℝ)⁻¹ * hs
  calc
    _ ≤ μ.real (bad P ∪ bad M) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro ω hω
      by_contra hn
      have hp' : |avg P ω - 1| < δ := lt_of_not_ge fun h => hn (Or.inl h)
      have hm' : |avg M ω - 1| < δ := lt_of_not_ge fun h => hn (Or.inr h)
      obtain ⟨hp₁, hp₂⟩ := abs_lt.mp hp'
      obtain ⟨hm₁, hm₂⟩ := abs_lt.mp hm'
      change δ * (v + w) / 4 ≤ |avg (fun i z => X i z * Y i z) ω - (v - w) / 4| at hω
      apply (not_lt_of_ge hω)
      refine abs_lt.mpr ⟨?_, ?_⟩
      · nlinarith only [hpol ω, mul_lt_mul_of_pos_left hp₁ hv, mul_lt_mul_of_pos_left hm₂ hw]
      · nlinarith only [hpol ω, mul_lt_mul_of_pos_left hp₂ hv, mul_lt_mul_of_pos_left hm₁ hw]
    _ ≤ μ.real (bad P) + μ.real (bad M) := measureReal_union_le _ _
    _ ≤ _ := by change μ.real _ + μ.real _ ≤ _; linarith [hP, hM]

end ProbabilityTheory
