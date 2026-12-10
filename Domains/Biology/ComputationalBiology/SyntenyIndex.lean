/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.SubGaussian

/-!
# Chernoff bound for a chance-low synteny index

Under the gene-gain-and-loss null model, a synteny index below
`2k(1-p) - √(-k log δ)` arises with probability at most `δ`, and such a
finding is certifiable only for neighbourhood half-size
`k ≥ -log δ / (4(1-p)²)`. Writing the deficit below the null mean as
`a > 0`, i.e. `δ = exp(-a²/k)`, the bound reads
`Pr(SI < 2k(1-p) - a) ≤ exp(-a²/k)`, strictly decreasing in `a`.

Source: G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer:
a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definitions and methods,
Lemma 1 (Eqs (1)–(5)) and Corollaries 1–2 (Eq (6)),
https://doi.org/10.1186/s12864-019-6395-5.
-/

@[expose] public section

namespace WantedExt.Biology.SyntenyIndexWanted

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

/-- Null-model singular probability `p = |G₁ △ G₂| / (2n)` for common genome size `n`
and symmetric-difference size `s`. With `s ≤ 2n` this lies in `[0, 1]`
(`unitInterval.div_mem`). -/
noncomputable def singularProb (s n : ℕ) : ℝ := (s : ℝ) / (2 * (n : ℝ))

/-- Synteny index of the null model: `SI = 2k - ∑ Zᵢ`, where each `Zᵢ` marks the `i`-th
of the `2k` neighbours of `g` in `G₁` as singular (`1`) or not (`0`). For Bernoulli `Zᵢ`,
`2k - SI` counts the singular neighbours. -/
def syntenyIndex (k : ℕ) {Ω : Type*} (Z : Fin (2 * k) → Ω → ℝ) (ω : Ω) : ℝ :=
  2 * (k : ℝ) - ∑ i, Z i ω

/-- Low-synteny significance threshold `(k/n)(2n - s) - √(-k log δ)`. -/
noncomputable def lowThreshold (k n s : ℕ) (δ : ℝ) : ℝ :=
  ((k : ℝ) / (n : ℝ)) * (2 * (n : ℝ) - (s : ℝ)) - Real.sqrt (-(k : ℝ) * Real.log δ)

/-- The null mean `(k/n)(2n - s)` equals `2k(1-p)`, for `n ≥ 1`. -/
private theorem meanThreshold_eq (k n s : ℕ) (hn : 0 < n) :
    ((k : ℝ) / (n : ℝ)) * (2 * (n : ℝ) - (s : ℝ)) =
      2 * (k : ℝ) * (1 - singularProb s n) := by
  unfold singularProb
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have h2n : (2 : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hn0
  field_simp

/-- Hoeffding tail bound for the synteny index: for independent AEMeasurable `Zᵢ ∈ [0, 1]`
with mean `p` and `t ≥ 0`, the centered sum `∑ (Zᵢ - p)` equals the shortfall
`2k(1-p) - SI`, so Hoeffding's inequality for sub-Gaussian sums bounds
`Pr(SI < 2k(1-p) - t)` by `exp(-t²/k)`. -/
private theorem tail_le_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k n s : ℕ) (Z : Fin (2 * k) → Ω → ℝ)
    (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[Z i] = singularProb s n)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | syntenyIndex k Z ω < 2 * (k : ℝ) * (1 - singularProb s n) - t} ≤
      Real.exp (-(t ^ 2) / (k : ℝ)) := by
  have h14 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    simp
    norm_num
  have hsumc : (↑(∑ _i : Fin (2 * k), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) =
      (k : ℝ) / 2 := by
    simp_rw [h14]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
    ring
  have h2c : (2 : ℝ) *
      (↑(∑ _i : Fin (2 * k), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = (k : ℝ) := by
    rw [hsumc]
    ring
  have hcomp : iIndepFun (fun i : Fin (2 * k) ↦ (fun x : ℝ ↦ x - μ[Z i]) ∘ Z i) μ :=
    h_indep.comp _ (fun i ↦ measurable_id.sub_const _)
  have hindepC : iIndepFun (fun i : Fin (2 * k) ↦ fun ω ↦ Z i ω - μ[Z i]) μ :=
    iIndepFun.congr (fun i ↦ ae_of_all _ (fun ω ↦ rfl)) hcomp
  have hhoeff : μ.real {ω | t ≤ ∑ i ∈ Finset.univ, (Z i ω - μ[Z i])} ≤
      Real.exp (-(t ^ 2) /
        (2 * (↑(∑ _i : Fin (2 * k), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ))) :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (X := fun i : Fin (2 * k) ↦ fun ω ↦ Z i ω - μ[Z i])
      (c := fun _ : Fin (2 * k) ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0))
      (s := Finset.univ) hindepC
      (fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (hmeas i) (hZ i)) ht
  have hsum : ∀ ω : Ω, (∑ i : Fin (2 * k), (Z i ω - μ[Z i])) =
      (∑ i : Fin (2 * k), Z i ω) - 2 * (k : ℝ) * singularProb s n := by
    intro ω
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hsub : {ω | syntenyIndex k Z ω < 2 * (k : ℝ) * (1 - singularProb s n) - t} ⊆
      {ω | t ≤ ∑ i : Fin (2 * k), (Z i ω - μ[Z i])} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    have hs := hsum ω
    simp only [syntenyIndex] at h
    linarith
  rw [h2c] at hhoeff
  exact (measureReal_mono hsub).trans hhoeff

/-- **Sevillya–Adato–Snir, Lemma 1 (Chernoff bound) and Corollaries 1–2 (neighbourhood
size).** Under the null hypothesis, `g ∈ G₁ ∩ G₂` stays in place and no rearrangement
moves genes around it, so with `|G₁| = |G₂| = n` and `p = |G₁ △ G₂|/(2n)` the `2k`
neighbours of `g` in `G₁` are singular independently with probability `p`, i.e.
`2k - SI ∼ Bin(2k, p)`. For any `δ ∈ (0, 1)`, a synteny index below
`k/n ⬝ (2n - |G₁ △ G₂|) - √(-k log δ)` — i.e. below `2k(1-p) - √(-k log δ)` — arises
from gain and loss alone with probability at most `δ`. Moreover, such a significant low
index is certifiable only if `k ≥ -log δ / (4(1-p)²)`. The significance grows
exponentially as `SI` decreases: at deficit `a > 0` below the null mean, i.e.
`δ = exp(-a²/k)`, the threshold is `2k(1-p) - a` and
`Pr(SI < 2k(1-p) - a) ≤ exp(-a²/k)`, strictly decreasing in `a`.

The `Zᵢ ∈ [0, 1]` and mean-`p` hypotheses generalize the source Bernoulli indicators;
`k ≥ 1` and `n ≥ 1` make `exp(-a²/k)` and `p` well defined; `2k < n` renders the `k ≪ n`
circular-genome distinctness of the `2k` neighbours, and `s ≤ 2n` the shared-size bound giving
`p ∈ [0, 1]`.

Source: G. Sevillya, O. Adato, S. Snir, "Detecting horizontal gene transfer:
a probabilistic approach", BMC Genomics 21(Suppl 1) (2020) 106, Definitions and methods,
Lemma 1 (Eqs (1)–(5)) and Corollaries 1–2 (Eq (6)),
https://doi.org/10.1186/s12864-019-6395-5. -/
public theorem synteny_lowTail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k n s : ℕ) (δ : ℝ) (Z : Fin (2 * k) → Ω → ℝ)
    (hk : 0 < k) (hn : 0 < n) (hkn : 2 * k < n) (hs : s ≤ 2 * n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h_indep : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[Z i] = singularProb s n) :
    (μ.real {ω | syntenyIndex k Z ω < lowThreshold k n s δ} ≤ δ) ∧
      ((0 < lowThreshold k n s δ) →
        (-Real.log δ) / (4 * (1 - singularProb s n) ^ 2) ≤ (k : ℝ)) ∧
      (∀ a : ℝ, 0 < a →
        (lowThreshold k n s (Real.exp (-(a ^ 2) / (k : ℝ))) =
          2 * (k : ℝ) * (1 - singularProb s n) - a ∧
        μ.real {ω | syntenyIndex k Z ω < 2 * (k : ℝ) * (1 - singularProb s n) - a} ≤
          Real.exp (-(a ^ 2) / (k : ℝ)))) ∧
      (∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ →
        Real.exp (-(a₂ ^ 2) / (k : ℝ)) < Real.exp (-(a₁ ^ 2) / (k : ℝ))) := by
  have _ := hkn
  have _ := hs
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hlog : Real.log δ < 0 := by
    have h := Real.log_lt_log hδ0 hδ1
    rwa [Real.log_one] at h
  have harg : (0 : ℝ) ≤ (-(k : ℝ)) * Real.log δ :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (le_of_lt hkR)) (le_of_lt hlog)
  have htsq : (Real.sqrt (-(k : ℝ) * Real.log δ)) ^ 2 = (-(k : ℝ)) * Real.log δ :=
    Real.sq_sqrt harg
  have hthresh : lowThreshold k n s δ =
      2 * (k : ℝ) * (1 - singularProb s n) - Real.sqrt (-(k : ℝ) * Real.log δ) := by
    unfold lowThreshold
    rw [meanThreshold_eq k n s hn]
  have h1 : μ.real {ω | syntenyIndex k Z ω < lowThreshold k n s δ} ≤ δ := by
    rw [hthresh]
    have hcore := tail_le_exp k n s Z h_indep hmeas hZ hmean
      (Real.sqrt (-(k : ℝ) * Real.log δ)) (Real.sqrt_nonneg _)
    have hexp : (-((Real.sqrt (-(k : ℝ) * Real.log δ)) ^ 2) / (k : ℝ)) = Real.log δ := by
      rw [htsq]
      field_simp
    rw [hexp, Real.exp_log hδ0] at hcore
    exact hcore
  have h2 : (0 < lowThreshold k n s δ) →
      (-Real.log δ) / (4 * (1 - singularProb s n) ^ 2) ≤ (k : ℝ) := by
    intro hpos
    rw [hthresh] at hpos
    have htM : Real.sqrt (-(k : ℝ) * Real.log δ) < 2 * (k : ℝ) * (1 - singularProb s n) := by
      linarith
    have hMpos : 0 < 2 * (k : ℝ) * (1 - singularProb s n) :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) htM
    have h2k : (0 : ℝ) < 2 * (k : ℝ) := mul_pos (by norm_num) hkR
    have h1p : 0 < 1 - singularProb s n := pos_of_mul_pos_right hMpos (le_of_lt h2k)
    have hsq : (Real.sqrt (-(k : ℝ) * Real.log δ)) ^ 2 <
        (2 * (k : ℝ) * (1 - singularProb s n)) ^ 2 :=
      sq_lt_sq' (by linarith [hMpos, Real.sqrt_nonneg (-(k : ℝ) * Real.log δ)]) htM
    rw [htsq] at hsq
    have h4pos : (0 : ℝ) < 4 * (1 - singularProb s n) ^ 2 :=
      mul_pos (by norm_num) (pow_pos h1p 2)
    rw [div_le_iff₀ h4pos]
    have e1 : (k : ℝ) * (-Real.log δ) = (-(k : ℝ)) * Real.log δ := by ring
    have e2 : (k : ℝ) * ((k : ℝ) * (4 * (1 - singularProb s n) ^ 2)) =
        (2 * (k : ℝ) * (1 - singularProb s n)) ^ 2 := by ring
    have hmul : (k : ℝ) * (-Real.log δ) <
        (k : ℝ) * ((k : ℝ) * (4 * (1 - singularProb s n) ^ 2)) := by
      rw [e1, e2]
      exact hsq
    have hlt : -Real.log δ < (k : ℝ) * (4 * (1 - singularProb s n) ^ 2) :=
      lt_of_mul_lt_mul_left hmul (le_of_lt hkR)
    exact le_of_lt hlt
  have h3 : ∀ a : ℝ, 0 < a →
      (lowThreshold k n s (Real.exp (-(a ^ 2) / (k : ℝ))) =
        2 * (k : ℝ) * (1 - singularProb s n) - a ∧
      μ.real {ω | syntenyIndex k Z ω < 2 * (k : ℝ) * (1 - singularProb s n) - a} ≤
        Real.exp (-(a ^ 2) / (k : ℝ))) := by
    intro a ha
    have hlogexp : Real.log (Real.exp (-(a ^ 2) / (k : ℝ))) = (-(a ^ 2) / (k : ℝ)) :=
      Real.log_exp _
    have harg2 : (-(k : ℝ)) * Real.log (Real.exp (-(a ^ 2) / (k : ℝ))) = a ^ 2 := by
      rw [hlogexp]
      field_simp
    have hsqrt : Real.sqrt ((-(k : ℝ)) * Real.log (Real.exp (-(a ^ 2) / (k : ℝ)))) = a := by
      rw [harg2, Real.sqrt_sq (le_of_lt ha)]
    constructor
    · unfold lowThreshold
      rw [meanThreshold_eq k n s hn, hsqrt]
    · exact tail_le_exp k n s Z h_indep hmeas hZ hmean a (le_of_lt ha)
  have h4 : ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ < a₂ →
      Real.exp (-(a₂ ^ 2) / (k : ℝ)) < Real.exp (-(a₁ ^ 2) / (k : ℝ)) := by
    intro a₁ a₂ ha₁ h12
    rw [Real.exp_lt_exp]
    have hsq12 : a₁ ^ 2 < a₂ ^ 2 := pow_lt_pow_left₀ h12 (le_of_lt ha₁) two_ne_zero
    have hneg : -(a₂ ^ 2) < -(a₁ ^ 2) := neg_lt_neg hsq12
    exact div_lt_div_of_pos_right hneg hkR
  exact ⟨h1, h2, h3, h4⟩

end WantedExt.Biology.SyntenyIndexWanted
