/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# The finite Gibbs variational principle and temperature limits of softmax

For fixed costs `c` on a nonempty finite type and temperature `σ > 0`, the softmax of `-c / σ`
uniquely minimizes expected cost plus `σ` times negative Shannon entropy on the closed simplex. The
objective gap is `σ` times the relative entropy from the candidate to the softmax. As `σ → +∞`
the distribution becomes uniform on all indices; as `σ → 0⁺` it becomes uniform on the set of
global cost minimizers, including when the minimum is attained more than once.
-/

@[expose] public noncomputable section

namespace Real

open Finset Filter Topology
open InformationTheory (klFun klFun_nonneg klFun_eq_zero_iff)

variable {ι : Type*} [Fintype ι]

private theorem corrected_term {p q : ℝ} (hs : q = 0 → p = 0) :
    p * log (p / q) + q - p = q * klFun (p / q) := by
  by_cases hq : q = 0
  · simp [hq, hs hq]
  · unfold klFun
    field_simp

/-- Finite Gibbs inequality for nonnegative weights of equal total mass, with `p` vanishing
where `q` does. The sum `∑ i, p i * log (p i / q i)` is nonnegative and is zero exactly when
the weights agree pointwise. No normalization or strict positivity of the weights is needed. -/
theorem sum_mul_log_div_nonneg_eq_zero_iff (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, q i = 0 → p i = 0)
    (hm : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, p i * log (p i / q i) ∧
      ((∑ i, p i * log (p i / q i)) = 0 ↔ ∀ i, p i = q i) := by
  have hterm i := mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i)))
  have heq : ∑ i, q i * klFun (p i / q i) = ∑ i, p i * log (p i / q i) := by
    simp only [← corrected_term (hs _), sum_sub_distrib, sum_add_distrib, hm, add_sub_cancel_right]
  rw [← heq]
  refine ⟨sum_nonneg fun i _ => hterm i, ?_, ?_⟩
  · intro h i
    have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 h i (mem_univ i)
    by_cases hq0 : q i = 0
    · exact (hs i hq0).trans hq0.symm
    · have hf := (mul_eq_zero.mp hz).resolve_left hq0
      exact (div_eq_one_iff_eq hq0).1 ((klFun_eq_zero_iff (div_nonneg (hp i) (hq i))).1 hf)
  · intro h
    rw [heq]
    exact sum_eq_zero fun i _ => by
      by_cases hz : q i = 0 <;> simp [h i, hz]

/-- **Strict Gibbs inequality.** Let `p` and `q` be nonnegative weights on a finite type with
equal total mass, `∑ i, p i = ∑ i, q i`, and with `p i = 0` wherever `q i = 0`. If `p ≠ q`, then
`∑ i, p i * log (q i) < ∑ i, p i * log (p i)`, with `0 log 0` read as `0`. For probability
vectors with positive entries this is the strict form of Gibbs' inequality.

Source: derived here, from `Real.sum_mul_log_div_nonneg_eq_zero_iff`. -/
theorem sum_mul_log_lt_sum_mul_log_of_ne {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, q i = 0 → p i = 0) (hm : ∑ i, p i = ∑ i, q i) (hne : p ≠ q) :
    ∑ i, p i * log (q i) < ∑ i, p i * log (p i) := by
  obtain ⟨h0, hiff⟩ := sum_mul_log_div_nonneg_eq_zero_iff p q hp hq hs hm
  have hpos : 0 < ∑ i, p i * log (p i / q i) :=
    lt_of_le_of_ne h0 fun h => hne (funext (hiff.1 h.symm))
  have hsplit : ∀ i, p i * log (p i / q i) = p i * log (p i) - p i * log (q i) := fun i => by
    by_cases hpi : p i = 0
    · simp [hpi]
    · rw [log_div hpi fun h => hpi (hs i h)]
      ring
  simp_rw [hsplit] at hpos
  rw [sum_sub_distrib] at hpos
  linarith

/-- For a probability vector `p`, its expected cost plus `σ` times its negative Shannon entropy
(natural logarithms, with `0 * log 0 = 0`). The formula is defined for all real weights. -/
def entropyRegularizedCost (σ : ℝ) (c p : ι → ℝ) : ℝ :=
  ∑ i, (p i * c i + σ * (p i * log (p i)))

private theorem entropyRegularizedCost_partition [Nonempty ι] {σ : ℝ} (hσ : 0 < σ) (c p : ι → ℝ)
    (hp : ∑ i, p i = 1) : entropyRegularizedCost σ c p =
      σ * (∑ i, p i * log (p i / softmax (fun j => -c j / σ) i)) -
        σ * logSumExp (fun j => -c j / σ) := by
  let z := fun j => -c j / σ
  have hterm i : p i * c i + σ * (p i * log (p i)) =
      σ * (p i * log (p i / softmax z i)) - p i * (σ * logSumExp z) := by
    by_cases hi : p i = 0
    · simp [hi]
    · rw [log_div hi (softmax_pos z i).ne', log_softmax]
      dsimp only [z]
      field_simp
      ring
  simp only [entropyRegularizedCost, hterm, sum_sub_distrib, ← mul_sum, ← sum_mul, hp, one_mul, z]

/-- At positive temperature `σ`, for real weights `p` of sum one, the cost gap from the softmax
is `σ * ∑ i, p i * log (p i / softmax (-c / σ) i)`. For nonnegative `p` the sum is its KL
divergence from the softmax, also on the boundary of the simplex. -/
theorem entropyRegularizedCost_sub_softmax [Nonempty ι] {σ : ℝ} (hσ : 0 < σ) (c p : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    entropyRegularizedCost σ c p - entropyRegularizedCost σ c (softmax (fun j => -c j / σ)) =
      σ * ∑ i, p i * log (p i / softmax (fun j => -c j / σ) i) := by
  let z := fun j => -c j / σ
  rw [entropyRegularizedCost_partition hσ c p hp, entropyRegularizedCost_partition hσ c _
    (sum_softmax z)]
  simp [div_self (softmax_pos z _).ne', z]

/-- For `σ > 0`, the softmax of `-c / σ` uniquely minimizes expected cost plus `σ` times
negative Shannon entropy over all nonnegative vectors of sum one, including boundary points. -/
theorem softmax_minimizes_entropyRegularizedCost [Nonempty ι] {σ : ℝ} (hσ : 0 < σ) (c p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    entropyRegularizedCost σ c (softmax (fun i => -c i / σ)) ≤ entropyRegularizedCost σ c p ∧
      (entropyRegularizedCost σ c p = entropyRegularizedCost σ c (softmax (fun i => -c i / σ)) ↔
        p = softmax (fun i => -c i / σ)) := by
  let z := fun i => -c i / σ
  obtain ⟨hn, he⟩ := sum_mul_log_div_nonneg_eq_zero_iff p (softmax z) hp
    (fun i => (softmax_pos z i).le) (fun i h => ((softmax_pos z i).ne' h).elim)
    (hsum.trans (sum_softmax z).symm)
  have gap := entropyRegularizedCost_sub_softmax hσ c p hsum
  refine ⟨sub_nonneg.mp (gap ▸ mul_nonneg hσ.le hn), fun h => ?_, fun h => h ▸ rfl⟩
  have hz := (mul_eq_zero.mp (gap.symm.trans (sub_eq_zero.mpr h))).resolve_left hσ.ne'
  exact funext (he.mp hz)

/-- For fixed finite costs, as temperature tends to `+∞` each softmax coordinate tends to the
reciprocal of the number of indices. -/
theorem tendsto_softmax_neg_div_atTop (c : ι → ℝ) (i : ι) :
    Tendsto (fun σ => softmax (fun j => -c j / σ) i) atTop (𝓝 (Fintype.card ι : ℝ)⁻¹) := by
  let : Nonempty ι := ⟨i⟩
  have hw (j : ι) : Tendsto (fun σ : ℝ => exp (-c j / σ)) atTop (𝓝 1) := by
    have hz : Tendsto (fun σ : ℝ => -c j / σ) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-c j)
    simpa only [Function.comp_def, exp_zero] using (continuous_exp.tendsto 0).comp hz
  have hsum := tendsto_finsetSum univ (fun j _ => hw j)
  simpa [softmax, Pi.div_def] using (hw i).div hsum (by simp)

/-- For fixed finite costs, as temperature tends to zero from above each cost minimizer gets an
equal share of the limiting softmax mass, and every nonminimizer gets zero. -/
theorem tendsto_softmax_neg_div_nhdsGT_zero (c : ι → ℝ) (i : ι) :
    Tendsto (fun σ => softmax (fun j => -c j / σ) i) (𝓝[>] (0 : ℝ))
      (𝓝 (if ∀ j, c i ≤ c j then
        ((univ.filter (fun j => ∀ l, c j ≤ c l)).card : ℝ)⁻¹ else 0)) := by
  classical
  let : Nonempty ι := ⟨i⟩
  obtain ⟨m, _, hm⟩ := exists_min_image univ c univ_nonempty
  have hmin j := hm j (mem_univ j)
  let w := fun (σ : ℝ) (j : ι) => exp ((c m - c j) / σ)
  let a := fun j => if ∀ l, c j ≤ c l then (1 : ℝ) else 0
  have hw j : Tendsto (fun σ => w σ j) (𝓝[>] 0) (𝓝 (a j)) := by
    by_cases hj : ∀ l, c j ≤ c l
    · simp [w, a, hj, le_antisymm (hmin j) (hj m)]
    · have hlt : c m < c j := lt_of_le_of_ne (hmin j) fun h => hj (h ▸ hmin)
      have hn := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hlt)
      simpa [w, a, hj, div_eq_mul_inv, Function.comp_def] using tendsto_exp_atBot.comp hn
  let M := univ.filter (fun j => ∀ l, c j ≤ c l)
  have hcard : ∑ j, a j = (M.card : ℝ) := by simp [a, sum_boole, M]
  have hmSet : m ∈ M := mem_filter.mpr ⟨mem_univ m, hmin⟩
  have hpos : 0 < M.card := card_pos.mpr ⟨m, hmSet⟩
  have hsum := tendsto_finsetSum univ (fun j _ => hw j)
  have hnz : ∑ j, a j ≠ 0 := hcard ▸ Nat.cast_ne_zero.mpr hpos.ne'
  have hlim := (hw i).div hsum hnz
  have shift (σ : ℝ) : softmax (fun j => -c j / σ) i = w σ i / ∑ j, w σ j := by
    rw [← softmax_add_const (fun j => -c j / σ) (c m / σ)]
    have harg j : -c j / σ + c m / σ = (c m - c j) / σ := by ring
    simp only [softmax, w, harg]
  simpa only [shift, Pi.div_def, hcard, a, ite_div, one_div, zero_div, M] using hlim

end Real
