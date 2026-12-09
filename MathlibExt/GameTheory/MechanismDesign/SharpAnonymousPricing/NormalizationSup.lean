/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Normalization

@[expose] public section

/-! # Normalization by `sup AP = 1`, without an attained price

The source normalizes `sup_p AP(p) = 1` by scaling values. That supremum need not be attained:
for the equal-revenue buyer of mass `1` alone, `AP(p) = p/(p + 1) < 1` for every `p > 0`, while
`AP(p) → 1` (`equalRevenue_sup_not_attained`, `equalRevenue_near_tight`). So the attained-price
hypothesis of `saturated_null_mass` (`1 ≤ AP(base, p₀)`) is not implied by the source's
normalization.

The all-saturated case does not need attainment. At an all-saturated maximizer, every price
`p₀ > 0` has `AP(base, p₀) ≤ r₀ + Σ dᵢ` (`apCurve_base_le_mass`). So the near-tight normalization
`∀ ε > 0, ∃ p₀ > 0, 1 - ε ≤ AP(base, p₀)` already gives `r₀ + Σ dᵢ ≥ 1`
(`saturated_null_mass_sup`), and `exists_unsaturated_sup` follows.

`ObligationBetaSup` is the corrected open statement under the near-tight normalization. The
earlier `ObligationBeta` (false, `not_obligationBeta`) and `ObligationBetaNormalized` (attained
normalization) are kept unchanged. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQCompact (IsLexMax)

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-! ## The control: a supremum that is not attained -/

lemma apCurve_equalRevenue_one {p : ℝ} (hp : 0 < p) :
    apCurve (Fin.cons (fun q : ℝ => 1 * (1 - q)) (fun i : Fin 0 => i.elim0) :
      Fin 1 → ℝ → ℝ) p = p / (p + 1) := by
  have hs : sellQuantile (fun q : ℝ => 1 * (1 - q)) p = 1 / (p + 1) :=
    sellQuantile_equalRevenue (by norm_num) hp
  unfold apCurve
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [hs]
  field_simp
  ring

/-- For the single equal-revenue buyer `q ↦ 1 * (1 - q)`, there is no `p₀ > 0` with `1 ≤ apCurve
(Fin.cons (fun q => 1 * (1 - q)) Fin.elim0) p₀`. -/
theorem equalRevenue_sup_not_attained :
    ¬ ∃ p₀ > 0, 1 ≤ apCurve (Fin.cons (fun q : ℝ => 1 * (1 - q)) (fun i : Fin 0 => i.elim0) :
      Fin 1 → ℝ → ℝ) p₀ := by
  rintro ⟨p₀, hp₀, h⟩
  rw [apCurve_equalRevenue_one hp₀, le_div_iff₀ (by linarith)] at h
  linarith

/-- For every `ε > 0`, there exists `p₀ > 0` with `1 - ε ≤ apCurve (Fin.cons (fun q => 1 * (1 -
q)) Fin.elim0) p₀`. -/
theorem equalRevenue_near_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, 1 - ε ≤ apCurve (Fin.cons (fun q : ℝ => 1 * (1 - q)) (fun i : Fin 0 => i.elim0) :
      Fin 1 → ℝ → ℝ) p₀ := by
  refine ⟨1 / ε, by positivity, ?_⟩
  rw [apCurve_equalRevenue_one (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  have : (1 - ε) * (1 / ε + 1) = 1 / ε - ε := by field_simp; ring
  rw [this]
  linarith [hε.le]

/-! ## The all-saturated maximizer under the near-tight normalization -/

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

/-- Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `(x i).1 = r i (a i)` for
all `i`, and `p₀ > 0`, `apCurve (Fin.cons (fun q => r₀ * (1 - q)) r) p₀ ≤ r₀ + ∑ i, (x i).2`. -/
theorem apCurve_base_le_mass (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) (hsat : ∀ i, (x i).1 = r i (a i)) {p₀ : ℝ}
    (hp₀ : 0 < p₀) :
    apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀ ≤
      r₀ + ∑ i, (x i).2 := by
  set B : Fin (n + 1) → ℝ → ℝ := Fin.cons (fun q => r₀ * (1 - q)) r
  have hBc : ∀ j, ContinuousOn (B j) (Icc 0 1) := fun j =>
    Fin.cases (by simp only [B, Fin.cons_zero]; fun_prop) (fun i => (h2 i).cont) j
  have hB0 : ∀ j, 0 ≤ B j 0 := fun j =>
    Fin.cases (by simp [B, hr₀]) (fun i => (h2 i).zero_nonneg) j
  have hpeak : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1,
      B j q ≤ (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j :=
    fun j => Fin.cases (fun q hq => by
      simp only [B, Fin.cons_zero]; nlinarith [hq.1, hq.2]) (fun i q hq => by
      simp only [B, Fin.cons_succ]; exact (h2 i).le_peak hq) j
  have hsum := apCurve_le_sum B hBc hB0 hp₀.le
  have hterm : ∀ j, p₀ * sellQuantile (B j) p₀ ≤
      (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j := fun j => by
    have hs := sellQuantile_mem (hBc j) (hB0 j) p₀
    exact hs.2.trans (hpeak j _ hs.1)
  have htot : ∑ j, p₀ * sellQuantile (B j) p₀ ≤ r₀ + ∑ i, r i (a i) := by
    calc ∑ j, p₀ * sellQuantile (B j) p₀
        ≤ ∑ j, (Fin.cons r₀ (fun i => r i (a i)) : Fin (n + 1) → ℝ) j :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = r₀ + ∑ i, r i (a i) := by rw [Fin.sum_univ_succ]; rfl
  have hnull : ∀ i, (x i).2 = r i (a i) := fun i => by
    rw [maximizer_saturated_null h2 hr₀ hmax (hsat i), hsat i]
  simp only [hnull]
  linarith

/-- **An all-saturated maximizer of a near-tight base instance has equal-revenue mass at least
one.** Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `(x i).1 = r i (a i)` for
all `i`, and `∀ ε > 0, ∃ p₀ > 0, 1 - ε ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r) p₀`, we
have `1 ≤ r₀ + ∑ i, (x i).2`. -/
theorem saturated_null_mass_sup (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) (hsat : ∀ i, (x i).1 = r i (a i))
    (hsup : ∀ ε > 0, ∃ p₀ > 0,
      1 - ε ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀) :
    1 ≤ r₀ + ∑ i, (x i).2 := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨p₀, hp₀, h⟩ := hsup (ε / 2) (by linarith)
  have := apCurve_base_le_mass h2 hr₀ hmax hsat hp₀
  linarith

/-- Given `Lemma2Shape (r i) (a i)`, `r₀ ≥ 0`, `IsLexMax r a r₀ x`, `∀ ε > 0, ∃ p₀ > 0, 1 - ε ≤
apCurve (Fin.cons (fun q => r₀ * (1 - q)) r) p₀`, and `r₀ + ∑ i, (x i).2 < 1`, there exists `k :
Fin n` with `(x k).1 < r k (a k)`. -/
theorem exists_unsaturated_sup (h2 : ∀ i, Lemma2Shape (r i) (a i)) (hr₀ : 0 ≤ r₀)
    {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x)
    (hsup : ∀ ε > 0, ∃ p₀ > 0,
      1 - ε ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀)
    (hlt : r₀ + ∑ i, (x i).2 < 1) : ∃ k, (x k).1 < r k (a k) := by
  by_contra hno
  push Not at hno
  have hbox := inBox_of_mem hmax.1
  have hsat : ∀ i, (x i).1 = r i (a i) := fun i => le_antisymm (hbox i).2.2.2 (hno i)
  linarith [saturated_null_mass_sup h2 hr₀ hmax hsat hsup]

/-- `ObligationBetaSup r a r₀` asserts that whenever `∀ ε > 0, ∃ p₀ > 0, 1 - ε ≤ apCurve
(Fin.cons (fun q => r₀ * (1 - q)) r) p₀`, every `x` with `IsLexMax r a r₀ x` and `∑ j, famCurves
r a r₀ x j 0 < 1` admits `β > 1` with `apCurve (famCurves r a r₀ x) β = 1` and `apCurve
(famCurves r a r₀ x) p < 1` for all `p > β`. -/
def ObligationBetaSup (r : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (r₀ : ℝ) : Prop :=
  (∀ ε > 0, ∃ p₀ > 0,
    1 - ε ≤ apCurve (Fin.cons (fun q => r₀ * (1 - q)) r : Fin (n + 1) → ℝ → ℝ) p₀) →
  ∀ x, IsLexMax r a r₀ x → ∑ j, famCurves r a r₀ x j 0 < 1 →
    ∃ β > 1, apCurve (famCurves r a r₀ x) β = 1 ∧ ∀ p > β, apCurve (famCurves r a r₀ x) p < 1

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
