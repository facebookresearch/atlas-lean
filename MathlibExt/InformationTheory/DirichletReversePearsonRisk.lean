/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Reverse Pearson risk under a Dirichlet posterior
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators ENNReal

namespace InformationTheory

private lemma dirichlet_reciprocal_coordinate {m : ℕ}
    (a : Fin (m + 1) → ℝ) (ha : ∀ j, 0 < a j) (i : Fin (m + 1)) :
    let D := dirichletMeasure (fun j => a j + 1)
    Integrable (fun p => (p i)⁻¹) D ∧
      (∫ p, (p i)⁻¹ ∂D) = ((∑ j, a j) + (m : ℝ)) / a i := by
  classical
  intro D
  let e : Fin (m + 1) → ℕ := fun j => if j = i then 1 else 0
  let b : Fin (m + 1) → ℝ := fun j => a j + 1 - (e j : ℝ)
  have hb (j) : 0 < b j := by
    by_cases h : j = i
    · simpa [b, e, h] using ha i
    · dsimp [b, e]
      simp only [ite_eq_right h, Nat.cast_zero, sub_zero]
      linarith [ha j]
  have bi : b i = a i := by simp [b, e]
  have bump : (fun j => b j + (e j : ℝ)) = fun j => a j + 1 := by
    funext j
    exact sub_add_cancel _ _
  have se : (∑ j, (e j : ℝ)) = 1 := by simp [e]
  have sb : (∑ j, b j) = (∑ j, a j) + (m : ℝ) := by
    simp only [b, sum_sub_distrib, sum_add_distrib, se, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have bs : 0 < ∑ j, b j := Finset.sum_pos (fun j _ => hb j) univ_nonempty
  have hp (p : Fin (m + 1) → ℝ) :
      (∏ j, ENNReal.ofReal (p j) ^ e j) = ENNReal.ofReal (p i) := by
    rw [prod_eq_single i (fun j _ hj => by simp [e, hj]) (by simp)]
    simp [e]
  let c := ENNReal.ofReal (multiBeta (fun j => a j + 1) / multiBeta b)
  let _ : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  let _ : IsProbabilityMeasure D :=
    isProbabilityMeasure_dirichletMeasure (fun j => by linarith [ha j])
  have tilt : (dirichletMeasure b).withDensity (fun p => ENNReal.ofReal (p i)) = c • D := by
    simpa only [c, D, bump, hp] using withDensity_prod_pow_dirichletMeasure hb e
  have mass := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) => μ univ) tilt
  have hc : c = ENNReal.ofReal (b i / ∑ j, b j) := by
    change (dirichletMeasure b).withDensity (fun p => ENNReal.ofReal (p i)) univ =
      (c • D) univ at mass
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_apply, smul_eq_mul, measure_univ, mul_one,
      lintegral_dirichletMeasure_apply hb i] at mass
    exact mass.symm
  have cancel :
      (∫ p, (ENNReal.ofReal (p i)).toReal • (p i)⁻¹ ∂dirichletMeasure b) = 1 := by
    calc
      _ = ∫ _p : Fin (m + 1) → ℝ, (1 : ℝ) ∂dirichletMeasure b := by
        apply integral_congr_ae
        filter_upwards [ae_dirichletMeasure b] with p h
        rw [ENNReal.toReal_ofReal (h.1 i).le, smul_eq_mul, mul_inv_cancel₀ (h.1 i).ne']
      _ = _ := by simp
  have h := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) => ∫ p, (p i)⁻¹ ∂μ) tilt
  change (∫ p, (p i)⁻¹ ∂(dirichletMeasure b).withDensity
    (fun p => ENNReal.ofReal (p i))) = ∫ p, (p i)⁻¹ ∂(c • D) at h
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_pi_apply i).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    cancel, integral_smul_measure, smul_eq_mul, hc,
    ENNReal.toReal_ofReal (div_nonneg (hb i).le bs.le)] at h
  have val : (∫ p, (p i)⁻¹ ∂D) = (∑ j, b j) / b i := by
    apply (eq_div_iff (hb i).ne').2
    field_simp [bs.ne'] at h
    simpa only [one_div,mul_comm] using h.symm
  refine ⟨Integrable.of_integral_ne_zero ?_, ?_⟩
  · rw [val]
    exact (div_pos bs (hb i)).ne'
  · simpa only [sb, bi] using val

/-- **Exact posterior risk and unique Bayes report for reverse Pearson loss.**

Let $a_0,\dots,a_m>0$ and let $P$ follow the Dirichlet law $\mathrm{Dir}(a+1)$ on $m+1$
categories, with shapes $a_i+1>1$ (under this law each $P_i>0$ almost surely). For a report
$q\in\mathbb{R}^{m+1}$, its reverse Pearson risk is
$R(q)=\mathbb{E}\bigl[\sum_i (q_i-P_i)^2/P_i\bigr]$. Put $B=\sum_i a_i$ and $u_i=a_i/B$.
Then every $u_i>0$, $\sum_i u_i=1$ and $R(u)=m/B$. Every report $q$ with all $q_i\ge 0$ and
$\sum_i q_i=1$ satisfies $R(q)=R(u)+(B+m)\sum_i(q_i-u_i)^2/a_i$, hence $R(u)\le R(q)$, with
$R(q)=R(u)$ exactly when $q=u$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.6(e,f), (VI.9)–(VI.10), p. 662, asks for the
reciprocal-moment Bayes rule and its specialization to a symmetric Dirichlet prior. The
posterior integral, exact excess and uniqueness for shapes strictly above one are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem dirichlet_reverse_pearson_risk {m : ℕ}
    (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    let B := ∑ i, a i
    let u := fun i => a i / B
    let D := dirichletMeasure (fun i => a i + 1)
    let risk := fun q : Fin (m + 1) → ℝ =>
      ∫ p, ∑ i, (q i - p i) ^ 2 / p i ∂D
    (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧ risk u = (m : ℝ) / B ∧
      ∀ q : Fin (m + 1) → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
        risk q = risk u + (B + m) * (∑ i, (q i - u i) ^ 2 / a i) ∧
        risk u ≤ risk q ∧ (risk q = risk u ↔ q = u) := by
  classical
  intro B u D risk
  let C := B + (m : ℝ)
  have hB : 0 < B := Finset.sum_pos (fun i _ => ha i) univ_nonempty
  have hC : 0 < C := add_pos_of_pos_of_nonneg hB (Nat.cast_nonneg m)
  have hu (i) : 0 < u i := div_pos (ha i) hB
  have su : (∑ i, u i) = 1 := by
    change (∑ i, a i / B) = 1
    rw [← sum_div]
    exact div_self hB.ne'
  let _ : IsProbabilityMeasure D :=
    isProbabilityMeasure_dirichletMeasure (fun i => by linarith [ha i])
  have mom (i : Fin (m + 1)) :
      Integrable (fun p => (p i)⁻¹) D ∧ (∫ p, (p i)⁻¹ ∂D) = C / a i :=
    dirichlet_reciprocal_coordinate a ha i
  have raw (q : Fin (m + 1) → ℝ) (hq : (∑ i, q i) = 1) :
      risk q = (∑ i, q i ^ 2 * (C / a i)) - 1 := by
    have term (i : Fin (m + 1)) :
        Integrable (fun p => q i ^ 2 * (p i)⁻¹) D :=
      (mom i).1.const_mul _
    calc
      _ = ∫ p, ((∑ i, q i ^ 2 * (p i)⁻¹) - 1) ∂D := by
        apply integral_congr_ae
        filter_upwards [ae_dirichletMeasure (fun i => a i + 1)] with p hp
        calc
          _ = ∑ i, (q i ^ 2 * (p i)⁻¹ - 2 * q i + p i) := by
            apply sum_congr rfl
            intro i _
            field_simp [(hp.1 i).ne']; ring
          _ = _ := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, hp.2]
            ring
      _ = _ := by
        rw [integral_sub (integrable_finsetSum univ fun i _ => term i) (integrable_const 1),
          integral_finsetSum univ fun i _ => term i]
        simp_rw [integral_const_mul, fun i => (mom i).2]
        simp
  have formula (q : Fin (m + 1) → ℝ) (hq : (∑ i, q i) = 1) :
      risk q = (m : ℝ) / B + C * (∑ i, (q i - u i) ^ 2 / a i) := by
    have cell (i : Fin (m + 1)) :
        q i ^ 2 * (C / a i) =
          C * ((q i - u i) ^ 2 / a i) + (2 * C / B) * q i - (C / B ^ 2) * a i := by
      dsimp only [u]
      field_simp [hB.ne', (ha i).ne']; ring
    calc
      _ = C * (∑ i, (q i - u i) ^ 2 / a i) + (2 * C / B) * 1 -
            (C / B ^ 2) * B - 1 := by
        rw [raw q hq]
        simp_rw [cell]
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hq, B]
      _ = _ := by
        dsimp only [C]
        field_simp [hB.ne']; ring
  have minrisk : risk u = (m : ℝ) / B := by simpa using formula u su
  refine ⟨hu, su, minrisk, ?_⟩
  intro q _hq0 hq
  have hterm (i : Fin (m + 1)) : 0 ≤ (q i - u i) ^ 2 / a i :=
    div_nonneg (sq_nonneg _) (ha i).le
  have hsum := Finset.sum_nonneg (s := univ) fun i _ => hterm i
  have he : risk q = risk u + C * (∑ i, (q i - u i) ^ 2 / a i) := by
    rw [minrisk]
    exact formula q hq
  refine ⟨he, he.symm ▸ le_add_of_nonneg_right (mul_nonneg hC.le hsum), ?_⟩
  constructor
  · intro eqRisk
    have hz : C * (∑ i, (q i - u i) ^ 2 / a i) = 0 := by
      linarith only [he, eqRisk]
    have hs := (mul_eq_zero.mp hz).resolve_left hC.ne'
    funext i
    have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).1 hs i (mem_univ i)
    by_contra hne
    exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (ha i)).ne' zi
  · rintro rfl
    rfl

end InformationTheory
