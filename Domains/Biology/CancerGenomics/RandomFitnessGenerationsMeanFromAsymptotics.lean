/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerations

/-!
# Asymptotics of mutant-generation mean integrals

The `k`-th generation mean satisfies Theorem 4 of Durrett, Foo, Leder, Mayberry and Michor
under the stated positivity, measurability, boundedness and endpoint-continuity hypotheses.
The proof expresses the iterated mean as a power of a common time primitive divided by
`k!`, then applies `tendsto_meanFrom_one`.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (Theorems 2–4 and Eq. (1.1)), Section 3 (proofs of Theorems 2 and 3) and Section 4
  (proof of Theorem 4).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open Domains.Biology.CancerGenomics.RandomFitnessGenerations

namespace Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

private noncomputable def fitnessTransform (b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..b, g x * exp (x * t)

private noncomputable def primitive (b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, fitnessTransform b g s

private theorem density_integrable {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    IntegrableOn g (uIcc 0 b) := by
  rw [uIcc_of_le hb.le]
  refine Integrable.mono' (integrable_const G) hgm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (hg x hx).1]
  exact (hg x hx).2

private theorem fitnessTransform_continuous {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    Continuous (fitnessTransform b g) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  rw [continuous_iff_continuousAt]
  intro t₀
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => G * exp (b * (|t₀| + 1)))
  · exact Eventually.of_forall fun t => (hgm.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith)
      (show t₀ < t₀ + 1 by linarith)] with t ht
    exact Eventually.of_forall fun x hx => by
      rw [uIoc_of_le hb.le] at hx
      obtain ⟨h0, hle⟩ := hg x ⟨hx.1.le, hx.2⟩
      have ht' : t ≤ |t₀| + 1 := by linarith [le_abs_self t₀, ht.2]
      have he : exp (x * t) ≤ exp (b * (|t₀| + 1)) := by
        apply exp_le_exp.mpr
        calc x * t ≤ x * (|t₀| + 1) := mul_le_mul_of_nonneg_left ht' hx.1.le
          _ ≤ b * (|t₀| + 1) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
      exact mul_le_mul hle he (exp_pos _).le hG
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ => by fun_prop

private theorem primitive_continuous {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    Continuous (primitive b g) :=
  intervalIntegral.continuous_primitive
    (fun a c => (fitnessTransform_continuous hb hgm hg).intervalIntegrable a c) 0

private theorem primitive_hasDerivAt {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (t : ℝ) :
    HasDerivAt (primitive b g) (fitnessTransform b g t) t := by
  have hc := fitnessTransform_continuous hb hgm hg
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem fitness_product_integrable {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (q : ℝ × ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => g z.1 * q z) (uIoc 0 b ×ˢ uIoc 0 t) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIcc 0 t) := continuous_const.integrableOn_uIcc
  have hp := (density_integrable hb hgm hg).mul_prod hconst
  have hbase : IntegrableOn (fun z : ℝ × ℝ => g z.1) (uIcc 0 b ×ˢ uIcc 0 t) := by
    simpa only [mul_one, Measure.prod_restrict, ← Measure.volume_eq_prod, IntegrableOn] using hp
  exact (hbase.mul_continuousOn hq.continuousOn (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem primitive_power_integral {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (k : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, fitnessTransform b g s * primitive b g s ^ k) =
      primitive b g t ^ (k + 1) / (k + 1 : ℝ) := by
  have hF := fitnessTransform_continuous hb hgm hg
  have hH := primitive_continuous hb hgm hg
  have hd : ∀ s : ℝ, HasDerivAt (fun r => primitive b g r ^ (k + 1) / (k + 1 : ℝ))
      (fitnessTransform b g s * primitive b g s ^ k) s := by
    intro s
    convert ((primitive_hasDerivAt hb hgm hg s).pow (k + 1)).div_const (k + 1 : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((hF.mul (hH.pow k)).intervalIntegrable 0 t)
  simpa [primitive] using he

private theorem meanFrom_power {b G : ℝ} {g : ℝ → ℝ} (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (u : ℕ → ℝ) (k : ℕ) (l t : ℝ) :
    meanFrom b g u k l t = (∏ j ∈ Finset.range k, u (j + 1)) * exp (l * t) *
      primitive b g t ^ k / (k.factorial : ℝ) := by
  induction k generalizing u l t with
  | zero => simp [meanFrom]
  | succ k ih =>
    have hswap := intervalIntegral_intervalIntegral_swap
      (F := fun x s => g x * (exp (x * (t - s)) * primitive b g (t - s) ^ k))
      (a := 0) (b := b) (c := 0) (d := t)
      (fitness_product_integrable hb hgm hg
        (fun z => exp (z.1 * (t - z.2)) * primitive b g (t - z.2) ^ k)
        (by
          apply Continuous.mul (by fun_prop)
          exact ((primitive_continuous hb hgm hg).comp
            (continuous_const.sub continuous_snd)).pow k) t)
    have hJ : (∫ x in (0 : ℝ)..b, ∫ s in (0 : ℝ)..t,
        g x * (exp (x * (t - s)) * primitive b g (t - s) ^ k)) =
        primitive b g t ^ (k + 1) / (k + 1 : ℝ) := by
      rw [hswap]
      simp_rw [← mul_assoc, intervalIntegral.integral_mul_const]
      change (∫ s in (0 : ℝ)..t,
        fitnessTransform b g (t - s) * primitive b g (t - s) ^ k) = _
      rw [intervalIntegral.integral_comp_sub_left
        (fun r => fitnessTransform b g r * primitive b g r ^ k) t]
      simpa using primitive_power_integral hb hgm hg k t
    have hpoint : ∀ x s : ℝ,
        exp (l * s) * ((∏ j ∈ Finset.range k, u (j + 1 + 1)) *
          exp ((l + x) * (t - s)) * primitive b g (t - s) ^ k / (k.factorial : ℝ)) =
        ((∏ j ∈ Finset.range k, u (j + 1 + 1)) * exp (l * t) / (k.factorial : ℝ)) *
          (exp (x * (t - s)) * primitive b g (t - s) ^ k) := by
      intro x s
      have he : exp (l * s) * exp ((l + x) * (t - s)) =
          exp (l * t) * exp (x * (t - s)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      calc _ = (∏ j ∈ Finset.range k, u (j + 1 + 1)) *
            (exp (l * s) * exp ((l + x) * (t - s))) *
            primitive b g (t - s) ^ k / (k.factorial : ℝ) := by ring
        _ = _ := by rw [he]; ring
    rw [meanFrom]
    simp_rw [ih, hpoint, intervalIntegral.integral_const_mul]
    simp_rw [mul_left_comm (g _) ((∏ j ∈ Finset.range k, u (j + 1 + 1)) *
      exp (l * t) / (k.factorial : ℝ))]
    have hJ' : (∫ x in (0 : ℝ)..b, g x * ∫ s in (0 : ℝ)..t,
        exp (x * (t - s)) * primitive b g (t - s) ^ k) =
        primitive b g t ^ (k + 1) / (k + 1 : ℝ) := by
      simpa only [intervalIntegral.integral_const_mul] using hJ
    rw [intervalIntegral.integral_const_mul, hJ']
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private theorem mutation_product (u : ℕ → ℝ) (k : ℕ) :
    (∏ j ∈ Finset.range k, u (j + 1)) = ∏ j ∈ Finset.Icc 1 k, u j := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add', zero_add,
    Finset.Ico_add_one_right_eq_Icc]

/-- **Asymptotics of the `k`-th generation mean integral (Theorem 4).** Let `k ≥ 1`, `V₀ > 0`,
`λ₀ > 0`, `b > 0`, `u_j > 0` for `1 ≤ j ≤ k`, and let `g` be measurable with `0 ≤ g ≤ G` on
`[0, b]`, continuous at `b` from the left and with `g(b) > 0`. Then the mean integral `V₀ M_k(t)`,
`M_k = meanFrom b g u k λ₀`, satisfies
`V₀ M_k(t) ∼ V₀ u₁ ⋯ u_k g(b)^k e^{(λ₀ + k b) t} / (t^k b^k k!)` as `t → ∞`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 4; proof from Eq. (4.1) in Section 4. -/
public theorem meanFrom_asymptotics {V₀ l₀ b G : ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hV₀ : 0 < V₀) (hl₀ : 0 < l₀) (hb : 0 < b)
    (hu : ∀ j ∈ Finset.Icc 1 k, 0 < u j) (hgm : Measurable g)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (hgc : ContinuousWithinAt g (Iic b) b)
    (hgb : 0 < g b) :
    Tendsto (fun t : ℝ => V₀ * meanFrom b g u k l₀ t /
      (V₀ * (∏ j ∈ Finset.Icc 1 k, u j) * g b ^ k / (t ^ k * b ^ k * k.factorial) *
        exp ((l₀ + k * b) * t))) atTop (𝓝 1)
    := by
  have hbase₀ := tendsto_meanFrom_one (V₀ := 1) (l₀ := 0) (u := fun _ => 1)
    (by norm_num) hb (by norm_num) hgm hg hgc hgb
  have hbase : Tendsto (fun t : ℝ => primitive b g t /
      (g b / (b * t) * exp (b * t))) atTop (𝓝 1) := by
    refine hbase₀.congr fun t => ?_
    rw [meanFrom_power hb hgm hg]
    simp
  have hpow := hbase.pow k
  simp only [one_pow] at hpow
  have hU : (∏ j ∈ Finset.Icc 1 k, u j) ≠ 0 :=
    (Finset.prod_pos hu).ne'
  have hfact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (k : ℝ)] with t htk
  have ht : 0 < t := lt_trans (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)) htk
  have hel : exp (l₀ * t) ≠ 0 :=
    ((zero_lt_one : (0 : ℝ) < 1).trans (one_lt_exp_iff.mpr (mul_pos hl₀ ht))).ne'
  rw [meanFrom_power hb hgm hg, mutation_product]
  have he : exp ((l₀ + k * b) * t) = exp (l₀ * t) * exp (b * t) ^ k := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [he]
  simp only [div_pow, mul_pow]
  field_simp [hV₀.ne', hb.ne', hgb.ne', ht.ne', hU, hfact, hel, exp_ne_zero]

end Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics
