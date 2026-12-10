/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSampling
public import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-! # The posterior at an adaptively sampled Bernoulli history -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k t : ℕ}

/-- **Bernoulli reward environment.** At a parameter vector $q$, arm $i$ has real reward $1$
with probability $q_i$ clipped to $[0,1]$, and reward $0$ otherwise.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2 (parameters in the unit interval). -/
noncomputable def bernoulliEnvironment (q : Fin k → ℝ) : StochasticBandit k where
  law i := ((Bayesian.binomialKernel 1) (q i)).map Nat.cast
  isProbabilityMeasure_law _ := (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).2 inferInstance

private theorem compProd_atom {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] (x : X) (y : Y) :
    (μ ⊗ₘ κ) {(x, y)} = μ {x} * κ x {y} := by
  rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton, mul_comm]

private theorem history_atom_snoc (ν : StochasticBandit k) (π : Policy k) (h : History k t)
    (a : Fin k) (r : ℝ) :
    canonicalLaw ν π (t + 1) {Fin.snoc h (a, r)} =
      canonicalLaw ν π t {h} * π.kernel t h {a} * ν.law a {r} := by
  rw [canonicalLaw_succ, Measure.map_apply (History.measurable_snoc t) (measurableSet_singleton _)]
  have he : (fun p : (History k t × Fin k) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History k (t + 1))) ⁻¹'
      {(Fin.snoc h (a, r) : History k (t + 1))} = {((h, a), r)} := by
    ext ⟨⟨g, b⟩, x⟩
    simp [Fin.snoc_inj, and_assoc]
  rw [he, compProd_atom, compProd_atom, StochasticBandit.rewardKernel_apply]

private theorem reward_atom (q : Fin k → ℝ) (a : Fin k) (b : ℕ) :
    (bernoulliEnvironment q).law a {(b : ℝ)} = Bayesian.binomialKernel 1 (q a) {b} := by
  change (Bayesian.binomialKernel 1 (q a)).map Nat.cast {(b : ℝ)} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext n
  simp

private theorem measurable_history_atom (π : Policy k) {t : ℕ} (h : History k t) :
    Measurable fun q ↦ canonicalLaw (bernoulliEnvironment q) π t {h} := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    obtain ⟨g, ⟨a, r⟩, rfl⟩ := Fin.snocCases (motive := fun h : History k (t + 1) ↦
      ∃ g v, Fin.snoc g v = h) (fun g v ↦ ⟨g, v, rfl⟩) h
    simp_rw [history_atom_snoc]
    apply ((ih g).mul measurable_const).mul
    change Measurable fun q : Fin k → ℝ ↦ ((Bayesian.binomialKernel 1 (q a)).map Nat.cast) {r}
    simp_rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    exact ((Bayesian.binomialKernel 1).measurable_coe
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)) (measurableSet_singleton r))).comp
        (measurable_pi_apply a)

private theorem successCount_snoc (h : History k t) (a i : Fin k) (r : ℝ) :
    successCount i (Fin.snoc h (a, r) : History k (t + 1)) =
      successCount i h + if a = i ∧ r = 1 then 1 else 0 := by
  simp only [successCount, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private noncomputable abbrev aa (h : History k t) (i : Fin k) : ℝ := 1 + successCount i h
private noncomputable abbrev bb (h : History k t) (i : Fin k) : ℝ :=
  1 + (pullCount i h - successCount i h : ℕ)

private theorem draw_update (h : History k t) (a : Fin k) (b : ℕ) (hb : b ≤ 1) :
    ∃ c : ℝ≥0∞, (thompsonDraw h).withDensity (fun q ↦ Bayesian.binomialKernel 1 (q a) {b}) =
      c • thompsonDraw (Fin.snoc h (a, (b : ℝ)) : History k (t + 1)) := by
  classical
  let h' : History k (t + 1) := Fin.snoc h (a, (b : ℝ))
  let μ (i : Fin k) := betaMeasure (aa h i) (bb h i)
  let ν (i : Fin k) := betaMeasure (aa h' i) (bb h' i)
  let g (i : Fin k) (x : ℝ) : ℝ≥0∞ := if i = a then Bayesian.binomialKernel 1 x {b} else 1
  let c := ENNReal.ofReal ((1 : ℕ).choose b *
    (beta (aa h a + b) (bb h a + (1 - b : ℕ)) / beta (aa h a) (bb h a)))
  have hg (i : Fin k) : Measurable (g i) := by
    by_cases hi : i = a <;> simp only [g, hi, ↓reduceIte]
    · exact (Bayesian.binomialKernel 1).measurable_coe (measurableSet_singleton _)
    · exact measurable_const
  let (i : Fin k) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let (i : Fin k) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let (i : Fin k) : SigmaFinite ((μ i).withDensity (g i)) :=
    SigmaFinite.withDensity_of_ne_top' fun x ↦ by by_cases hi : i = a <;> simp [g, hi]
  have hi_a : aa h' a = aa h a + b ∧ bb h' a = bb h a + (1 - b : ℕ) := by
    have hl := successCount_le_pullCount a h
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · have hn : pullCount a h + 1 - successCount a h = (pullCount a h - successCount a h) + 1 := by
        omega
      simp [aa, bb, h', pullCount_snoc, successCount_snoc, hn, add_assoc]
    · simp [aa, bb, h', pullCount_snoc, successCount_snoc, add_assoc]
  have he (i : Fin k) : (μ i).withDensity (g i) = (if i = a then c else 1) • ν i := by
    by_cases hi : i = a
    · subst i
      simp only [g, ite_true, hi_a.1, hi_a.2, ν, μ]
      exact Bayesian.withDensity_binomialKernel (by positivity) (by positivity) 1 b
    · have hne := Ne.symm hi
      simp [μ, ν, g, hi, hne, aa, bb, h', pullCount_snoc, successCount_snoc]
  refine ⟨c, ?_⟩
  change (Measure.pi μ).withDensity _ = c • Measure.pi ν
  have hprod (q : Fin k → ℝ) : (∏ i, g i (q i)) = Bayesian.binomialKernel 1 (q a) {b} := by
    simp [g]
  simp_rw [← hprod]
  rw [← Measure.pi_withDensity hg]
  apply Measure.pi_eq
  intro s _
  simp_rw [he, smul_apply, smul_eq_mul]
  rw [Measure.pi_pi, Finset.prod_mul_distrib]
  simp

/-- **Bernoulli parameter posterior after an adaptive history.** Fix independent
$\mathrm{Beta}(1,1)$ priors for the parameters of finitely many Bernoulli arms, and any common
history-dependent policy. For a binary history $h$ with positive prior predictive mass, the
prior weighted by its canonical likelihood and divided by its evidence is the product of the
$\mathrm{Beta}(1+s_i,1+f_i)$ laws, where $s_i,f_i$ are its per-arm success and failure counts.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
corrected author copy, §1.2 (Bernoulli likelihood and Beta updates; the source does not state
the normalization identity for every common adaptive policy). -/
theorem bernoulli_history_posterior (π : Policy k) (h : History k t)
    (hb : ∀ s, (h s).2 = 0 ∨ (h s).2 = 1) :
    let prior := Measure.pi (fun _ : Fin k ↦ betaMeasure 1 1)
    let likelihood := fun q ↦ canonicalLaw (bernoulliEnvironment q) π t {h}
    let evidence := ∫⁻ q, likelihood q ∂prior
    evidence ≠ 0 → evidence⁻¹ • prior.withDensity likelihood = thompsonDraw h := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  let prior := Measure.pi (fun _ : Fin k ↦ betaMeasure 1 1)
  have factor {m : ℕ} (g : History k m) (hg : ∀ s, (g s).2 = 0 ∨ (g s).2 = 1) :
      ∃ c : ℝ≥0∞, prior.withDensity (fun q ↦ canonicalLaw (bernoulliEnvironment q) π m {g}) =
        c • thompsonDraw g := by
    induction m with
    | zero =>
      refine ⟨1, ?_⟩
      have he : (default : History k 0) = g := Subsingleton.elim _ _
      simp [canonicalLaw_zero, he, thompsonDraw, successCount, pullCount, prior]
    | succ m ih =>
      obtain ⟨u, ⟨a, r⟩, rfl⟩ := Fin.snocCases (motive := fun g : History k (m + 1) ↦
        ∃ u v, Fin.snoc u v = g) (fun u v ↦ ⟨u, v, rfl⟩) g
      obtain ⟨c, hc⟩ := ih u fun s ↦ by simpa using hg s.castSucc
      have hr : r = 0 ∨ r = 1 := by simpa using hg (Fin.last m)
      obtain ⟨b, hb, rfl⟩ : ∃ b : ℕ, b ≤ 1 ∧ (b : ℝ) = r :=
        hr.elim (fun e ↦ ⟨0, by decide, by simpa using e.symm⟩)
          (fun e ↦ ⟨1, le_rfl, by simpa using e.symm⟩)
      obtain ⟨d, hd⟩ := draw_update u a b hb
      let L := fun q ↦ canonicalLaw (bernoulliEnvironment q) π m {u}
      let R := fun q : Fin k → ℝ ↦ Bayesian.binomialKernel 1 (q a) {b}
      let p := π.kernel m u {a}
      have hR : Measurable R := ((Bayesian.binomialKernel 1).measurable_coe
        (measurableSet_singleton b)).comp (measurable_pi_apply a)
      have he : (fun q ↦ canonicalLaw (bernoulliEnvironment q) π (m + 1)
          {Fin.snoc u (a, (b : ℝ))}) = p • (L * R) := by
        funext q
        rw [history_atom_snoc, reward_atom]
        change L q * p * R q = p * (L q * R q)
        ac_rfl
      refine ⟨p * (c * d), ?_⟩
      rw [he, withDensity_smul _ ((measurable_history_atom π u).mul hR),
        withDensity_mul _ (measurable_history_atom π u) hR, hc, withDensity_smul_measure, hd,
        smul_smul, smul_smul, mul_assoc]
  dsimp only
  intro hpos
  obtain ⟨c, hc⟩ := factor h hb
  have hm := congrArg (fun μ : Measure (Fin k → ℝ) ↦ μ Set.univ) hc
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    smul_eq_mul, measure_univ, mul_one] at hm
  change (∫⁻ q, canonicalLaw (bernoulliEnvironment q) π t {h} ∂prior)⁻¹ •
    prior.withDensity _ = _
  have hfin : c ≠ ⊤ := by
    rw [← hm]
    apply ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
    simpa using lintegral_mono (μ := prior) (g := fun _ ↦ 1)
      (fun q ↦ prob_le_one (μ := canonicalLaw (bernoulliEnvironment q) π t))
  rw [hc, hm, smul_smul, ENNReal.inv_mul_cancel (hm ▸ hpos) hfin, one_smul]

end Cslib.MachineLearning.Bandit
