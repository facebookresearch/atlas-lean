/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPathSplit
public import MathlibExt.Probability.Process.PoissonPadWindow

/-! # Concatenating independent Poisson count paths at a fixed reading -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace ProbabilityTheory.PoissonProcess

/-- Keep the first count path through the cut, then append the counts of the second path. -/
noncomputable def appendCount (s : ℝ≥0) (p : (ℝ≥0 → ℕ) × (ℝ≥0 → ℕ)) (t : ℝ≥0) : ℕ :=
  if t ≤ s then p.1 t else p.1 s + p.2 (t - s)

lemma appendCount_eq_cap_add {w v : ℝ≥0 → ℕ} (s : ℝ≥0) (hv : v 0 = 0) (t : ℝ≥0) :
    appendCount s (w, v) t = w (min s t) + v (t - s) := by
  by_cases h : t ≤ s
  · simp only [appendCount, ite_eq_left h, min_eq_right h, tsub_eq_zero_of_le h, hv, add_zero]
  · simp only [appendCount, ite_eq_right h, min_eq_left (le_of_not_ge h)]

lemma monotone_appendCount {w v : ℝ≥0 → ℕ} (s : ℝ≥0) (hw : Monotone w) (hv : Monotone v)
    (h0 : v 0 = 0) : Monotone (appendCount s (w, v)) := by
  intro t u htu
  simp only [appendCount_eq_cap_add s h0]
  exact add_le_add (hw (min_le_min_left _ htu)) (hv (tsub_le_tsub_right htu _))

lemma rightContinuous_appendCount {w v : ℝ≥0 → ℕ} (s : ℝ≥0)
    (hw : IsRightContinuous w) (hv : IsRightContinuous v) (h0 : v 0 = 0) :
    IsRightContinuous (appendCount s (w, v)) := by
  have he : appendCount s (w, v) = fun t ↦ w (min s t) + v (t - s) :=
    funext (appendCount_eq_cap_add s h0)
  rw [he]
  exact (rightContinuous_cap hw s).continuous_comp₂
    (rightContinuous_comp_monotone hv (fun _ _ h ↦ tsub_le_tsub_right h _)
      (continuous_id.sub continuous_const)) continuous_add

lemma appendCount_zero {w v : ℝ≥0 → ℕ} (s : ℝ≥0) (hw : w 0 = 0) :
    appendCount s (w, v) 0 = 0 := by
  simp [appendCount, hw]

lemma measurable_appendCount (s : ℝ≥0) : Measurable (appendCount s) := by
  apply Measurable.of_eval
  intro t
  by_cases h : t ≤ s
  · have he : (fun p : (ℝ≥0 → ℕ) × (ℝ≥0 → ℕ) ↦ appendCount s p t) =
        fun p ↦ p.1 t := by funext p; exact ite_eq_left h
    rw [he]
    exact (measurable_pi_apply t).comp measurable_fst
  · have h₁ : Measurable (fun p : (ℝ≥0 → ℕ) × (ℝ≥0 → ℕ) ↦ p.1 s) :=
      (measurable_pi_apply s).comp measurable_fst
    have h₂ : Measurable (fun p : (ℝ≥0 → ℕ) × (ℝ≥0 → ℕ) ↦ p.2 (t - s)) :=
      (measurable_pi_apply (t - s)).comp measurable_snd
    have he : (fun p : (ℝ≥0 → ℕ) × (ℝ≥0 → ℕ) ↦ appendCount s p t) =
        fun p ↦ p.1 s + p.2 (t - s) := by funext p; exact ite_eq_right h
    rw [he]
    exact h₁.add h₂

/-- **Concatenation preserves the Poisson count-path law.** Keep one Poisson count path up to
an operational cut and append an independent Poisson path of the same rate after the cut.
The result has the law of the original full count path in the evaluation σ-algebra.

Source: derived here from the independence of the stopped prefix and shifted future. -/
theorem hasLaw_appendCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hM : IsPoissonProcess M r P)
    (hn : ∀ t, Measurable (N t)) (hm : ∀ t, Measurable (M t))
    (hI : IndepFun (fun ω t ↦ N t ω) (fun ω t ↦ M t ω) P) (s : ℝ≥0) :
    HasLaw (fun ω ↦ appendCount s ((fun t ↦ N t ω), (fun t ↦ M t ω)))
      (P.map fun ω t ↦ N t ω) P := by
  let A (ω : Ω) (t : ℝ≥0) := N (min s t) ω
  let B (ω : Ω) (t : ℝ≥0) := N (s + t) ω - N s ω
  let C (ω : Ω) (t : ℝ≥0) := M t ω
  have hA : Measurable A := Measurable.of_eval fun t ↦ hn (min s t)
  have hC : Measurable C := Measurable.of_eval hm
  have hB : IdentDistrib C B P P := hM.identDistrib_count_path (hN.shift s) hm
    (fun t ↦ (hn (s + t)).sub (hn s))
  have hAC : IndepFun A C P := hI.comp
    (Measurable.of_eval fun t ↦ measurable_pi_apply (min s t)) measurable_id
  have hAB : IndepFun A B P := hN.indep_before_after hn s
  have hAlaw : HasLaw A (P.map A) P := hasLaw_map hA.aemeasurable
  have hClaw : HasLaw C (P.map C) P := hasLaw_map hC.aemeasurable
  have hBlaw : HasLaw B (P.map C) P := hB.hasLaw hClaw
  have hpair := (hAC.hasLaw_prod hAlaw hClaw).identDistrib (hAB.hasLaw_prod hAlaw hBlaw)
  have hApp := hpair.comp (measurable_appendCount s)
  have hCe : (fun ω ↦ appendCount s ((fun t ↦ N t ω), C ω)) =
      fun ω ↦ appendCount s (A ω, C ω) := by
    funext ω t
    by_cases h : t ≤ s <;> simp [appendCount, h, A]
  have hBe : (fun ω ↦ appendCount s (A ω, B ω)) =ᵐ[P] fun ω t ↦ N t ω := by
    filter_upwards [hN.ae_monotone] with ω hmono
    funext t
    by_cases h : t ≤ s
    · simp only [appendCount, ite_eq_left h, A, min_eq_right h]
    · simp only [appendCount, ite_eq_right h, A, B, min_self,
        add_tsub_cancel_of_le (le_of_not_ge h), Nat.add_sub_of_le (hmono (le_of_not_ge h))]
  rw [hCe]
  exact (hApp.trans (IdentDistrib.of_ae_eq hApp.aemeasurable_snd hBe)).symm.hasLaw
    (hasLaw_map (Measurable.of_eval hn).aemeasurable)

lemma appendCount_at_common_and_larger (w v : ℝ≥0 → ℕ) {a b : ℝ≥0} (hab : a ≤ b) :
    appendCount a (w, v) a = w a ∧
      appendCount a (w, v) b = w a + (if a = b then 0 else v (b - a)) := by
  constructor
  · simp [appendCount]
  · rcases hab.eq_or_lt with rfl | h
    · simp [appendCount]
    · simp [appendCount, h.ne, h.not_ge]

lemma appendCount_at_larger (w v : ℝ≥0 → ℕ) (hv : v 0 = 0) {a b : ℝ≥0} (hab : a ≤ b) :
    appendCount a (w, v) b = w a + v (b - a) := by
  rw [(appendCount_at_common_and_larger w v hab).2]
  by_cases h : a = b <;> simp [h, hv]

end ProbabilityTheory.PoissonProcess
