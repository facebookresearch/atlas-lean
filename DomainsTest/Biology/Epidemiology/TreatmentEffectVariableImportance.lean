/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TreatmentEffectVariableImportance
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for treatment-effect variable importance measures

Two consequences of `treatmentEffectVariableImportance` in its general setting: the AIPW
pseudo-outcome has the average treatment effect as its mean, and the unscaled importance
`Θ_s` never exceeds `Var[τ(X)]`, the importance of all covariates. A concrete instance on two
outcomes with a fair-coin treatment, no covariates and a constant individual effect checks that
the hypotheses can all hold: the CATE is identified as the constant effect `1`, its variance is
`0`, so the scaled share is undefined while `Θ_s = 0`.

Source: O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance measures for
heterogeneous causal effects", Biometrics 81(4) (2025), ujaf140, Sections 1 and 2,
https://doi.org/10.1093/biomtc/ujaf140.
-/

namespace DomainsTest.Biology.Epidemiology.TreatmentEffectVariableImportance

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (aipwScore observed)
open WantedExt.Biology.TreatmentEffectVariableImportanceWanted

section General

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {p : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin p → ℝ} {A Y Y₁ Y₀ : Ω → ℝ}
  {pscore : (Fin p → ℝ) → ℝ} {oreg : ℝ → (Fin p → ℝ) → ℝ}

/-- Under the hypotheses of `treatmentEffectVariableImportance`, the mean of the AIPW
pseudo-outcome is the average treatment effect `E[Y₁ - Y₀]`. -/
theorem integral_aipwScore_eq_ate (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ) (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ] μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    ∫ ω, aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) ω ∂μ =
      ∫ ω, (Y₁ ω - Y₀ ω) ∂μ := by
  have h := (treatmentEffectVariableImportance μ X A Y Y₁ Y₀ pscore oreg s hX hA hY hY₁ hY₀
    hAbin hcons hexch₁ hexch₀ hY₁₂ hY₀₂ hpscore hπdef hpos horeg hμdef).2.2.2.2.2.2.2.2.2.2.1
  rw [← integral_condExp hX.comap_le, integral_congr_ae h, cateRV,
    integral_condExp hX.comap_le]
  rfl

/-- Under the hypotheses of `treatmentEffectVariableImportance`, the importance `Θ_s` of
any covariate set is at most `Var[τ(X)]`, which is `Θ_univ`. -/
theorem teVIM_le_teVIM_univ (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ) (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ] μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    teVIM μ Y₁ Y₀ X s ≤ teVIM μ Y₁ Y₀ X Finset.univ := by
  have h := treatmentEffectVariableImportance μ X A Y Y₁ Y₀ pscore oreg s hX hA hY hY₁ hY₀
    hAbin hcons hexch₁ hexch₀ hY₁₂ hY₀₂ hpscore hπdef hpos horeg hμdef
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  linarith [variance_nonneg (cateSubRV μ Y₁ Y₀ X s) μ]

end General

section Instance

/-- A fair coin. -/
noncomputable abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- No covariates. -/
abbrev noCov : Bool → Fin 0 → ℝ := fun _ => 0

/-- Treatment `1` on `true` and `0` on `false`. -/
noncomputable abbrev treat : Bool → ℝ := fun ω => if ω then 1 else 0

/-- The observed outcome: `2` when treated and `1` otherwise. -/
noncomputable abbrev outcome : Bool → ℝ := fun ω => if ω then 2 else 1

/-- The outcome regression: `2` at treatment `1` and `1` otherwise. -/
noncomputable abbrev reg : ℝ → (Fin 0 → ℝ) → ℝ := fun a _ => if a = 1 then 2 else 1

private lemma integral_treat : ∫ ω, treat ω ∂coin = 1 / 2 := by
  rw [integral_bernoulliMeasure]
  norm_num [treat]

/-- With a fair-coin treatment, potential outcomes `2` and `1` and no covariates, every
hypothesis of `treatmentEffectVariableImportance` holds; the CATE is the constant effect `1`,
its variance is `0`, and so the scaled share is `none` while `Θ_s = 0`. -/
theorem constant_effect (s : Finset (Fin 0)) :
    (cateRV coin (fun _ => 2) (fun _ => 1) noCov =ᵐ[coin] fun _ => 1) ∧
    teVIMscaled coin (fun _ => 2) (fun _ => 1) noCov s = none ∧
    teVIM coin (fun _ => 2) (fun _ => 1) noCov s = 0 := by
  have hX : Measurable noCov := measurable_const
  have hA : Measurable treat := measurable_of_countable _
  have hπdef : (fun ω => (fun _ : Fin 0 → ℝ => (1 / 2 : ℝ)) (noCov ω)) =ᵐ[coin]
      coin[treat | MeasurableSpace.comap noCov inferInstance] := by
    rw [show MeasurableSpace.comap noCov inferInstance = ⊥ from MeasurableSpace.comap_const _,
      condExp_bot, integral_treat]
  have hgm : Measurable fun a : ℝ => if a = 1 then (2 : ℝ) else 1 :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hYm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (treat ω, noCov ω))
      inferInstance] outcome := by
    have h : Measurable[MeasurableSpace.comap (fun ω => (treat ω, noCov ω)) inferInstance]
        ((fun a : ℝ => if a = 1 then (2 : ℝ) else 1) ∘ Prod.fst ∘
          fun ω => (treat ω, noCov ω)) :=
      hgm.comp (measurable_fst.comp (comap_measurable _))
    have he : ((fun a : ℝ => if a = 1 then (2 : ℝ) else 1) ∘ Prod.fst ∘
        fun ω => (treat ω, noCov ω)) = outcome := by
      funext ω; cases ω <;> simp [outcome, treat]
    rw [he] at h
    exact h.stronglyMeasurable
  have hμdef : (fun ω => reg (treat ω) (noCov ω)) =ᵐ[coin]
      coin[outcome | MeasurableSpace.comap (fun ω => (treat ω, noCov ω)) inferInstance] := by
    rw [condExp_of_stronglyMeasurable (hA.prodMk hX).comap_le hYm Integrable.of_finite]
    exact Filter.Eventually.of_forall fun ω => by cases ω <;> simp [reg, treat, outcome]
  have h := treatmentEffectVariableImportance coin noCov treat outcome (fun _ => 2) (fun _ => 1)
    (fun _ => 1 / 2) reg s hX hA (measurable_of_countable _) measurable_const measurable_const
    (Filter.Eventually.of_forall fun ω => by cases ω <;> simp [treat])
    (Filter.Eventually.of_forall fun ω => by cases ω <;> simp [observed, outcome, treat])
    (condIndepFun_const_left 2 treat) (condIndepFun_const_left 1 treat)
    (memLp_const 2) (memLp_const 1) measurable_const hπdef
    (Filter.Eventually.of_forall fun _ => by norm_num)
    (fun _ => measurable_const) hμdef
  have hcate : cateRV coin (fun _ => 2) (fun _ => 1) noCov =ᵐ[coin] fun _ => 1 :=
    h.1.mono fun ω hω => by rw [hω]; norm_num [reg]
  have hvar : Var[cateRV coin (fun _ => 2) (fun _ => 1) noCov; coin] = 0 := by
    rw [variance_congr hcate, variance_eq_integral aemeasurable_const]
    simp
  exact ⟨hcate, h.2.2.2.2.2.2.2.2.2.1 hvar⟩

end Instance

end DomainsTest.Biology.Epidemiology.TreatmentEffectVariableImportance
