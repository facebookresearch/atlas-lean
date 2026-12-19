/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ParasiteLoadPopulation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the parasite load population model

Witnesses for the declarations of `Domains.Biology.Ecology.ParasiteLoadPopulation` with the model
without events (`b = d = 0`), with zero drift, diffusion, jump intensity and reinfection rates,
`κ = δ_{1/2}` and the laws `𝔍 = 𝔓 = δ_1`:

* the model satisfies Assumption EU and the assumptions on the laws, so the hypotheses of the
  statements are satisfiable;
* its generators vanish, so the constant process is a typical cell (`IsLineageProcess`) with the
  mean load `x₀`, and a single immortal founder with independent drivers (`Measure.infinitePi`) is
  a population (`IsPopulation`);
* the founder is born at time `0` with the load `x₀`, the lifetimes are infinite and no other cell
  is ever born.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open Domains.Biology.Ecology.ParasiteLoadPopulation

namespace DomainsTest.Biology.Ecology.ParasiteLoadPopulation

/-- The model without events. -/
noncomputable def quiet : Model where
  b := 0
  d := 0
  κ := Measure.dirac (1 / 2)
  jump := 0
  reservoir := Measure.dirac 1
  lysis := Measure.dirac 1
  g := fun _ => 0
  σ := fun _ => 0
  p := fun _ => 0
  lam := fun _ => 0
  r := fun _ => 0

theorem quiet_κ : quiet.κ = Measure.dirac (1 / 2 : ℝ) := rfl

theorem quiet_reservoir : quiet.reservoir = Measure.dirac (1 : ℝ) := rfl

theorem quiet_lysis : quiet.lysis = Measure.dirac (1 : ℝ) := rfl

/-- The model without events satisfies Assumption EU. -/
example : quiet.Assumptions where
  p_lipschitz R := ⟨0, by simp [quiet]⟩
  p_mono := monotoneOn_const
  p_zero := rfl
  g_cont := continuousOn_const
  g_zero := rfl
  g_modulus n := ⟨0, by simp [quiet]⟩
  σ_holder R := ⟨0, by simp [quiet]⟩
  σ_zero := rfl
  jump_support := by simp [quiet]
  jump_integrable := by simp [quiet]
  r_cont := continuousOn_const
  r_mono := monotoneOn_const
  r_bdd := ⟨0, by simp [quiet]⟩
  r_zero := rfl
  lam_cont := continuousOn_const
  lam_nonneg x _ := le_rfl
  reservoir_prob := ⟨by rw [quiet_reservoir]; infer_instance, by
    rw [quiet_reservoir, Measure.dirac_apply' _ measurableSet_Iio]; simp⟩
  reservoir_mean := by
    rw [quiet_reservoir, lintegral_dirac' _ (by fun_prop)]; simp
  lysis_prob := ⟨by rw [quiet_lysis]; infer_instance, by
    rw [quiet_lysis, Measure.dirac_apply' _ measurableSet_Iio]; simp⟩
  lysis_mean := by
    rw [quiet_lysis, lintegral_dirac' _ (by fun_prop)]; simp
  κ_prob := ⟨by rw [quiet_κ]; infer_instance, by
    rw [quiet_κ, Measure.dirac_apply' _ measurableSet_Ioo.compl]
    norm_num⟩
  κ_symm := by
    have hm : Measurable (fun θ : ℝ => 1 - θ) := measurable_const.sub measurable_id
    have h := Measure.map_dirac' hm (1 / 2 : ℝ)
    rw [quiet_κ, h]
    norm_num
  κ_log := by
    have hm : Measurable (fun θ : ℝ => ENNReal.ofReal (-Real.log θ)) := by fun_prop
    rw [quiet_κ, lintegral_dirac' _ hm]
    simp

theorem quiet_lineageL (m : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ≥0∞) :
    quiet.lineageL m s f x = 0 := by
  simp [Model.lineageL, Model.lineageGenerator, Model.freeGenerator, Model.rExt, quiet]

theorem quiet_dynkin (m : ℝ≥0 → ℝ≥0∞) (f : ℝ → ℝ) (x₀ : ℝ≥0∞) (u : ℝ≥0) (y : Path) :
    dynkin (quiet.lineageL m) f x₀ u y = evalAt f (y u) - evalAt f x₀ := by
  simp [dynkin, quiet_lineageL]

/-- The constant process is a typical cell of the model without events, with the mean load `x₀`. -/
example (x₀ : ℝ≥0∞) :
    IsLineageProcess quiet x₀ (fun _ => x₀) (Measure.dirac ()) (fun _ _ => x₀) where
  martingale :=
    { prob := inferInstance
      measurable := fun _ => measurable_const
      cadlag := fun _ => IsCadlag.const
      start := Filter.Eventually.of_forall fun _ => rfl
      integrable := fun f _ u => by simp [quiet_dynkin]
      martingale := fun f _ s u _ A _ => by simp [quiet_dynkin] }
  mean := fun t => by simp

theorem quiet_freeL (m : ℝ≥0 → ℝ≥0∞) (t₀ s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ≥0∞) :
    quiet.freeL m t₀ s f x = 0 := by
  simp [Model.freeL, Model.freeGenerator, Model.rExt, quiet]

theorem quiet_dynkin_free (m : ℝ≥0 → ℝ≥0∞) (t₀ : ℝ≥0) (f : ℝ → ℝ) (x₀ : ℝ≥0∞) (u : ℝ≥0)
    (y : Path) : dynkin (quiet.freeL m t₀) f x₀ u y = evalAt f (y u) - evalAt f x₀ := by
  simp [dynkin, quiet_freeL]

variable {E Ω : Type*} [MeasurableSpace E] (x₀ : ℝ≥0∞) (D : Drivers E Ω)
  (Φ : ℝ≥0∞ → ℝ≥0 → E → Path)

/-- The founder is born at time `0` with the load `x₀`. -/
example (ω : Ω) : Population.data quiet x₀ D Φ [] ω = (0, x₀) := rfl

/-- Without events the lifetimes are infinite. -/
example (a : Cell) (ω : Ω) : Population.lifetime quiet D a ω = ⊤ := by
  simp [Population.lifetime, quiet]

/-- Without events no daughter is ever born. -/
example (c : Bool) (ω : Ω) : Population.birth quiet x₀ D Φ [c] ω = ⊤ := by
  simp [Population.birth, Population.data, Population.lifetime, quiet]

/-- The drivers of the population of the model without events. -/
noncomputable def drivers : Drivers Unit (Cell → Unit × ℝ × ℝ × ℝ) where
  noise a ω := (ω a).1
  clock a ω := (ω a).2.1
  mark a ω := (ω a).2.2.1
  coin a ω := (ω a).2.2.2

/-- The law of the drivers of one cell. -/
noncomputable def driverLaw : Measure (Unit × ℝ × ℝ × ℝ) :=
  (Measure.dirac ()).prod ((expMeasure 1).prod (quiet.κ.prod (volume.restrict (Icc (0 : ℝ) 1))))

instance : IsProbabilityMeasure driverLaw := by
  unfold driverLaw
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure quiet.κ := by rw [quiet_κ]; infer_instance
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  infer_instance

/-- The model without events has a population: a single immortal founder with the constant load
`x₀`, whose cells carry independent drivers. -/
example (x₀ : ℝ≥0∞) : IsPopulation quiet x₀ drivers (fun x _ _ _ => x)
    (Measure.infinitePi fun _ : Cell => driverLaw) (fun _ => x₀) (Measure.dirac ()) where
  prob := inferInstance
  flow :=
    { measurable := fun t => measurable_fst
      law := fun x t₀ =>
        { prob := inferInstance
          measurable := fun _ => measurable_const
          cadlag := fun _ => IsCadlag.const
          start := Filter.Eventually.of_forall fun _ => rfl
          integrable := fun f _ u => by simp [quiet_dynkin_free]
          martingale := fun f _ s u _ A _ => by simp [quiet_dynkin_free] } }
  law := fun a => ⟨(measurable_pi_apply a).aemeasurable, by
    show (Measure.infinitePi fun _ : Cell => driverLaw).map (fun ω => ω a) = driverLaw
    rw [Measure.infinitePi_map_eval]⟩
  indep := iIndepFun_infinitePi (fun _ : Cell => measurable_id)
  mean := fun t => by
    have hlife : ∀ a ω, Population.lifetime quiet drivers a ω = ⊤ := fun a ω => by
      simp [Population.lifetime, quiet]
    have hchild : ∀ (c : Bool) (a : Cell) ω,
        Population.birth quiet x₀ drivers (fun x _ _ _ => x) (c :: a) ω = ⊤ := fun c a ω => by
      simp [Population.birth, Population.data, hlife]
    have hsum : ∀ ω : Cell → Unit × ℝ × ℝ × ℝ,
        ∑' a : Cell, (open Classical in
          if Population.alive quiet x₀ drivers (fun x _ _ _ => x) t a ω then
            Population.load quiet x₀ drivers (fun x _ _ _ => x) t a ω else 0) = x₀ := by
      intro ω
      rw [tsum_eq_single []]
      · have halive : Population.alive quiet x₀ drivers (fun x _ _ _ => x) t [] ω := by
          refine ⟨?_, ?_⟩
          · simp [Population.birth, Population.data]
          · simp [Population.birth, Population.data, hlife]
        simp [halive, Population.load, Population.path, Population.data]
      · rintro (_ | ⟨c, a⟩) h
        · exact absurd rfl h
        · have : ¬ Population.alive quiet x₀ drivers (fun x _ _ _ => x) t (c :: a) ω := by
            intro ha
            have := ha.1
            rw [hchild] at this
            simp at this
          simp [this]
    rw [lintegral_congr hsum, lintegral_const, measure_univ]
    simp [quiet]

end DomainsTest.Biology.Ecology.ParasiteLoadPopulation
