/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.CahnHilliardTumorGrowth

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for Cahn–Hilliard tumor-growth balances

Concrete solutions on the unit interval check forced mass and energy growth, unforced
balance with vanishing mobility, strictly dissipative unforced evolution, and cancellation
of source work against nonzero advection.

Sources: M. Fritz, "Tumor evolution models of phase-field type with nonlocal effects and
angiogenesis", Bull. Math. Biol. 85 (2023), 44, Section 2.1, Equations 2.1–2.2,
https://doi.org/10.1007/s11538-023-01151-6; J. W. Cahn and J. E. Hilliard, "Free energy of a
nonuniform system. I. Interfacial free energy", J. Chem. Phys. 28 (1958), 258–267,
https://doi.org/10.1063/1.1744102.
-/

@[expose] public section

open Set MeasureTheory
open MathlibExt.Probability.FokkerPlanck (grad divergence)
open WantedExt.Biology.CahnHilliardTumorGrowthWanted

namespace DomainsTest.Biology.Ecology.CahnHilliardTumorGrowth

private lemma unit_domain_frontier :
    frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} =
      {x | x 0 = 0 ∨ x 0 = 1} := by
  have h := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_frontier (Ioo (0 : ℝ) 1)
  rw [frontier_Ioo (by norm_num : (0 : ℝ) < 1)] at h
  change (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' {0, 1} =
    frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at h
  rw [← h]
  ext x
  simp

private lemma unit_domain_smooth :
    SmoothDomain {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) := by
  refine ⟨isOpen_Ioo.preimage (continuous_apply 0), ?_, ?_, ?_, ?_⟩
  · have hb : Bornology.IsBounded (univ.pi (fun _ : Fin 1 => Icc (0 : ℝ) 1)) :=
      (isCompact_univ_pi (fun _ : Fin 1 => isCompact_Icc)).isBounded
    apply hb.subset
    intro x hx
    simp only [mem_pi, mem_univ, forall_const]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi] using ⟨hx.1.le, hx.2.le⟩
  · change IsConnected ((Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' Ioo (0 : ℝ) 1)
    exact (Homeomorph.isConnected_preimage _).2 (isConnected_Ioo (by norm_num))
  · rw [unit_domain_frontier]
    have heq : {x : Fin 1 → ℝ | x 0 = 0 ∨ x 0 = 1} =
        {(fun _ => (0 : ℝ)), (fun _ => (1 : ℝ))} := by
      ext x
      simp [funext_iff, Fin.forall_fin_one]
    rw [heq]
    exact ((finite_singleton (fun _ : Fin 1 => (1 : ℝ))).insert
      (fun _ => (0 : ℝ))).measure_zero volume
  · intro x hx
    rw [unit_domain_frontier] at hx
    rcases hx with hx | hx
    · refine ⟨{y : Fin 1 → ℝ | y 0 < 1}, (fun y => -y 0),
        isOpen_Iio.preimage (continuous_apply 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change x 0 < 1
        rw [hx]
        norm_num
      · exact (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).neg.contDiffOn
      · simp [hx]
      · intro y hy
        change (0 < y 0 ∧ y 0 < 1) ↔ -y 0 < 0
        constructor
        · intro h
          linarith [h.1]
        · intro h
          exact ⟨by linarith, hy⟩
      · have hg : grad (fun y : Fin 1 → ℝ => -y 0) x = fun _ => -1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_neg, fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        intro h
        have := congrFun h 0
        norm_num at this
      · have hg : grad (fun y : Fin 1 → ℝ => -y 0) x = fun _ => -1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_neg, fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        ext i
        simp [hx]
    · refine ⟨{y : Fin 1 → ℝ | 0 < y 0}, (fun y => y 0 - 1),
        isOpen_Ioi.preimage (continuous_apply 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change 0 < x 0
        rw [hx]
        norm_num
      · exact ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).sub contDiff_const).contDiffOn
      · simp [hx]
      · intro y hy
        change (0 < y 0 ∧ y 0 < 1) ↔ y 0 - 1 < 0
        constructor
        · intro h
          linarith [h.2]
        · intro h
          exact ⟨hy, by linarith⟩
      · have hg : grad (fun y : Fin 1 → ℝ => y 0 - 1) x = fun _ => 1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_sub (𝕜 := ℝ) (f := fun y : Fin 1 → ℝ => y 0)
              (g := fun _ => (1 : ℝ)) (differentiableAt_apply 0 x) (differentiableAt_const (1 : ℝ)),
            fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        intro h
        have := congrFun h 0
        norm_num at this
      · have hg : grad (fun y : Fin 1 → ℝ => y 0 - 1) x = fun _ => 1 := by
          ext i
          have hi : i = 0 := Subsingleton.elim _ _
          simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv, hi,
            fderiv_fun_sub (𝕜 := ℝ) (f := fun y : Fin 1 → ℝ => y 0)
              (g := fun _ => (1 : ℝ)) (differentiableAt_apply 0 x) (differentiableAt_const (1 : ℝ)),
            fderiv_apply (𝕜 := ℝ) (Φ := fun y : Fin 1 → ℝ => y)
              (x := x) differentiableAt_id (0 : Fin 1)]
        rw [hg]
        ext i
        simp [hx]

private lemma unit_domain_closure :
    closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} =
      {x | x 0 ∈ Icc (0 : ℝ) 1} := by
  have h := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_closure (Ioo (0 : ℝ) 1)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h
  change {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} =
    closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at h
  exact h.symm

private lemma unit_domain_divergence :
    NoFluxDivergenceTheorem {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) := by
  intro F hF _hint hnormal
  have hclose (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (fun _ : Fin 1 => r) ∈ closure {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} := by
    rwa [unit_domain_closure]
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => F (fun _ : Fin 1 => r) 0)
        (divergence F (fun _ : Fin 1 => r)) r := by
    have hc := (contDiffAt_pi.1 (hF _ (hclose r hr))) (0 : Fin 1)
    have hline : HasDerivAt (fun r : ℝ => fun _ : Fin 1 => r) (Pi.single 0 1) r := by
      convert hasDerivAt_single (0 : Fin 1) r using 1
      ext s i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    simpa only [divergence, MathlibExt.Probability.FokkerPlanck.pderiv,
      Fin.sum_univ_one, Function.comp_def] using
      (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hline
  have hcont : ContinuousOn (fun r => divergence F (fun _ : Fin 1 => r)) (Icc (0 : ℝ) 1) := by
    intro r hr
    have hc := (contDiffAt_pi.1 (hF _ (hclose r hr))) (0 : Fin 1)
    have hcl := (hc.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (Pi.single (0 : Fin 1) (1 : ℝ))))
    simpa only [divergence, MathlibExt.Probability.FokkerPlanck.pderiv,
      Fin.sum_univ_one, Function.comp_def, id_eq] using
      (hcl.comp ((continuous_pi (fun _ : Fin 1 => continuous_id)).continuousAt))
        |>.continuousWithinAt
  have hi : IntervalIntegrable (fun r => divergence F (fun _ : Fin 1 => r)) volume 0 1 :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr)) hi
  have hleft : F (fun _ : Fin 1 => (0 : ℝ)) 0 = 0 := by
    have h := hnormal (fun _ => 0) (by rw [unit_domain_frontier]; exact Or.inl rfl)
    simpa using h
  have hright : F (fun _ : Fin 1 => (1 : ℝ)) 0 = 0 := by
    have h := hnormal (fun _ => 1) (by rw [unit_domain_frontier]; exact Or.inr rfl)
    simpa using h
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hpres : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))
  have he (r : ℝ) : e.symm r = fun _ => r := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hchange := hpres.setIntegral_preimage_emb e.symm.measurableEmbedding
    (divergence F) {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
  have heq : (∫ r in Ioo (0 : ℝ) 1, divergence F (fun _ : Fin 1 => r)) =
      ∫ x in {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}, divergence F x := by
    simpa only [he, preimage_ofPred_eq, Ioo, mem_ofPred_eq] using hchange
  rw [← heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hftc, hleft, hright]
  simp

private noncomputable def quartic : ℝ → ℝ := fun r => r ^ 2 * (1 - r) ^ 2 / 4

private lemma quartic_conditions :
    (∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 quartic r) ∧
      IsMinOn quartic univ 0 ∧ IsMinOn quartic univ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    change ContDiffAt ℝ 2 (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / 4) r
    fun_prop
  · intro r hr
    change quartic 0 ≤ quartic r
    norm_num [quartic]
    positivity
  · intro r hr
    change quartic 1 ≤ quartic r
    norm_num [quartic]
    positivity

private lemma stationary_half_solution {Ω : Set (Fin 1 → ℝ)}
    {ν : (Fin 1 → ℝ) → Fin 1 → ℝ} (hΩ : SmoothDomain Ω ν) :
    IsNoFluxSolutionOn Ω ν (Ioo 0 1) quartic (fun _ => 0) 1
      (fun _ _ => 1 / 2) 0 0 0 := by
  have hfinite : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2
      (lt_of_le_of_lt (measure_mono subset_closure)
        hΩ.2.1.isCompact_closure.measure_lt_top).ne
  have hderiv : deriv quartic (1 / 2) = 0 := by
    have hd := (((hasDerivAt_id (1 / 2 : ℝ)).pow 2).mul
      (((hasDerivAt_const (1 / 2 : ℝ) 1).sub (hasDerivAt_id (1 / 2))).pow 2)).div_const 4
    have h : HasDerivAt quartic 0 (1 / 2) := by
      convert hd using 1
      · ext r
        rfl
      · norm_num
    exact h.deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
  · intro t ht x hx
    norm_num
  · intro t ht x hx
    simp [conservativeFlux, diffusiveFlux, divergence,
      MathlibExt.Probability.FokkerPlanck.pderiv]
  · intro t ht x hx
    change 0 = deriv quartic (1 / 2) - 1 ^ 2 *
      divergence (grad (fun _ : Fin 1 → ℝ => (1 / 2 : ℝ))) x
    rw [hderiv]
    simp [divergence, grad, MathlibExt.Probability.FokkerPlanck.pderiv]
  · intro t ht x hx
    simp [grad, MathlibExt.Probability.FokkerPlanck.pderiv]
  · intro t ht
    have he : energyDensity quartic 1 (fun (_ : ℝ) (_ : Fin 1 → ℝ) => (1 / 2 : ℝ)) t =
        fun _ => (1 / 64 : ℝ) := by
      funext x
      norm_num [energyDensity, quartic, grad, MathlibExt.Probability.FokkerPlanck.pderiv]
    have hd : dissipationDensity (fun _ => 0) (fun (_ : ℝ) (_ : Fin 1 → ℝ) => (1 / 2 : ℝ)) 0 t =
        fun _ => (0 : ℝ) := by
      funext x
      simp [dissipationDensity]
    rw [he, hd]
    refine ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _,
      ?_, ?_⟩ <;> simp

private noncomputable def cosinePhase (x : Fin 1 → ℝ) : ℝ :=
  1 / 2 + 1 / 4 * Real.cos (Real.pi * x 0)

private noncomputable def cosineChemical (x : Fin 1 → ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * Real.cos (Real.pi * x 0)

private noncomputable def sineVelocity (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => Real.sin (Real.pi * x 0)

private lemma cosine_gradient (x : Fin 1 → ℝ) :
    grad cosinePhase x = fun _ => -Real.pi / 4 * Real.sin (Real.pi * x 0) := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul Real.pi).cos).const_mul (1 / 4))
    |>.const_add (1 / 2)
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  change fderiv ℝ (fun y : Fin 1 → ℝ => 1 / 2 + 1 / 4 * Real.cos (Real.pi * y 0)) x
    (Pi.single i 1) = _
  rw [h.fderiv]
  simp [hi, smul_eq_mul]; ring

private lemma cosine_laplacian (x : Fin 1 → ℝ) :
    divergence (grad cosinePhase) x = -Real.pi ^ 2 / 4 * Real.cos (Real.pi * x 0) := by
  have hg : grad cosinePhase = fun y _ => -Real.pi / 4 * Real.sin (Real.pi * y 0) :=
    funext cosine_gradient
  rw [hg]
  simp only [divergence, Fin.sum_univ_one, MathlibExt.Probability.FokkerPlanck.pderiv]
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul Real.pi).sin).const_mul
    (-Real.pi / 4)
  rw [h.fderiv]
  simp [smul_eq_mul]; ring

private lemma advective_solution
    (hΩ : SmoothDomain {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1)) :
    IsNoFluxSolutionOn {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) (Ioo 0 1) (fun _ => 0) (fun _ => 0) 1
      (fun _ => cosinePhase) (fun _ => cosineChemical)
      (fun _ => divergence (fun x => cosinePhase x • sineVelocity x))
      (fun _ => sineVelocity) := by
  have hφ : ContDiff ℝ 2 cosinePhase := by
    change ContDiff ℝ 2 (fun x : Fin 1 → ℝ => 1 / 2 + 1 / 4 * Real.cos (Real.pi * x 0))
    fun_prop
  have hμ : ContDiff ℝ 2 cosineChemical := by
    change ContDiff ℝ 2 (fun x : Fin 1 → ℝ => Real.pi ^ 2 / 4 * Real.cos (Real.pi * x 0))
    fun_prop
  have hv : ContDiff ℝ 1 sineVelocity := by
    change ContDiff ℝ 1 (fun x : Fin 1 → ℝ => fun _ : Fin 1 => Real.sin (Real.pi * x 0))
    fun_prop
  have hF : ContDiff ℝ 1 (fun x => cosinePhase x • sineVelocity x) :=
    (hφ.of_le (by norm_num)).smul hv
  have hS : Continuous (divergence (fun x => cosinePhase x • sineVelocity x)) := by
    have heq : divergence (fun x => cosinePhase x • sineVelocity x) =
        fun x => fderiv ℝ (fun y => (cosinePhase y • sineVelocity y) 0) x (Pi.single 0 1) := by
      funext x
      simp [divergence, MathlibExt.Probability.FokkerPlanck.pderiv]
    rw [heq]
    exact ((contDiff_pi.1 hF) 0).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hint (f : (Fin 1 → ℝ) → ℝ) (hf : Continuous f) :
      IntegrableOn f {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} :=
    (hf.continuousOn.integrableOn_compact hΩ.2.1.isCompact_closure).mono_set subset_closure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact ⟨hφ.comp contDiff_snd |>.contDiffAt, hμ.comp contDiff_snd |>.contDiffAt,
      hv.comp contDiff_snd |>.contDiffAt⟩
  · intro t ht x hx
    dsimp [cosinePhase]
    constructor <;> linarith [Real.neg_one_le_cos (Real.pi * x 0),
      Real.cos_le_one (Real.pi * x 0)]
  · intro t ht x hx
    have heq : conservativeFlux (fun _ => 0) (fun _ => cosinePhase)
        (fun _ => cosineChemical) (fun _ => sineVelocity) t =
        fun x => cosinePhase x • sineVelocity x := by
      funext x
      simp [conservativeFlux, diffusiveFlux]
    simp only [deriv_const, zero_add, heq]
  · intro t ht x hx
    simp only [deriv_const]
    change cosineChemical x = 0 - 1 ^ 2 * divergence (grad cosinePhase) x
    rw [cosine_laplacian]
    dsimp [cosineChemical]
    ring
  · intro t ht x hx
    have hf := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_frontier (Ioo (0 : ℝ) 1)
    change (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' frontier (Ioo (0 : ℝ) 1) =
      frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at hf
    rw [← hf] at hx
    change x 0 ∈ frontier (Ioo (0 : ℝ) 1) at hx
    rw [frontier_Ioo (by norm_num)] at hx
    rcases hx with hx | hx
    · simp [cosine_gradient, sineVelocity, hx]
    · change x 0 = 1 at hx
      simp [cosine_gradient, sineVelocity, hx]
  · intro t ht
    refine ⟨hint _ hφ.continuous, hint _ hS, ?_, ?_, hint _ (hμ.continuous.mul hS), ?_⟩
    · apply hint
      change Continuous (fun x : Fin 1 → ℝ =>
        0 + 1 ^ 2 / 2 * ∑ i, (grad cosinePhase x i) ^ 2)
      simp only [cosine_gradient, Fin.sum_univ_one]
      fun_prop
    · have hd : dissipationDensity (fun _ => 0) (fun _ => cosinePhase)
          (fun _ => cosineChemical) t = fun _ => (0 : ℝ) := by
        funext x
        simp [dissipationDensity]
      rw [hd]
      exact hint _ continuous_const
    · apply hint
      change Continuous (fun x => cosinePhase x * ∑ i, sineVelocity x i * grad cosineChemical x i)
      simp only [Fin.sum_univ_one, grad, MathlibExt.Probability.FokkerPlanck.pderiv]
      exact hφ.continuous.mul ((continuous_apply 0 |>.comp hv.continuous).mul
        (hμ.continuous_fderiv (by norm_num) |>.clm_apply continuous_const))


private noncomputable def decayingPhase (t : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  1 / 2 + 1 / 4 * Real.exp (-Real.pi ^ 4 * t) * Real.cos (Real.pi * x 0)

private noncomputable def decayingChemical (t : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * t) * Real.cos (Real.pi * x 0)

private lemma affine_cosine_gradient (a b : ℝ) (x : Fin 1 → ℝ) :
    grad (fun y => a + b * Real.cos (Real.pi * y 0)) x =
      fun _ => -b * Real.pi * Real.sin (Real.pi * x 0) := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul Real.pi).cos).const_mul b)
    |>.const_add a
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  change fderiv ℝ (fun y : Fin 1 → ℝ => a + b * Real.cos (Real.pi * y 0)) x
    (Pi.single i 1) = _
  rw [h.fderiv]
  simp [hi, smul_eq_mul]
  ring

private lemma affine_cosine_laplacian (a b : ℝ) (x : Fin 1 → ℝ) :
    divergence (grad (fun y => a + b * Real.cos (Real.pi * y 0))) x =
      -b * Real.pi ^ 2 * Real.cos (Real.pi * x 0) := by
  have hg := funext (affine_cosine_gradient a b)
  rw [hg]
  simp only [divergence, Fin.sum_univ_one, MathlibExt.Probability.FokkerPlanck.pderiv]
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul Real.pi).sin).const_mul
    (-b * Real.pi)
  rw [h.fderiv]
  simp [smul_eq_mul]
  ring

private lemma decaying_phase_gradient (t : ℝ) (x : Fin 1 → ℝ) :
    grad (decayingPhase t) x =
      fun _ => -(1 / 4 * Real.exp (-Real.pi ^ 4 * t)) * Real.pi *
        Real.sin (Real.pi * x 0) :=
  affine_cosine_gradient _ _ x

private lemma decaying_chemical_gradient (t : ℝ) (x : Fin 1 → ℝ) :
    grad (decayingChemical t) x =
      fun _ => -(Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * t)) * Real.pi *
        Real.sin (Real.pi * x 0) := by
  change grad (fun y : Fin 1 → ℝ => Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * t) *
    Real.cos (Real.pi * y 0)) x = _
  simpa only [zero_add] using
    affine_cosine_gradient 0 (Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * t)) x

private lemma decaying_solution
    (hΩ : SmoothDomain {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1)) :
    IsNoFluxSolutionOn {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
      (fun x _ => if x 0 = 0 then -1 else 1) (Ioo 0 1) (fun _ => 0) (fun _ => 1) 1
      decayingPhase decayingChemical 0 0 := by
  have hφ : ContDiff ℝ 2 (Function.uncurry decayingPhase) := by
    unfold decayingPhase Function.uncurry
    fun_prop
  have hμ : ContDiff ℝ 2 (Function.uncurry decayingChemical) := by
    unfold decayingChemical Function.uncurry
    fun_prop
  have hint (f : (Fin 1 → ℝ) → ℝ) (hf : Continuous f) :
      IntegrableOn f {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} :=
    (hf.continuousOn.integrableOn_compact hΩ.2.1.isCompact_closure).mono_set subset_closure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact ⟨hφ.contDiffAt, hμ.contDiffAt, contDiffAt_const⟩
  · intro t ht x hx
    have he : 0 < Real.exp (-Real.pi ^ 4 * t) := Real.exp_pos _
    have he' : Real.exp (-Real.pi ^ 4 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg Real.pi_pos.le 4, ht.1])
    have hcos := Real.neg_one_le_cos (Real.pi * x 0)
    have hcos' := Real.cos_le_one (Real.pi * x 0)
    have hlo := mul_le_mul_of_nonneg_left hcos he.le
    have hhi := mul_le_mul_of_nonneg_left hcos' he.le
    dsimp [decayingPhase]
    constructor <;> nlinarith
  · intro t ht x hx
    have hd := (((hasDerivAt_id t).const_mul (-Real.pi ^ 4)).exp).const_mul (1 / 4)
      |>.mul_const (Real.cos (Real.pi * x 0)) |>.const_add (1 / 2)
    have hflux : conservativeFlux (fun _ => 1) decayingPhase decayingChemical 0 t =
        fun y _ => Real.pi ^ 3 / 4 * Real.exp (-Real.pi ^ 4 * t) *
          Real.sin (Real.pi * y 0) := by
      ext y i
      simp only [conservativeFlux, diffusiveFlux, decaying_chemical_gradient, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, one_mul]
      ring
    rw [hflux]
    change deriv (fun τ => decayingPhase τ x) t +
      divergence (fun y _ => Real.pi ^ 3 / 4 * Real.exp (-Real.pi ^ 4 * t) *
        Real.sin (Real.pi * y 0)) x = 0
    have hd' := hd.deriv
    simp only [id_eq] at hd'
    simp only [decayingPhase]
    rw [hd']
    simp only [divergence, Fin.sum_univ_one, MathlibExt.Probability.FokkerPlanck.pderiv]
    have hs := (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x).const_mul Real.pi).sin).const_mul
      (Real.pi ^ 3 / 4 * Real.exp (-Real.pi ^ 4 * t))
    rw [hs.fderiv]
    simp [smul_eq_mul]
    ring
  · intro t ht x hx
    rw [deriv_const]
    change Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * t) * Real.cos (Real.pi * x 0) =
      0 - 1 ^ 2 * divergence (grad (fun y : Fin 1 → ℝ =>
        1 / 2 + (1 / 4 * Real.exp (-Real.pi ^ 4 * t)) * Real.cos (Real.pi * y 0))) x
    rw [affine_cosine_laplacian]
    ring
  · intro t ht x hx
    have hf := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).preimage_frontier (Ioo (0 : ℝ) 1)
    change (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)) ⁻¹' frontier (Ioo (0 : ℝ) 1) =
      frontier {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} at hf
    rw [← hf] at hx
    change x 0 ∈ frontier (Ioo (0 : ℝ) 1) at hx
    rw [frontier_Ioo (by norm_num)] at hx
    rcases hx with hx | hx
    · simp [decaying_phase_gradient, decaying_chemical_gradient, hx]
    · change x 0 = 1 at hx
      simp [decaying_phase_gradient, decaying_chemical_gradient, hx]
  · intro t ht
    refine ⟨hint _ ?_, hint _ continuous_const, hint _ ?_, hint _ ?_,
      hint _ ?_, hint _ ?_⟩
    · unfold decayingPhase
      fun_prop
    · change Continuous (fun x : Fin 1 → ℝ =>
        0 + 1 ^ 2 / 2 * ∑ i, (grad (decayingPhase t) x i) ^ 2)
      simp only [decaying_phase_gradient, Fin.sum_univ_one]
      fun_prop
    · change Continuous (fun x : Fin 1 → ℝ =>
        (1 : ℝ) * ∑ i, (grad (decayingChemical t) x i) ^ 2)
      simp only [decaying_chemical_gradient, Fin.sum_univ_one]
      fun_prop
    · simpa using (continuous_const : Continuous (fun _ : Fin 1 → ℝ => (0 : ℝ)))
    · simpa using (continuous_const : Continuous (fun _ : Fin 1 → ℝ => (0 : ℝ)))

private theorem forced_concrete :
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ => (1 + t) / 4
     HasDerivAt (fun t => ∫ x in Ω₁, φ₁ t x) (1 / 4) (1 / 2) ∧
       deriv (energy Ω₁ quartic 1 φ₁) (1 / 2) = 15 / 2048 ∧
       0 < deriv (energy Ω₁ quartic 1 φ₁) (1 / 2)) := by
  let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
  let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ => (1 + t) / 4
  let μ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun t x => deriv quartic (φ₁ t x)
  have hdata := (mass_energy_balances 1 (by norm_num) Ω₁ ν₁ unit_domain_smooth
    unit_domain_divergence 1 1 (by norm_num) (by norm_num) quartic (fun _ => 1)
    quartic_conditions.1 quartic_conditions.2
    (fun r hr => ⟨contDiffAt_const, by norm_num⟩)).2
  have hb := (mass_energy_balances 1 (by norm_num) Ω₁ ν₁ hdata.1 hdata.2.1
    1 1 (by norm_num) (by norm_num) quartic (fun _ => 1) quartic_conditions.1
    quartic_conditions.2 (fun r hr => ⟨contDiffAt_const, by norm_num⟩)).1
    φ₁ μ₁ (fun _ _ => 1 / 4) 0 hdata.2.2.1 (1 / 2) (by norm_num)
  have hset : Ω₁ = univ.pi (fun _ : Fin 1 => Ioo (0 : ℝ) 1) := by
    ext x
    simp [Ω₁, mem_pi, Fin.forall_fin_one]
  have hsource : (∫ x in Ω₁, (1 / 4 : ℝ)) = 1 / 4 := by
    rw [hset]
    simp [integral_const, Measure.real, volume_pi, Measure.pi_pi]
  exact ⟨by simpa only [hsource] using hb.1, hdata.2.2.2.1.deriv, hdata.2.2.2.2⟩

private theorem unforced_concrete_with_vanishing_mobility :
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
     let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ => 1 / 2
     IsNoFluxSolutionOn Ω₁ ν₁ (Ioo 0 1) quartic (fun _ => 0) 1 φ₁ 0 0 0 ∧
       HasDerivAt (fun t => ∫ x in Ω₁, φ₁ t x) 0 (1 / 2) ∧
       HasDerivAt (energy Ω₁ quartic 1 φ₁) 0 (1 / 2) ∧
       energyDensity quartic 1 φ₁ (1 / 2) (fun _ => 1 / 2) = 1 / 64) := by
  let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
  let φ₁ : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ => 1 / 2
  have hsol := stationary_half_solution unit_domain_smooth
  have hb := (mass_energy_balances 1 (by norm_num) Ω₁ ν₁ unit_domain_smooth unit_domain_divergence
    1 1 (by norm_num) (by norm_num) quartic (fun _ => 0) quartic_conditions.1
    quartic_conditions.2 (fun r hr => ⟨contDiffAt_const, by norm_num⟩)).1
    φ₁ 0 0 0 hsol (1 / 2) (by norm_num)
  have hu := hb.2.2 ⟨rfl, rfl⟩
  refine ⟨hsol, hu.1, ?_, ?_⟩
  · change HasDerivAt (energy Ω₁ quartic 1 φ₁) 0 (1 / 2)
    simpa only [dissipationDensity, zero_mul, integral_zero, neg_zero] using hu.2.1
  · norm_num [energyDensity, quartic, φ₁, grad, MathlibExt.Probability.FokkerPlanck.pderiv]

private theorem unforced_concrete_with_positive_dissipation :
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
     IsNoFluxSolutionOn Ω₁ ν₁ (Ioo 0 1) (fun _ => 0) (fun _ => 1) 1
       decayingPhase decayingChemical 0 0 ∧
       HasDerivAt (fun t => ∫ x in Ω₁, decayingPhase t x) 0 (1 / 2) ∧
       HasDerivAt (energy Ω₁ (fun _ => 0) 1 decayingPhase)
         (-(∫ x in Ω₁, dissipationDensity (fun _ => 1)
           decayingPhase decayingChemical (1 / 2) x)) (1 / 2) ∧
       0 < ∫ x in Ω₁, dissipationDensity (fun _ => 1)
         decayingPhase decayingChemical (1 / 2) x ∧
       deriv (energy Ω₁ (fun _ => 0) 1 decayingPhase) (1 / 2) < 0) := by
  let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
  have hsol := decaying_solution unit_domain_smooth
  have hb := (mass_energy_balances 1 (by norm_num) Ω₁ ν₁ unit_domain_smooth unit_domain_divergence
    1 1 (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 1)
    (fun r hr => contDiffAt_const) (by constructor <;> intro r hr <;> exact le_rfl)
    (fun r hr => ⟨contDiffAt_const, by norm_num⟩)).1
    decayingPhase decayingChemical 0 0 hsol (1 / 2) (by norm_num)
  have hu := hb.2.2 ⟨rfl, rfl⟩
  let f := dissipationDensity (fun _ => 1) decayingPhase decayingChemical (1 / 2)
  have hf : Continuous f := by
    change Continuous (fun x : Fin 1 → ℝ =>
      (1 : ℝ) * ∑ i, (grad (decayingChemical (1 / 2)) x i) ^ 2)
    simp only [decaying_chemical_gradient, Fin.sum_univ_one]
    fun_prop
  have hn : 0 ≤ f := by
    intro x
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hx : f (fun _ => 1 / 2) ≠ 0 := by
    have he : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    change (1 : ℝ) * ∑ i, (grad (decayingChemical (1 / 2)) (fun _ => 1 / 2) i) ^ 2 ≠ 0
    simp only [decaying_chemical_gradient, Fin.sum_univ_one, he, Real.sin_pi_div_two, mul_one]
    have hp : 0 < Real.pi ^ 2 / 4 * Real.exp (-Real.pi ^ 4 * (1 / 2)) * Real.pi := by
      positivity
    nlinarith [sq_pos_of_pos hp]
  have hdiss : 0 < ∫ x in Ω₁, f x := by
    apply (integral_pos_iff_support_of_nonneg hn
      ((hsol.2.2.2.2.2 (1 / 2) (by norm_num)).2.2.2.1)).2
    rw [Measure.restrict_apply hf.isOpen_support.measurableSet]
    exact (hf.isOpen_support.inter unit_domain_smooth.1).measure_pos volume
      ⟨(fun _ => 1 / 2), hx, by norm_num [Ω₁]⟩
  refine ⟨hsol, hu.1, hu.2.1, hdiss, ?_⟩
  rw [hu.2.1.deriv]
  exact neg_neg_of_pos hdiss

private theorem advective_concrete :
    (let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
     let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
     let S₁ := divergence (fun x => cosinePhase x • sineVelocity x)
     IsNoFluxSolutionOn Ω₁ ν₁ (Ioo 0 1) (fun _ => 0) (fun _ => 0) 1
       (fun _ => cosinePhase) (fun _ => cosineChemical) (fun _ => S₁) (fun _ => sineVelocity) ∧
       sineVelocity (fun _ => 1 / 2) 0 = 1 ∧
       cosinePhase (fun _ => 0) = 3 / 4 ∧ cosinePhase (fun _ => 1) = 1 / 4 ∧
       (∫ x in Ω₁, cosineChemical x * S₁ x) +
         (∫ x in Ω₁, cosinePhase x * ∑ i, sineVelocity x i * grad cosineChemical x i) = 0) := by
  let Ω₁ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  let ν₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => if x 0 = 0 then -1 else 1
  have hsol := advective_solution unit_domain_smooth
  have hb := (mass_energy_balances 1 (by norm_num) Ω₁ ν₁ unit_domain_smooth unit_domain_divergence
    1 1 (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 0)
    (fun r hr => contDiffAt_const) (by constructor <;> intro r hr <;> exact le_rfl)
    (fun r hr => ⟨contDiffAt_const, by norm_num⟩)).1
    (fun _ => cosinePhase) (fun _ => cosineChemical)
    (fun _ => divergence (fun x => cosinePhase x • sineVelocity x)) (fun _ => sineVelocity)
    hsol (1 / 2) (by norm_num)
  refine ⟨hsol, ?_, ?_, ?_, ?_⟩
  · change Real.sin (Real.pi * (1 / 2)) = 1
    have he : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [he, Real.sin_pi_div_two]
  · norm_num [cosinePhase]
  · norm_num [cosinePhase]
  · change (∫ x in Ω₁, cosineChemical x *
        divergence (fun x => cosinePhase x • sineVelocity x) x) +
        (∫ x in Ω₁, cosinePhase x * ∑ i, sineVelocity x i * grad cosineChemical x i) = 0
    have he : energy Ω₁ (fun _ => 0) 1 (fun _ => cosinePhase) =
        fun _ => energy Ω₁ (fun _ => 0) 1 (fun _ => cosinePhase) 0 := by
      funext t
      rfl
    have he' := hb.2.1.deriv
    rw [he, deriv_const] at he'
    simpa only [dissipationDensity, zero_mul, integral_zero, neg_zero, zero_add] using he'.symm

end DomainsTest.Biology.Ecology.CahnHilliardTumorGrowth
