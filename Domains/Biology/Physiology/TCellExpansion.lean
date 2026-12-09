/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.ODE.ExponentialGrowth


/-!
# Programmed T-cell expansion and asymptotic memory scaling

Exponential peak expansion and the asymptotic memory pool of the programmed
proliferation T-cell model with fixed expansion duration.

This module proves `programmed_tcell_expansion_memory_scaling`: with `E` the
effector and `M` the memory population solving the piecewise-linear programmed
expansion-contraction system (`E 0 = E0`, `M 0 = 0`, continuous at `Ton`),
`E Ton = E0 * Real.exp (rho * Ton)` is the unique global maximum of `E` over
`t ≥ 0`; for `t ≥ Ton` the contraction trajectories are
`E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton))` and
`M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton)))`;
as `t → ∞`, `E t → 0` while `M t` tends to
`fM / (deltaE + fM) * E Ton = fM / (deltaE + fM) * E0 * Real.exp (rho * Ton)`.

Each phase is identified by uniqueness for its linear equation with right
derivatives (`ODE_solution_unique_of_mem_Icc_right`): the expansion phase on
`Set.Icc 0 Ton`, where the effector path is the exponential path
`MathlibExt.Analysis.ODE.ExponentialGrowth.expGrowthPath` and memory stays
zero, and the contraction phase on each `Set.Icc Ton T`, where the memory
equation is integrated against the identified effector trajectory. The
one-sided phase data is transferred to right derivatives within `Set.Ici t`
and to continuity on the compact windows by the private helpers below.

Sources: R. J. De Boer, D. Homann, and A. S. Perelson, "Different dynamics
of CD4+ and CD8+ T cell responses during and after acute lymphocytic
choriomeningitis virus infection", _Journal of Immunology_ 171(8) (2003),
3928-3935, https://doi.org/10.4049/jimmunol.171.8.3928; R. Antia,
V. V. Ganusov, and R. Ahmed, "The role of models in understanding CD8+
T-cell memory", _Nature Reviews Immunology_ 5(2) (2005), 101-111,
https://doi.org/10.1038/nri1550.
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Biology.Physiology.TCellExpansion

open MathlibExt.Analysis.ODE.ExponentialGrowth

/-- A right derivative within `Set.Ici t` from one within `Set.Ico 0 Ton`, for
`t ∈ Set.Ico 0 Ton`: `Set.Ici t ∩ Set.Iio Ton` is a neighborhood of `t` within
`Set.Ici t` contained in `Set.Ico 0 Ton`. -/
private theorem hasDerivWithinAt_ici_of_ico (f : ℝ → ℝ) (f' : ℝ) (Ton t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) Ton)
    (h : HasDerivWithinAt f f' (Ico (0 : ℝ) Ton) t) :
    HasDerivWithinAt f f' (Ici t) t := by
  refine h.mono_of_mem_nhdsWithin ?_
  have hIio : Iio Ton ∈ 𝓝 t := Iio_mem_nhds ht.2
  have hmem : Ici t ∩ Iio Ton ∈ 𝓝[Ici t] t := inter_mem_nhdsWithin _ hIio
  refine mem_of_superset hmem (fun x hx => ?_)
  exact ⟨le_trans ht.1 (mem_Ici.mp hx.1), mem_Iio.mp hx.2⟩

/-- Continuity within `Set.Icc 0 Ton` from continuity within `Set.Ico 0 Ton`,
for `t ∈ Set.Ico 0 Ton`. -/
private theorem continuousWithinAt_icc_of_ico (f : ℝ → ℝ) (Ton t : ℝ)
    (ht : t ∈ Ico (0 : ℝ) Ton)
    (h : ContinuousWithinAt f (Ico (0 : ℝ) Ton) t) :
    ContinuousWithinAt f (Icc (0 : ℝ) Ton) t := by
  refine h.mono_of_mem_nhdsWithin ?_
  have hIio : Iio Ton ∈ 𝓝 t := Iio_mem_nhds ht.2
  have hmem : Icc (0 : ℝ) Ton ∩ Iio Ton ∈ 𝓝[Icc (0 : ℝ) Ton] t :=
    inter_mem_nhdsWithin _ hIio
  refine mem_of_superset hmem (fun x hx => ?_)
  exact ⟨(mem_Icc.mp hx.1).1, mem_Iio.mp hx.2⟩

/-- Continuity within `Set.Icc Ton T` from continuity within `Set.Ici Ton`,
for `t ∈ Set.Icc Ton T`. -/
private theorem continuousWithinAt_icc_of_ici (f : ℝ → ℝ) (Ton T t : ℝ)
    (ht : t ∈ Icc Ton T)
    (h : ContinuousWithinAt f (Ici Ton) t) :
    ContinuousWithinAt f (Icc Ton T) t := by
  have ht2 : t ≤ T := ht.2
  refine h.mono_of_mem_nhdsWithin ?_
  have hIio : Iio (T + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
  have hmem : Icc Ton T ∩ Iio (T + 1) ∈ 𝓝[Icc Ton T] t :=
    inter_mem_nhdsWithin _ hIio
  refine mem_of_superset hmem (fun x hx => ?_)
  exact (mem_Icc.mp hx.1).1

/-- Continuity on `Set.Icc 0 Ton` from right-continuity data on
`Set.Ico 0 Ton` and continuity at `Ton`. -/
private theorem continuousOn_expansion (f : ℝ → ℝ) (Ton : ℝ)
    (hf : ∀ t ∈ Ico (0 : ℝ) Ton, ContinuousWithinAt f (Ico (0 : ℝ) Ton) t)
    (hcont : ContinuousAt f Ton) :
    ContinuousOn f (Icc (0 : ℝ) Ton) := by
  intro t ht
  by_cases hmem : t ∈ Ico (0 : ℝ) Ton
  · exact continuousWithinAt_icc_of_ico f Ton t hmem (hf t hmem)
  · have hteq : t = Ton :=
      le_antisymm ht.2 (le_of_not_gt (fun hlt => hmem ⟨ht.1, hlt⟩))
    rw [hteq]
    exact hcont.continuousWithinAt

/-- Continuity on `Set.Icc Ton T` from continuity data on `Set.Ici Ton`. -/
private theorem continuousOn_contraction (f : ℝ → ℝ) (Ton T : ℝ)
    (hf : ∀ t ∈ Ici Ton, ContinuousWithinAt f (Ici Ton) t) :
    ContinuousOn f (Icc Ton T) := by
  intro t ht
  exact continuousWithinAt_icc_of_ici f Ton T t ht (hf t ht.1)

/-- The expansion-phase effector trajectory: on `Set.Icc 0 Ton`, `E` equals the
exponential path from `E 0`, by uniqueness for `x' = rho * x` with right
derivatives (`ODE_solution_unique_of_mem_Icc_right`). -/
private theorem expansion_E_eqOn (Ton E0 rho : ℝ) (E : ℝ → ℝ)
    (hE_init : E 0 = E0)
    (hE_exp : ∀ t ∈ Ico (0 : ℝ) Ton,
      HasDerivWithinAt E (rho * E t) (Ico (0 : ℝ) Ton) t)
    (hE_cont : ContinuousAt E Ton) :
    EqOn E (expGrowthPath E0 rho) (Icc (0 : ℝ) Ton) := by
  have hcont : Continuous (fun t : ℝ => E0 * Real.exp (rho * t)) := by fun_prop
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z : ℝ => rho * z)
    (s := fun _ => univ) (K := ‖rho‖₊)
    (fun t _ => ((lipschitzWith_smul rho :
      LipschitzWith _ (fun y : ℝ => rho * y))).lipschitzOnWith)
    (continuousOn_expansion E Ton
      (fun t ht => (hE_exp t ht).continuousWithinAt) hE_cont)
    (fun t ht => hasDerivWithinAt_ici_of_ico E (rho * E t) Ton t ht (hE_exp t ht))
    (fun t _ => mem_univ t)
    hcont.continuousOn
    (fun t _ => (expGrowthPath_hasDerivAt E0 rho t).hasDerivWithinAt)
    (fun t _ => mem_univ t)
    (hE_init.trans (expGrowthPath_zero E0 rho).symm)

/-- The expansion-phase memory pool stays zero, hence `M Ton = 0`, by uniqueness
for `x' = 0` with right derivatives. -/
private theorem expansion_M_Ton (Ton : ℝ) (M : ℝ → ℝ)
    (hM_init : M 0 = 0)
    (hM_exp : ∀ t ∈ Ico (0 : ℝ) Ton, HasDerivWithinAt M 0 (Ico (0 : ℝ) Ton) t)
    (hM_cont : ContinuousAt M Ton)
    (hTon : 0 < Ton) :
    M Ton = 0 := by
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ _ : ℝ => (0 : ℝ))
    (s := fun _ => univ) (K := 0)
    (fun t _ => (LipschitzWith.const 0).lipschitzOnWith)
    (continuousOn_expansion M Ton
      (fun t ht => (hM_exp t ht).continuousWithinAt) hM_cont)
    (fun t ht => hasDerivWithinAt_ici_of_ico M 0 Ton t ht (hM_exp t ht))
    (fun t _ => mem_univ t)
    continuousOn_const
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (fun t _ => mem_univ t)
    hM_init
  exact h ⟨hTon.le, le_rfl⟩

/-- The contraction-phase effector candidate `C * exp (c * (t - Ton))` solves
`x' = c * x` where `c = -(deltaE + fM)`. -/
private theorem hasDerivAt_contraction_E (Ton deltaE fM C : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => C * Real.exp (-(deltaE + fM) * (u - Ton)))
      ((-(deltaE + fM)) * (C * Real.exp (-(deltaE + fM) * (t - Ton)))) t := by
  have hsub : HasDerivAt (fun u : ℝ => u - Ton) 1 t := (hasDerivAt_id t).sub_const Ton
  have hinner : HasDerivAt (fun u : ℝ => (-(deltaE + fM)) * (u - Ton))
      (-(deltaE + fM)) t := by
    simpa using hsub.const_mul (-(deltaE + fM))
  have hexp : HasDerivAt (fun u : ℝ => Real.exp ((-(deltaE + fM)) * (u - Ton)))
      (Real.exp ((-(deltaE + fM)) * (t - Ton)) * (-(deltaE + fM))) t :=
    hinner.exp
  have hmul := hexp.const_mul C
  refine hmul.congr_deriv ?_
  ring

/-- The contraction-phase effector trajectory: for `t ≥ Ton`, `E` equals the
decaying exponential from `E Ton`, by uniqueness for `x' = c * x` on each
`Set.Icc Ton T`. -/
private theorem contraction_E (Ton deltaE fM : ℝ) (E : ℝ → ℝ)
    (hE_con : ∀ t ∈ Ici Ton,
      HasDerivWithinAt E (-(deltaE + fM) * E t) (Ici Ton) t) :
    ∀ t, Ton ≤ t → E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) := by
  intro T hT
  have hcont : Continuous fun t : ℝ =>
      E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) := by fun_prop
  have h := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ z : ℝ => (-(deltaE + fM)) * z)
    (s := fun _ => univ) (K := ‖(-(deltaE + fM))‖₊)
    (fun t _ => ((lipschitzWith_smul (-(deltaE + fM)) :
      LipschitzWith _ (fun y : ℝ => (-(deltaE + fM)) * y))).lipschitzOnWith)
    (continuousOn_contraction E Ton T
      (fun t ht => (hE_con t ht).continuousWithinAt))
    (fun t ht => (hE_con t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t _ => mem_univ t)
    hcont.continuousOn
    (fun t _ => (hasDerivAt_contraction_E Ton deltaE fM (E Ton) t).hasDerivWithinAt)
    (fun t _ => mem_univ t)
    (by simp : E Ton = E Ton * Real.exp (-(deltaE + fM) * (Ton - Ton)))
  exact h (right_mem_Icc.mpr hT)

/-- The contraction-phase memory candidate has derivative `fM * Et` when `Et` is
the contraction-phase effector value there. -/
private theorem hasDerivAt_contraction_M (Ton Epeak deltaE fM Et : ℝ) (t : ℝ)
    (hdf : deltaE + fM ≠ 0)
    (hE : Et = Epeak * Real.exp (-(deltaE + fM) * (t - Ton))) :
    HasDerivAt
      (fun u : ℝ =>
        fM / (deltaE + fM) * Epeak * (1 - Real.exp (-(deltaE + fM) * (u - Ton))))
      (fM * Et) t := by
  have hsub : HasDerivAt (fun u : ℝ => u - Ton) 1 t := (hasDerivAt_id t).sub_const Ton
  have hinner : HasDerivAt (fun u : ℝ => (-(deltaE + fM)) * (u - Ton))
      (-(deltaE + fM)) t := by
    simpa using hsub.const_mul (-(deltaE + fM))
  have hexp : HasDerivAt (fun u : ℝ => Real.exp ((-(deltaE + fM)) * (u - Ton)))
      (Real.exp ((-(deltaE + fM)) * (t - Ton)) * (-(deltaE + fM))) t :=
    hinner.exp
  have hsub2 : HasDerivAt (fun u : ℝ => 1 - Real.exp ((-(deltaE + fM)) * (u - Ton)))
      (0 - Real.exp ((-(deltaE + fM)) * (t - Ton)) * (-(deltaE + fM))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have hmul := hsub2.const_mul (fM / (deltaE + fM) * Epeak)
  refine hmul.congr_deriv ?_
  rw [hE]
  field_simp
  ring

/-- The contraction-phase memory trajectory: for `t ≥ Ton`, `M` equals the
saturating exponential from `M Ton = 0`, by uniqueness for `x' = fM * E t` on
each `Set.Icc Ton T`. -/
private theorem contraction_M (Ton deltaE fM : ℝ) (E M : ℝ → ℝ)
    (hM_con : ∀ t ∈ Ici Ton, HasDerivWithinAt M (fM * E t) (Ici Ton) t)
    (hE_con : ∀ t ∈ Ici Ton,
      HasDerivWithinAt E (-(deltaE + fM) * E t) (Ici Ton) t)
    (hMTon : M Ton = 0)
    (hdf : deltaE + fM ≠ 0) :
    ∀ t, Ton ≤ t →
      M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton))) := by
  intro T hT
  have hE : ∀ t, Ton ≤ t → E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) :=
    contraction_E Ton deltaE fM E hE_con
  have hcont : Continuous fun t : ℝ =>
      fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton))) := by
    fun_prop
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun t _ : ℝ => fM * E t)
    (s := fun _ => univ) (K := 0)
    (fun t _ => (LipschitzWith.const (fM * E t)).lipschitzOnWith)
    (continuousOn_contraction M Ton T
      (fun t ht => (hM_con t ht).continuousWithinAt))
    (fun t ht => (hM_con t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t _ => mem_univ t)
    hcont.continuousOn
    (fun t ht =>
      (hasDerivAt_contraction_M Ton (E Ton) deltaE fM (E t) t hdf
        (hE t ht.1)).hasDerivWithinAt)
    (fun t _ => mem_univ t)
    (by rw [hMTon]; simp :
      M Ton = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (Ton - Ton))))
  exact h (right_mem_Icc.mpr hT)

/-- **Programmed T-cell expansion and asymptotic memory scaling.** In the
programmed-proliferation T-cell model with fixed expansion duration `Ton`,
peak effector abundance scales exponentially with `Ton` and the resulting
memory pool is a fixed fraction of the effector peak.

More precisely, with `E` the effector and `M` the memory population solving
the piecewise-linear programmed expansion-contraction system
(`E 0 = E0`, `M 0 = 0`, continuous at `Ton`):
`E Ton = E0 * Real.exp (rho * Ton)` is the unique global maximum of `E`
over `t ≥ 0`; for `t ≥ Ton` the contraction trajectories are
`E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton))` and
`M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton)))`;
as `t → ∞`, `E t → 0` while `M t` tends to
`fM / (deltaE + fM) * E Ton = fM / (deltaE + fM) * E0 * Real.exp (rho * Ton)`.

The piecewise system has a kink at `Ton`, so the phase equations are stated
one-sided at the switch: each phase uses `HasDerivWithinAt` with its own
domain (`Set.Ico 0 Ton` for expansion, `Set.Ici Ton` for contraction),
giving the right derivative at `Ton` (and at `0`). Continuity at `Ton`
(`hE_cont`, `hM_cont`) glues the phases. Zero memory loss (`δ_M = 0`) is
encoded in the contraction-phase memory equation `hM_con`, which has no
memory-loss term. The proof identifies each linear phase by uniqueness for
linear ODEs with right derivatives (`ODE_solution_unique_of_mem_Icc_right`)
and integrates the memory equation from `Ton`.

Sources: R. J. De Boer, D. Homann, and A. S. Perelson, "Different dynamics
of CD4+ and CD8+ T cell responses during and after acute lymphocytic
choriomeningitis virus infection", _Journal of Immunology_ 171(8) (2003),
3928-3935, https://doi.org/10.4049/jimmunol.171.8.3928; R. Antia,
V. V. Ganusov, and R. Ahmed, "The role of models in understanding CD8+
T-cell memory", _Nature Reviews Immunology_ 5(2) (2005), 101-111,
https://doi.org/10.1038/nri1550.
-/
public theorem programmed_tcell_expansion_memory_scaling
    (Ton E0 rho deltaE fM : ℝ) (E M : ℝ → ℝ)
    (hTon : 0 < Ton)
    (hE0 : 0 < E0)
    (hrho : 0 < rho)
    (hdelta : 0 < deltaE)
    (hfM : 0 < fM)
    (hE_init : E 0 = E0)
    (hM_init : M 0 = 0)
    (hE_exp : ∀ t ∈ Set.Ico (0 : ℝ) Ton,
      HasDerivWithinAt E (rho * E t) (Set.Ico (0 : ℝ) Ton) t)
    (hM_exp : ∀ t ∈ Set.Ico (0 : ℝ) Ton,
      HasDerivWithinAt M 0 (Set.Ico (0 : ℝ) Ton) t)
    (hE_con : ∀ t ∈ Set.Ici Ton,
      HasDerivWithinAt E (-(deltaE + fM) * E t) (Set.Ici Ton) t)
    (hM_con : ∀ t ∈ Set.Ici Ton,
      HasDerivWithinAt M (fM * E t) (Set.Ici Ton) t)
    (hE_cont : ContinuousAt E Ton)
    (hM_cont : ContinuousAt M Ton) :
    E Ton = E0 * Real.exp (rho * Ton)
      ∧ (∀ t, 0 ≤ t → E t ≤ E Ton)
      ∧ (∀ t, 0 ≤ t → E t = E Ton → t = Ton)
      ∧ (∀ t, Ton ≤ t → E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)))
      ∧ (∀ t, Ton ≤ t →
        M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton))))
      ∧ Filter.Tendsto E Filter.atTop (nhds 0)
      ∧ Filter.Tendsto M Filter.atTop (nhds (fM / (deltaE + fM) * E Ton))
      ∧ Filter.Tendsto M Filter.atTop
        (nhds (fM / (deltaE + fM) * E0 * Real.exp (rho * Ton))) := by
  have hExp : EqOn E (expGrowthPath E0 rho) (Icc (0 : ℝ) Ton) :=
    expansion_E_eqOn Ton E0 rho E hE_init hE_exp hE_cont
  have hETon : E Ton = E0 * Real.exp (rho * Ton) := hExp ⟨hTon.le, le_rfl⟩
  have hMTon : M Ton = 0 := expansion_M_Ton Ton M hM_init hM_exp hM_cont hTon
  have hEcon := contraction_E Ton deltaE fM E hE_con
  have hdf : deltaE + fM ≠ 0 := ne_of_gt (add_pos hdelta hfM)
  have hMcon := contraction_M Ton deltaE fM E M hM_con hE_con hMTon hdf
  have hETonpos : 0 < E Ton := by
    rw [hETon]
    exact mul_pos hE0 (Real.exp_pos _)
  have hETonne : E Ton ≠ 0 := ne_of_gt hETonpos
  have hc_neg : (-(deltaE + fM)) < 0 := by linarith
  have hlin : Tendsto (fun t : ℝ => t - Ton) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Ton) tendsto_id
  have harg : Tendsto (fun t : ℝ => (-(deltaE + fM)) * (t - Ton)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hc_neg hlin
  have hexp0 : Tendsto (fun t : ℝ => Real.exp ((-(deltaE + fM)) * (t - Ton)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hE0lim : Tendsto (fun t : ℝ => E Ton * Real.exp ((-(deltaE + fM)) * (t - Ton)))
      atTop (nhds 0) := by
    have h := hexp0.const_mul (E Ton)
    simpa using h
  have hElim : Tendsto E atTop (nhds 0) := by
    have hev : (fun t : ℝ => E Ton * Real.exp ((-(deltaE + fM)) * (t - Ton)))
        =ᶠ[atTop] E := by
      filter_upwards [eventually_ge_atTop Ton] with t ht
      exact (hEcon t ht).symm
    exact Tendsto.congr' hev hE0lim
  have hMlim : Tendsto M atTop (nhds (fM / (deltaE + fM) * E Ton)) := by
    have hsub : Tendsto (fun t : ℝ => 1 - Real.exp ((-(deltaE + fM)) * (t - Ton)))
        atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp0
    have hmul := hsub.const_mul (fM / (deltaE + fM) * E Ton)
    have hev : (fun t : ℝ => fM / (deltaE + fM) * E Ton *
        (1 - Real.exp ((-(deltaE + fM)) * (t - Ton)))) =ᶠ[atTop] M := by
      filter_upwards [eventually_ge_atTop Ton] with t ht
      exact (hMcon t ht).symm
    have hlim : Tendsto _ atTop (nhds ((fM / (deltaE + fM) * E Ton) * (1 - 0))) := hmul
    rw [sub_zero, mul_one] at hlim
    exact Tendsto.congr' hev hlim
  have hMlim0 : Tendsto M atTop
      (nhds (fM / (deltaE + fM) * E0 * Real.exp (rho * Ton))) := by
    have hEq : fM / (deltaE + fM) * E0 * Real.exp (rho * Ton)
        = fM / (deltaE + fM) * E Ton := by
      rw [hETon]
      ring
    rw [hEq]
    exact hMlim
  refine ⟨hETon, ?_, ?_, hEcon, hMcon, hElim, hMlim, hMlim0⟩
  · intro t ht
    by_cases hle : t ≤ Ton
    · have hEq : E t = E0 * Real.exp (rho * t) := hExp ⟨ht, hle⟩
      rw [hEq, hETon]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hrho.le)) hE0.le
    · have hge : Ton ≤ t := (not_le.mp hle).le
      have hEq : E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) := hEcon t hge
      have hexp1 : Real.exp (-(deltaE + fM) * (t - Ton)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hge)
      calc E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) := hEq
        _ ≤ E Ton * 1 := mul_le_mul_of_nonneg_left hexp1 hETonpos.le
        _ = E Ton := mul_one _
  · intro t ht hEq
    by_cases hle : t ≤ Ton
    · have h1 : E t = E0 * Real.exp (rho * t) := hExp ⟨ht, hle⟩
      rw [h1, hETon] at hEq
      have hexp : Real.exp (rho * t) = Real.exp (rho * Ton) :=
        mul_left_cancel₀ hE0.ne' hEq
      have harg : rho * t = rho * Ton := Real.exp_strictMono.injective hexp
      exact mul_left_cancel₀ hrho.ne' harg
    · have hge : Ton ≤ t := (not_le.mp hle).le
      have h1 : E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) := hEcon t hge
      rw [h1] at hEq
      have hEq' : E Ton * Real.exp (-(deltaE + fM) * (t - Ton)) = E Ton * 1 := by
        rw [mul_one]
        exact hEq
      have hexp : Real.exp (-(deltaE + fM) * (t - Ton)) = 1 :=
        mul_left_cancel₀ hETonne hEq'
      rw [Real.exp_eq_one_iff] at hexp
      have hc : (-(deltaE + fM)) ≠ 0 := by
        have hpos : 0 < deltaE + fM := add_pos hdelta hfM
        exact neg_ne_zero.mpr (ne_of_gt hpos)
      have hsub : t - Ton = 0 := (mul_eq_zero.mp hexp).resolve_left hc
      exact sub_eq_zero.mp hsub

end Domains.Biology.Physiology.TCellExpansion
