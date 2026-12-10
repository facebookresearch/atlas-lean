/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIR
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lambert-W solution of the SEIR final-size relation

For positive rates, nonnegative initial compartments summing to one, positive initial
susceptibility and a positive exposed-plus-infectious seed, convergent compartments with
exposed and infectious limits zero satisfy the logarithmic conservation identity, the
final-size equation, and explicit principal Lambert-W formulas. The susceptible limit is
strictly positive.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Appendix,
equations (5)–(17), https://doi.org/10.1007/s00466-020-01880-8.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SEIRFinalSize

open Filter
open scoped Topology
open MathlibExt.Biology.Epidemiology.SEIR

/-- **Lambert-W solution of the normalized SEIR final-size relation.** For positive rates,
nonnegative initial compartments summing to one, positive initial susceptibility and a
positive exposed-plus-infectious seed, the logarithmic conservation identity holds on
nonnegative times. If the compartments converge with exposed and infectious limits zero,
the susceptible and removed limits satisfy the final-size equation and the explicit formulas
below in terms of the principal real Lambert-W branch `MetaMathlibExt.lambertW`.
The susceptible limit is strictly positive. The latent-transition rate `σ` is the source's `α`.

The final-size relation and convergence prerequisites are supplied by
`IsSolution.final_size` and `IsSolution.tendsto_final_size`. The seed condition selects the
principal branch; no branch-membership hypothesis is imposed.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Appendix,
equations (5)–(17), https://doi.org/10.1007/s00466-020-01880-8. -/
public theorem final_size_lambertW (β σ γ : ℝ) (S E I R : ℝ → ℝ)
    (hsol : IsSolution β σ γ 1 S E I R) (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hE₀ : 0 ≤ E 0) (hI₀ : 0 ≤ I 0) (hR₀ : 0 ≤ R 0)
    (htotal : S 0 + E 0 + I 0 + R 0 = 1) (hseed : 0 < E 0 + I 0)
    (Sinf Rinf : ℝ) (hSinf : Tendsto S atTop (𝓝 Sinf))
    (hEinf : Tendsto E atTop (𝓝 0)) (hIinf : Tendsto I atTop (𝓝 0))
    (hRinf : Tendsto R atTop (𝓝 Rinf)) :
    let R₀ := β / γ
    let x := -S 0 * R₀ * Real.exp (-R₀ * (1 - R 0))
    (∀ t : ℝ, 0 ≤ t → Real.log (S t / S 0) = -R₀ * (R t - R 0)) ∧
      Rinf = 1 - Sinf ∧
      Sinf = S 0 * Real.exp (-R₀ * (1 - Sinf - R 0)) ∧
      Sinf = -(1 / R₀) * MetaMathlibExt.lambertW x ∧
      Rinf = 1 + (1 / R₀) * MetaMathlibExt.lambertW x ∧
      0 < Sinf
    := by
  dsimp only
  let r := β / γ
  have hr : 0 < r := div_pos hβ hγ
  obtain ⟨s, _, hs, _, _, _, _, hsle, _, _⟩ :=
    hsol.tendsto_final_size hβ.le hσ hγ (by norm_num) hS₀.le hE₀ hI₀ hR₀
  have hseq : s = Sinf := tendsto_nhds_unique hs hSinf
  have hle : Sinf ≤ S 0 := hseq ▸ hsle
  have hsum : Sinf + Rinf = 1 := by
    have hlim : Tendsto (fun t => S t + E t + I t + R t) atTop (𝓝 (Sinf + Rinf)) := by
      simpa only [add_zero] using ((hSinf.add hEinf).add hIinf).add hRinf
    have hconst := hlim.congr' (eventually_atTop.2 ⟨0, fun t ht =>
      (hsol.total_eq ht).trans htotal⟩)
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  have hremoved : Rinf = 1 - Sinf := by linarith
  have hfinal : Sinf = S 0 * Real.exp (-r * (1 - Sinf - R 0)) := by
    simpa only [hremoved, div_one, neg_mul] using hsol.final_size hγ.ne' hSinf hRinf
  have hpos : 0 < Sinf := by
    rw [hfinal]
    exact mul_pos hS₀ (Real.exp_pos _)
  have hlog : Real.log (S 0 / Sinf) = r * (1 - Sinf - R 0) := by
    have h := congrArg Real.log hfinal
    rw [Real.log_mul hS₀.ne' (Real.exp_ne_zero _), Real.log_exp] at h
    rw [Real.log_div hS₀.ne' hpos.ne']
    linarith
  have hbranch : r * Sinf < 1 := by
    by_contra h
    have hge : 1 ≤ r * Sinf := le_of_not_gt h
    have hu : 0 ≤ S 0 / Sinf - 1 := by
      rw [sub_nonneg, le_div_iff₀ hpos]
      linarith
    have hbound := Real.log_le_sub_one_of_pos (div_pos hS₀ hpos)
    have hmul : S 0 / Sinf - 1 ≤ r * Sinf * (S 0 / Sinf - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge) hu]
    have heq : r * Sinf * (S 0 / Sinf - 1) = r * (S 0 - Sinf) := by
      field_simp
    rw [heq] at hmul
    have hseedpos := mul_pos hr hseed
    have htotal' : 1 - Sinf - R 0 = S 0 - Sinf + (E 0 + I 0) := by linarith
    rw [htotal'] at hlog
    nlinarith only [hlog, hbound, hmul, hseedpos]
  have hprod : Sinf * Real.exp (-r * Sinf) =
      S 0 * Real.exp (-r * (1 - R 0)) := by
    calc
      Sinf * Real.exp (-r * Sinf) =
          S 0 * (Real.exp (-r * (1 - Sinf - R 0)) * Real.exp (-r * Sinf)) := by
        rw [← mul_assoc, ← hfinal]
      _ = S 0 * Real.exp (-r * (1 - R 0)) := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hmap : (-r * Sinf) * Real.exp (-r * Sinf) =
      -S 0 * r * Real.exp (-r * (1 - R 0)) := by
    calc
      (-r * Sinf) * Real.exp (-r * Sinf) = -r * (Sinf * Real.exp (-r * Sinf)) := by
        ring
      _ = -S 0 * r * Real.exp (-r * (1 - R 0)) := by rw [hprod]; ring
  have hW : MetaMathlibExt.lambertW (-S 0 * r * Real.exp (-r * (1 - R 0))) =
      -r * Sinf := by
    rw [← hmap]
    exact MetaMathlibExt.lambertW_mul_exp_self (by linarith)
  have hsW : Sinf = -(1 / r) *
      MetaMathlibExt.lambertW (-S 0 * r * Real.exp (-r * (1 - R 0))) := by
    rw [hW]
    field_simp [hr.ne']
  have hrW : Rinf = 1 + (1 / r) *
      MetaMathlibExt.lambertW (-S 0 * r * Real.exp (-r * (1 - R 0))) := by
    rw [hremoved, hsW]
    ring
  refine ⟨?_, hremoved, hfinal, hsW, hrW, hpos⟩
  intro t ht
  have hSt : 0 < S t := (hsol.susceptible_pos_iff ht).2 hS₀
  have h := congrArg Real.log (hsol.susceptible_mul_exp_eq hγ.ne' ht)
  rw [div_one, div_one, Real.log_mul hSt.ne' (Real.exp_ne_zero _),
    Real.log_mul hS₀.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at h
  rw [Real.log_div hSt.ne' hS₀.ne']
  dsimp only [r] at *
  linarith

end Domains.Biology.Epidemiology.SEIRFinalSize
