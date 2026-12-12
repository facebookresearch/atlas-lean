/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRFinalSize

/-!
# Tests of the SEIR Lambert-W final size

A purely latent seed with reproduction number two and an infectious seed with reproduction
number one half and positive initial removed mass give the explicit susceptible and removed
limits, positive final susceptibility, and logarithmic conservation identity.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Appendix,
equations (5)–(17), https://doi.org/10.1007/s00466-020-01880-8.
-/

namespace DomainsTest.Biology.Epidemiology.SEIRFinalSize

open Filter MathlibExt.Biology.Epidemiology.SEIR
open scoped Topology

private theorem latent_seed :
    ∃ S E I R : ℝ → ℝ, IsSolution 2 1 1 1 S E I R ∧
      S 0 = 99 / 100 ∧ E 0 = 1 / 100 ∧ I 0 = 0 ∧ R 0 = 0 ∧
      Tendsto S atTop (𝓝 (-(1 / 2) *
        MetaMathlibExt.lambertW (-(99 / 50) * Real.exp (-2)))) ∧
      Tendsto R atTop (𝓝 (1 + (1 / 2) *
        MetaMathlibExt.lambertW (-(99 / 50) * Real.exp (-2)))) ∧
      0 < -(1 / 2) * MetaMathlibExt.lambertW (-(99 / 50) * Real.exp (-2)) ∧
      ∀ t : ℝ, 0 ≤ t → Real.log (S t / (99 / 100)) = -2 * R t := by
  obtain ⟨S, E, I, R, hsol, hS, hE, hI, hR, _⟩ :=
    exists_isSolution_simplex (β := 2) (σ := 1) (γ := 1) (N := 1)
      (S₀ := 99 / 100) (E₀ := 1 / 100) (I₀ := 0) (R₀ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s, q, hs, he, hi, hq, _⟩ := hsol.tendsto_final_size
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hS]) (by norm_num [hE]) (by norm_num [hI]) (by norm_num [hR])
  obtain ⟨hlog, _, _, hsW, hqW, hpos⟩ :=
    Domains.Biology.Epidemiology.SEIRFinalSize.final_size_lambertW 2 1 1 S E I R hsol
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [hS])
      (by norm_num [hE]) (by norm_num [hI]) (by norm_num [hR])
      (by norm_num [hS, hE, hI, hR]) (by norm_num [hE, hI]) s q hs he hi hq
  have hsformula : s = -(1 / 2) *
      MetaMathlibExt.lambertW (-(99 / 50) * Real.exp (-2)) := by
    convert hsW using 1
    norm_num [hS, hR]
  have hqformula : q = 1 + (1 / 2) *
      MetaMathlibExt.lambertW (-(99 / 50) * Real.exp (-2)) := by
    convert hqW using 1
    norm_num [hS, hR]
  refine ⟨S, E, I, R, hsol, hS, hE, hI, hR, hsformula ▸ hs, hqformula ▸ hq,
    hsformula ▸ hpos, ?_⟩
  intro t ht
  simpa [hS, hR] using hlog t ht

private theorem infectious_seed_with_removed :
    ∃ S E I R : ℝ → ℝ, IsSolution (1 / 2) 2 1 1 S E I R ∧
      S 0 = 7 / 10 ∧ E 0 = 0 ∧ I 0 = 1 / 10 ∧ R 0 = 1 / 5 ∧
      Tendsto S atTop (𝓝 (-2 *
        MetaMathlibExt.lambertW (-(7 / 20) * Real.exp (-(2 / 5))))) ∧
      Tendsto R atTop (𝓝 (1 + 2 *
        MetaMathlibExt.lambertW (-(7 / 20) * Real.exp (-(2 / 5))))) ∧
      0 < -2 * MetaMathlibExt.lambertW (-(7 / 20) * Real.exp (-(2 / 5))) ∧
      ∀ t : ℝ, 0 ≤ t → Real.log (S t / (7 / 10)) = -(1 / 2) * (R t - 1 / 5) := by
  obtain ⟨S, E, I, R, hsol, hS, hE, hI, hR, _⟩ :=
    exists_isSolution_simplex (β := 1 / 2) (σ := 2) (γ := 1) (N := 1)
      (S₀ := 7 / 10) (E₀ := 0) (I₀ := 1 / 10) (R₀ := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s, q, hs, he, hi, hq, _⟩ := hsol.tendsto_final_size
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hS]) (by norm_num [hE]) (by norm_num [hI]) (by norm_num [hR])
  obtain ⟨hlog, _, _, hsW, hqW, hpos⟩ :=
    Domains.Biology.Epidemiology.SEIRFinalSize.final_size_lambertW (1 / 2) 2 1 S E I R hsol
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [hS])
      (by norm_num [hE]) (by norm_num [hI]) (by norm_num [hR])
      (by norm_num [hS, hE, hI, hR]) (by norm_num [hE, hI]) s q hs he hi hq
  have hsformula : s = -2 *
      MetaMathlibExt.lambertW (-(7 / 20) * Real.exp (-(2 / 5))) := by
    convert hsW using 1
    norm_num [hS, hR]
  have hqformula : q = 1 + 2 *
      MetaMathlibExt.lambertW (-(7 / 20) * Real.exp (-(2 / 5))) := by
    convert hqW using 1
    norm_num [hS, hR]
  refine ⟨S, E, I, R, hsol, hS, hE, hI, hR, hsformula ▸ hs, hqformula ▸ hq,
    hsformula ▸ hpos, ?_⟩
  intro t ht
  simpa [hS, hR] using hlog t ht

end DomainsTest.Biology.Epidemiology.SEIRFinalSize
