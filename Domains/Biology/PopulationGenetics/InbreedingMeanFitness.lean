/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean fitness is linear in the inbreeding coefficient

At a biallelic locus with genotype frequencies `p² + F p q`, `2 p q (1 - F)` and `q² + F p q`, the
population mean of genotype values is linear in the inbreeding coefficient `F`, with slope
`-p q (2 w_Aa - w_AA - w_aa)` (`meanFitness_inbreeding`).

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section V.14, equation (V-48).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.InbreedingMeanFitness

/-- **Mean fitness is linear in the inbreeding coefficient.** At a biallelic locus with allele
frequency `p` (`q = 1 - p`), let the genotypes `AA`, `Aa`, `aa` have frequencies
`p² + F p q`, `2 p q (1 - F)`, `q² + F p q` and values `w_AA`, `w_Aa`, `w_aa`, so that the
population mean is
`w̄(F) = (p² + F p q) w_AA + 2 p q (1 - F) w_Aa + (q² + F p q) w_aa`. Then:

1. `w̄(F) = w̄(0) - F p q (2 w_Aa - w_AA - w_aa)`;
2. for `0 < p < 1` and `F > 0`, `w̄(F) < w̄(0)` exactly when `w_Aa > (w_AA + w_aa) / 2`;
3. with Falconer's genotypic values `a`, `d`, `-a`, `w̄(0) - w̄(F) = 2 p q d F`;
4. with fitnesses `1`, `1 - h s`, `1 - s`, `w̄(F) = w̄(0) - F p q s (1 - 2 h)`, and for
   `0 < p < 1`, `F > 0` and `s > 0`, `w̄(F) < w̄(0)` exactly when `h < 1/2`.

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section V.14 "The Effects of Inbreeding", equation (V-48). -/
public theorem meanFitness_inbreeding (p : ℝ) :
    let w : ℝ → ℝ → ℝ → ℝ → ℝ := fun F wAA wAa waa =>
      (p ^ 2 + F * p * (1 - p)) * wAA + 2 * p * (1 - p) * (1 - F) * wAa +
        ((1 - p) ^ 2 + F * p * (1 - p)) * waa
    (∀ F wAA wAa waa : ℝ,
      w F wAA wAa waa = w 0 wAA wAa waa - F * p * (1 - p) * (2 * wAa - wAA - waa)) ∧
    (∀ F wAA wAa waa : ℝ, 0 < p → p < 1 → 0 < F →
      (w F wAA wAa waa < w 0 wAA wAa waa ↔ (wAA + waa) / 2 < wAa)) ∧
    (∀ F a d : ℝ, w 0 a d (-a) - w F a d (-a) = 2 * p * (1 - p) * d * F) ∧
    (∀ F h s : ℝ,
      w F 1 (1 - h * s) (1 - s) = w 0 1 (1 - h * s) (1 - s) - F * p * (1 - p) * s * (1 - 2 * h) ∧
      (0 < p → p < 1 → 0 < F → 0 < s →
        (w F 1 (1 - h * s) (1 - s) < w 0 1 (1 - h * s) (1 - s) ↔ h < 1 / 2))) := by
  intro w
  have hlin : ∀ F wAA wAa waa : ℝ,
      w F wAA wAa waa = w 0 wAA wAa waa - F * p * (1 - p) * (2 * wAa - wAA - waa) := by
    intro F wAA wAa waa
    simp only [w]
    ring
  refine ⟨hlin, ?_, ?_, ?_⟩
  · intro F wAA wAa waa hp0 hp1 hF
    have hk : 0 < F * p * (1 - p) := by
      have : 0 < 1 - p := by linarith
      positivity
    rw [hlin F wAA wAa waa]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · intro F a d
    rw [hlin F a d (-a)]
    ring
  · intro F h s
    refine ⟨by rw [hlin]; ring, fun hp0 hp1 hF hs => ?_⟩
    have hk : 0 < F * p * (1 - p) * s := by
      have : 0 < 1 - p := by linarith
      positivity
    rw [hlin F 1 (1 - h * s) (1 - s)]
    constructor
    · intro hlt
      nlinarith
    · intro hlt
      nlinarith

end Domains.Biology.PopulationGenetics.InbreedingMeanFitness
