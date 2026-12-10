/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Selection coefficient from a pairwise competition assay

For two strains with positive abundances at every generation and constant positive fitnesses
with ratio $e^s$, assume the abundance ratio is multiplied by the fitness ratio each generation.
The log abundance ratio is then affine in the generation count with slope $s$; at every positive
count, $s$ is the log fold change divided by that count. This is an identity for the exact
trajectory, not a statement about fitting a slope to noisy observations.

## References

* Erik Gullberg, Sha Cao, Otto G. Berg, Carolina Ilbäck, Linus Sandegren, Diarmaid Hughes,
  and Dan I. Andersson, *Selection of Resistant Bacteria at Very Low Antibiotic Concentrations*,
  PLoS Pathogens 7(7) (2011), e1002158, Results (p. 2) and Materials and Methods,
  “Competition experiments” (p. 8). <https://doi.org/10.1371/journal.ppat.1002158>
* Daniel E. Dykhuizen, *Experimental Studies of Natural Selection in Bacteria*, Annual Review of
  Ecology and Systematics 21 (1990), 373–398, cited by Gullberg et al. for the log-ratio formula
  (reference 30). <https://doi.org/10.1146/annurev.es.21.110190.002105>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.PairwiseCompetition

/-- In serial batch competition between two asexual strains, let `N_R t` and `N_S t` be
positive abundances at every generation `t : ℕ`. Assume constant, positive individual
fitnesses `w_R` and `w_S`, with frequency-independent relative fitness
`w_R / w_S = exp s`. Assume the abundance-ratio trajectory satisfies, at every generation,
`N_R (t + 1) / N_S (t + 1) = (w_R / w_S) * (N_R t / N_S t)`.
Then the logarithm of the resistant-to-susceptible abundance ratio is linear in the generation
count, with slope `s`. At every positive generation count, `s` is the logarithm of the ratio's
fold change from its initial value, divided by the generation count.

Source: E. Gullberg et al., *Selection of resistant bacteria at very low antibiotic
concentrations*, PLoS Pathogens 7 (2011), e1002158, Results and Materials and Methods,
"Competition experiments", https://doi.org/10.1371/journal.ppat.1002158. -/
public theorem selection_coefficient_pairwise_competition
    (N_R N_S : ℕ → ℝ) (w_R w_S s : ℝ)
    (hR : ∀ t, 0 < N_R t) (hS : ∀ t, 0 < N_S t)
    (hwR : 0 < w_R) (hwS : 0 < w_S)
    (hfitness : w_R / w_S = Real.exp s)
    (hselection : ∀ t, N_R (t + 1) / N_S (t + 1) =
      (w_R / w_S) * (N_R t / N_S t)) :
    ∀ t : ℕ,
      Real.log (N_R t / N_S t) = Real.log (N_R 0 / N_S 0) + s * (t : ℝ) ∧
      (0 < t → s = Real.log ((N_R t / N_S t) / (N_R 0 / N_S 0)) / (t : ℝ)) := by
  let R (t : ℕ) := N_R t / N_S t
  have hpos (t : ℕ) : 0 < R t := div_pos (hR t) (hS t)
  have hstep (t : ℕ) : R (t + 1) = (w_R / w_S) * R t := hselection t
  have hlog (t : ℕ) : Real.log (R t) = Real.log (R 0) + s * (t : ℝ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hstep, Real.log_mul (div_pos hwR hwS).ne' (hpos t).ne', hfitness, Real.log_exp, ih,
        Nat.cast_succ]
      ring
  intro t
  refine ⟨hlog t, fun ht ↦ ?_⟩
  change s = Real.log (R t / R 0) / (t : ℝ)
  rw [Real.log_div (hpos t).ne' (hpos 0).ne', hlog t]
  apply (eq_div_iff (Nat.cast_pos.mpr ht : (0 : ℝ) < t).ne').2
  ring

end Domains.Biology.PopulationGenetics.PairwiseCompetition
