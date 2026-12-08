/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Probability.ConditionalProbability
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Neutral clonal drift in a one-dimensional stem-cell niche -/

@[expose] public section

namespace WantedExt.Biology.NeutralClonalDriftWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Clone-size generator: endpoints absorb; each interior size jumps up and down at rate `r`. -/
def cloneSizeRateMatrix (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => if h : 0 < i.val ∧ i.val < N then
    let up : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    let down : Fin (N + 1) := ⟨i.val - 1, by omega⟩
    (if j = up then r else 0) + (if j = down then r else 0) -
      (if j = i then 2 * r else 0)
  else 0

/-- The clone-size generator is a rate matrix when the cell division rate is positive. -/
theorem cloneSizeRateMatrix_isRateMatrix (N : ℕ) (r : ℝ) (hr : 0 < r) :
    IsRateMatrix (cloneSizeRateMatrix N r) := by
  constructor
  · intro i j hij
    by_cases h : 0 < i.val ∧ i.val < N
    · rw [cloneSizeRateMatrix, dite_eq_left h]
      dsimp only
      rw [ite_eq_right (Ne.symm hij), sub_zero]
      split_ifs <;> linarith
    · rw [cloneSizeRateMatrix, dite_eq_right h]
  · intro i
    by_cases h : 0 < i.val ∧ i.val < N
    · simp only [cloneSizeRateMatrix, dite_eq_left h]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    · simp only [cloneSizeRateMatrix, dite_eq_right h, Finset.sum_const_zero]

/-- Independent jump maps and exponential clocks driving the finite-state CTMC. -/
abbrev CloneNoise (N : ℕ) := ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ

/-- Law of the noise driving the clone-size walk, for `r > 0`: an i.i.d. sequence of steps
`(ξ, E)` on `CloneNoise N`, where `ξ : Fin (N + 1) → Fin (N + 1)` has independent coordinates,
`ξ k` distributed as row `k` of the jump matrix of `cloneSizeRateMatrix N r` (`k - 1` or `k + 1`
with probability `1/2` each for `0 < k < N`, and `ξ k = k` for `k = 0` and `k = N`), and `E` is
an independent rate-1 exponential clock. -/
noncomputable def cloneLaw (N : ℕ) (r : ℝ) (hr : 0 < r) : Measure (CloneNoise N) :=
  ctmcInputMeasure (cloneSizeRateMatrix_isRateMatrix N r hr)

/-- First time the clone size reaches extinction or fixation; infinity if neither is reached. -/
noncomputable def absorptionTime (N : ℕ) (r : ℝ) (k₀ : Fin (N + 1))
    (ω : CloneNoise N) : ℝ≥0∞ :=
  ctmcHittingTime (cloneSizeRateMatrix N r) k₀ {k | k.val = 0 ∨ k.val = N} ω

/-- Fixation at the finite absorption time. -/
def fixationEvent (N : ℕ) (r : ℝ) (k₀ : Fin (N + 1)) : Set (CloneNoise N) :=
  {ω | absorptionTime N r k₀ ω < ∞ ∧
    (ctmcPath (cloneSizeRateMatrix N r) k₀ ω
      (absorptionTime N r k₀ ω).toNNReal).val = N}

/-- In a periodic one-dimensional niche of `N ≥ 2` equipotent stem cells, each cell divides
independently at rate `r > 0`, replacing either nearest neighbour with probability `1/2`.
An initially contiguous labelled arc stays contiguous until extinction or monoclonal fixation.
Its size is therefore modelled by `cloneSizeRateMatrix`: the two interfaces give expansion
and contraction rates `r` each, with total exit rate `2 * r` and absorbing sizes `0` and `N`.
The CTMC starts deterministically at `k₀`, so conditioning on the initial size is built into
its path. For `0 < k₀ < N`, fixation has probability `k₀ / N`, absorption is almost surely
finite, the mean absorption time is `k₀ * (N - k₀) / (2 * r)`, and the conditional mean
fixation time is `(N² - k₀²) / (6 * r)`. Starting from one labelled cell gives
`(N² - 1) / (6 * r)`. Expectations use nonnegative extended integrals, and fixation uses
normalized event conditioning, retaining infinite times until finiteness is asserted.

Sources: C. Lopez-Garcia, A. M. Klein, B. D. Simons, and D. J. Winton,
"Intestinal Stem Cell Replacement Follows a Pattern of Neutral Drift", Science 330(6005)
(2010), 822–825, Supporting Online Material, https://doi.org/10.1126/science.1196236;
H. J. Snippert et al., "Intestinal Crypt Homeostasis Results from Neutral Competition
between Symmetrically Dividing Lgr5 Stem Cells", Cell 143(1) (2010), 134–144,
https://doi.org/10.1016/j.cell.2010.09.016; W. J. Ewens, Mathematical Population Genetics:
I. Theoretical Introduction, 2nd ed., Springer (2004), Ch. 2, §2.11,
https://doi.org/10.1007/978-0-387-21822-9. -/
public theorem_wanted neutral_clonal_drift (N : ℕ) (hN : 2 ≤ N) (r : ℝ) (hr : 0 < r)
    (k₀ : Fin (N + 1)) (hk₀ : 0 < k₀.val) (hkN : k₀.val < N) :
    cloneLaw N r hr (fixationEvent N r k₀) = ENNReal.ofReal ((k₀.val : ℝ) / N) ∧
    cloneLaw N r hr {ω | absorptionTime N r k₀ ω < ∞} = 1 ∧
    (∫⁻ ω, absorptionTime N r k₀ ω ∂cloneLaw N r hr) =
      ENNReal.ofReal ((k₀.val : ℝ) * ((N : ℝ) - k₀.val) / (2 * r)) ∧
    (∫⁻ ω, absorptionTime N r k₀ ω
      ∂cond (cloneLaw N r hr) (fixationEvent N r k₀)) =
      ENNReal.ofReal (((N : ℝ) ^ 2 - (k₀.val : ℝ) ^ 2) / (6 * r)) ∧
    (let one : Fin (N + 1) := ⟨1, by omega⟩
     (∫⁻ ω, absorptionTime N r one ω
       ∂cond (cloneLaw N r hr) (fixationEvent N r one)) =
       ENNReal.ofReal (((N : ℝ) ^ 2 - 1) / (6 * r)))

end WantedExt.Biology.NeutralClonalDriftWanted
