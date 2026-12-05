/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.ProductMeasure

/-! # Critical fitness in the Guiol–Machado–Schinazi species survival model -/

@[expose] public section

namespace WantedExt.Biology.CriticalFitnessLILWanted

open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval

/-- At each step, coordinate `0` chooses birth or death and coordinate `1` supplies
the newborn fitness. Species are identified by their birth step. -/
abbrev Noise := (ℕ × Fin 2) → unitInterval

/-- Independent uniform `[0,1]` coordinates at every step. -/
noncomputable def noiseLaw : Measure Noise :=
  Measure.infinitePi (fun _ : ℕ × Fin 2 => (volume : Measure unitInterval))

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- Remove a species of minimum fitness, or leave an empty population empty.
Ties may be resolved arbitrarily; independent continuous fitnesses give ties probability zero. -/
noncomputable def removeLeastFit (s : Finset ℕ) (fitness : ℕ → ℝ) : Finset ℕ := by
  classical
  exact if hs : s.Nonempty then s.erase (s.exists_min_image fitness hs).choose else s

/-- The empty-start GMS population after `n` steps. A birth at step `n` adds species `n`
with fitness `u (n,1)`; a death removes the least fit living species. -/
noncomputable def population (p : ℝ) (u : Noise) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
      if (u (n, 0) : ℝ) < p then insert n (population p u n)
      else removeLeastFit (population p u n) (fun i => (u (i, 1) : ℝ))

/-- Number of living species with fitness strictly below `f` after `n` steps. -/
noncomputable def lowCount (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((population p u n).filter (fun i => (u (i, 1) : ℝ) < f)).card

/-- Number of living species with fitness at least `f` after `n` steps. -/
noncomputable def highCount (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((population p u n).filter (fun i => f ≤ (u (i, 1) : ℝ))).card

/-- Number of species with fitness at least `f` born during steps `0, …, n - 1`. -/
noncomputable def highBirths (p f : ℝ) (n : ℕ) (u : Noise) : ℕ := by
  classical
  exact ((Finset.range n).filter
    (fun i => (u (i, 0) : ℝ) < p ∧ f ≤ (u (i, 1) : ℝ))).card

/-- The critical fitness `q / p`, where `q = 1 - p`. -/
noncomputable def criticalFitness (p : ℝ) : ℝ := (1 - p) / p

/-- The real-valued difference `Bₙ - Rₙ` at critical fitness, counting actual fit deaths.
Death attempts on an empty population do not contribute. -/
noncomputable def fitLoss (p : ℝ) (n : ℕ) (u : Noise) : ℝ :=
  (highBirths p (criticalFitness p) n u : ℝ) -
    (highCount p (criticalFitness p) n u : ℝ)

/-- Critical low-population transition kernel: up and down each have probability `q`,
and holding has probability `1 - 2q`. Natural subtraction reflects downward steps at zero.
These are probabilities when `1/2 < p < 1`. -/
noncomputable def lowKernel (p : ℝ) : Kernel ℕ ℕ where
  toFun k := ENNReal.ofReal (1 - p) • Measure.dirac (k + 1) +
    ENNReal.ofReal (1 - p) • Measure.dirac (k - 1) +
    ENNReal.ofReal (2 * p - 1) • Measure.dirac k
  measurable' := measurable_of_countable _

/-- **Critical-fitness law of the iterated logarithm for the GMS model.**
Start with no species, as assumed throughout Section 1 of the source. At each step a birth
occurs with probability `p`, otherwise the least fit living species dies; empty populations
stay empty. All newborn fitnesses are independent uniform `[0,1]`, independent of the
birth/death decisions, as realized by `noiseLaw`. Assume `1/2 < p < 1`, so `q = 1 - p > 0`
and `f_c = q / p` lies in `(0,1)`.

At `f_c`, (1) the almost-sure limsup of `(Bₙ - Rₙ) / √(4qn log log n)` is `1`;
(2) `(Bₙ - Rₙ) / √(2qn)` converges in distribution to the absolute value of a standard
normal variable; (3) the low-population process is a recurrent Markov chain, and every
species born below `f_c` eventually dies almost surely. The Markov property specifies the
conditional law given the whole finite past; recurrence states infinitely many visits to
every state, in particular zero. Extinction means permanent absence after a finite time.
Real logarithms, square roots and division are totalized at small indices, which do not
affect the limits along `atTop`.

Source: I. Ben-Ari, A. Matzavinos and A. Roitershtein, "On a species survival model",
arXiv:1006.2585v1, Section 1, Theorem 1 and Section 2, Lemma 1,
https://doi.org/10.48550/arXiv.1006.2585.
Published in Electronic Communications in Probability 16 (2011), 226–233,
https://doi.org/10.1214/ecp.v16-1625. -/
public theorem_wanted criticalFitness_lil (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    (∀ᵐ u ∂noiseLaw,
      limsup (fun n : ℕ => fitLoss p n u /
        Real.sqrt (4 * (1 - p) * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1) ∧
    TendstoInDistribution
      (fun n u => fitLoss p n u / Real.sqrt (2 * (1 - p) * (n : ℝ)))
      atTop (fun x : ℝ => |x|) (fun _ => noiseLaw) (gaussianReal 0 1) ∧
    (IsMarkovKernel (lowKernel p) ∧
      (∀ n : ℕ, HasCondDistrib (lowCount p (criticalFitness p) (n + 1))
        (fun u => fun i : Fin (n + 1) => lowCount p (criticalFitness p) i.val u)
        ((lowKernel p).comap
          (fun h : Fin (n + 1) → ℕ => h ⟨n, Nat.lt_succ_self n⟩) (by fun_prop))
        noiseLaw) ∧
      (∀ᵐ u ∂noiseLaw, ∀ k N : ℕ, ∃ n ≥ N, lowCount p (criticalFitness p) n u = k) ∧
      (∀ᵐ u ∂noiseLaw, ∀ i : ℕ,
        (u (i, 0) : ℝ) < p → (u (i, 1) : ℝ) < criticalFitness p →
        ∃ N ≥ i + 1, ∀ n ≥ N, i ∉ population p u n))

end WantedExt.Biology.CriticalFitnessLILWanted
