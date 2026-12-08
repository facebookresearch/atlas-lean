/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Markov sources for finite and infinite words

A stochastic row draws a letter jointly with the next hidden state. In an infinite source,
the sequence of those pairs is a Markov trajectory, observed through its letter projection.
In a terminating source, `none` is the stop outcome: terminal destinations can be merged since
nothing after the first visit to one is observed. In particular, a complete word and the
cylinder with the same prefix use different terminal factors.

Source: J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over
Markov chains*, arXiv:1908.04625v2, §2.1 and Theorem 6.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory ProbabilityTheory MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

variable {α S : Type*} [Fintype α] [Fintype S]

/-- Sum of path products for the specified letters, with a payoff at the last state: the empty word
from $s$ has mass $\mathrm{last}(s)$, and the word $a w$ from $s$ has mass
$\sum_t \mathrm{edge}(s, a, t)\,\mathrm{pathMass}(w, t)$. -/
noncomputable def pathMass (edge : S → α → S → ℝ≥0∞) (last : S → ℝ≥0∞) :
    List α → S → ℝ≥0∞
  | [], s => last s
  | a :: w, s => ∑ t, edge s a t * pathMass edge last w t

/-- A finite-state stochastic source of infinite words. `PMF` allows arbitrary real
probabilities; normalization implies that each entry is finite and at most one. -/
structure MarkovSource (α S : Type*) [Fintype α] [Fintype S] where
  initial : S
  row : S → PMF (α × S)

namespace MarkovSource

variable (M : MarkovSource α S)

/-- Every transition probability $\mathrm{row}(s)(a, t)$ is a nonnegative rational number.
Rationality of the transition probabilities is optional in the mathematical model. -/
def IsRational : Prop := ∀ s a t, ∃ q : ℚ≥0, M.row s (a, t) = (q : ℝ≥0∞)

/-- Mass of reading the prefix `w` from the initial state, summing over every possible last state:
`pathMass` with edge weights $\mathrm{row}(s)(a, t)$ and payoff $1$ at every last state, started at
`initial`. -/
noncomputable def prefixMass (w : List α) : ℝ≥0∞ :=
  pathMass (fun s a t => M.row s (a, t)) (fun _ => 1) w M.initial

section Law
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The Markov state after an emission records the emitted letter and its destination.
Consequently the next row depends only on the second component. -/
noncomputable def emissionKernel : Kernel (α × S) (α × S) :=
  ⟨fun e => (M.row e.2).toMeasure, measurable_of_countable _⟩

instance : IsMarkovKernel M.emissionKernel := ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- Law of the observed stream. Coordinate zero is drawn from the row at the initial state,
so no dummy initial letter is observed. -/
noncomputable def wordLaw : Measure (ℕ → α) :=
  (markovChainMeasure M.emissionKernel (M.row M.initial).toMeasure).map
    (fun (p : ℕ → α × S) i => (p i).1)

instance : IsProbabilityMeasure M.wordLaw := by unfold wordLaw; infer_instance

end Law
end MarkovSource

/-- A terminating source in first-hit form. A letter always leads to a live state and only
`none` stops. Reachability asks for some positive-probability finite path to a positive stop
row from each live state, not for a pre-normalized law on complete words. An initially
terminal state, when present, generates the empty word with certainty. -/
structure StoppingSource (α S : Type*) [Fintype α] [Fintype S] where
  initial : Option S
  row : S → PMF (Option (α × S))
  reachesStop : ∀ s, ∃ t, Relation.ReflTransGen
    (fun i j => ∃ a, 0 < row i (some (a, j))) s t ∧ 0 < row t none

namespace StoppingSource

variable (M : StoppingSource α S)

/-- Every entry $\mathrm{row}(s)(e)$ is a nonnegative rational number; this covers both the
probabilities of emitting letters ($e = \mathrm{some}(a, t)$) and of stopping ($e = \mathrm{none}$).
-/
def IsRational : Prop := ∀ s e, ∃ q : ℚ≥0, M.row s e = (q : ℝ≥0∞)

/-- First-hit mass of exactly `w`, including the final stop; not the mass of all extensions. -/
noncomputable def wordMass (w : List α) : ℝ≥0∞ :=
  match M.initial with
  | none => if w = [] then 1 else 0
  | some s => pathMass (fun i a j => M.row i (some (a, j))) (fun i => M.row i none) w s

/-- The discrete measure on complete words, built from their path masses. -/
noncomputable def wordLaw [MeasurableSpace (List α)] : Measure (List α) :=
  Measure.sum fun w => M.wordMass w • Measure.dirac w

/-- A singleton of the finite-word law has its first-hit mass. -/
@[simp] theorem wordLaw_singleton [MeasurableSpace (List α)] [MeasurableSingletonClass (List α)]
    (w : List α) : M.wordLaw {w} = M.wordMass w := by
  classical
  simp [wordLaw, Measure.sum_apply, Set.indicator_apply, eq_comm]

/-- Uniform letter-or-stop draws, with a single live state. -/
noncomputable def uniform (α : Type*) [Fintype α] : StoppingSource α Unit where
  initial := some ()
  row _ := PMF.ofFintype (fun _ => (Fintype.card (Option (α × Unit)) : ℝ≥0∞)⁻¹) (by
    simp [nsmul_eq_mul, ENNReal.mul_inv_cancel])
  reachesStop s := ⟨s, .refl, by simp [PMF.ofFintype_apply]⟩

/-- Under uniform letter-or-stop draws a word `w` has first-hit mass $(|\alpha| + 1)^{-(|w| + 1)}$;
the extra inverse factor pays for the stop, even when `w` has no letters. -/
theorem uniform_wordMass (w : List α) :
    (uniform α).wordMass w = ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ ^ (w.length + 1) := by
  change pathMass _ _ w () = _
  induction w with
  | nil => simp [pathMass, uniform, PMF.ofFintype_apply]
  | cons a w ih =>
    simpa [pathMass, uniform, PMF.ofFintype_apply, pow_succ, mul_comm, mul_assoc] using
      congrArg (fun x : ℝ≥0∞ => ((Fintype.card α : ℝ≥0∞) + 1)⁻¹ * x) ih

/-- The uniform finite-word measure is normalized: summing over all words of length `n`
gives a geometric length law, not a uniform distribution on the countably many words. -/
instance uniform_isProbabilityMeasure [MeasurableSpace (List α)] :
    IsProbabilityMeasure (uniform α).wordLaw := by
  classical
  constructor
  simp only [wordLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  let k : ℝ≥0∞ := Fintype.card α
  let p : ℝ≥0∞ := (k + 1)⁻¹
  change (∑' w : List α, (uniform α).wordMass w) = 1
  calc
    _ = ∑' y : (Σ n, Fin n → α), (uniform α).wordMass (List.ofFn y.2) :=
      (List.equivSigmaTuple.symm.tsum_eq _).symm
    _ = ∑' n : ℕ, (k * p) ^ n * p := by
      rw [tsum_sigma']
      congr 1 with n
      simp [uniform_wordMass, tsum_fintype, nsmul_eq_mul, k, p, mul_pow, pow_succ, mul_assoc]
    _ = (1 - k * p)⁻¹ * p := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ = 1 := by
      have h : k + 1 ≠ ⊤ := by simp [k]
      have hp : p ≠ 0 := ENNReal.inv_ne_zero.mpr h
      have hp' : p ≠ ⊤ := by simp [p]
      have hone : k * p + p = 1 := by
        simpa only [add_mul, one_mul] using
          (ENNReal.mul_inv_cancel (by simp : k + 1 ≠ 0) h)
      have hsub : 1 - k * p = p := by
        rw [← hone, ENNReal.add_sub_cancel_left (ENNReal.mul_ne_top (by simp [k]) hp')]
      rw [hsub, ENNReal.inv_mul_cancel hp hp']

end StoppingSource

end Cslib.Automata.WordProbability
