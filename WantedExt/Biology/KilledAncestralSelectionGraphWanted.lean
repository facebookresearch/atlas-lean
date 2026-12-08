/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.MoranGraphicalRepresentationWanted
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Killed ancestral selection graph

The diffusion-limit graph and its backward-time line-counting chain.
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open WantedExt.Biology.MoranGraphicalRepresentationWanted (Channel)

/-- `some k` records `k` ancestral lines; `none` is the cemetery state `Δ`. -/
abbrev State := Option ℕ

instance : MeasurableSpace State := ⊤

/-- Event rates on the current `k` lines. Neutral channels with `i < j` index unordered
pairs; diagonal selective channels index branching lines; mutation channels index pruning
and killing marks. These are diffusion parameters, rather than finite Moran channel rates. -/
noncomputable def ancestralChannelRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (k : ℕ) :
    Channel k → ℝ≥0
  | .neutral i j => if i < j then 1 else 0
  | .selective i j => if i = j then σ else 0
  | .mutation _ a => ϑ * ν a

/-- The line count after an ancestral event. A type-`0` mark kills the whole process;
a type-`1` mark removes one line. Line indices are renewed after each event. -/
def ancestralTarget (k : ℕ) : Channel k → State
  | .neutral _ _ => some (k - 1)
  | .selective _ _ => some (k + 1)
  | .mutation _ a => if a = 0 then none else some (k - 1)

/-- Off-diagonal jump rates, with no exits from the cemetery state and no self-jumps. -/
noncomputable def jumpRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (x y : State) : ℝ≥0 := by
  classical
  exact if x = y then 0 else
    match x with
    | none => 0
    | some k => ∑ e : Channel k,
        if ancestralTarget k e = y then ancestralChannelRate σ ϑ ν k e else 0

/-- The sum of ancestral event rates at a line count. -/
noncomputable def totalRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ∑ e : Channel k, ancestralChannelRate σ ϑ ν k e

/-- Joint law of a holding duration and the next count: an exponential clock independent
of a rate-weighted event target. At zero exit rate, rate-one clocks with self-loops represent
an absorbing path; their clock rate is not an exit rate. -/
noncomputable def stepLaw (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) :
    State → Measure (ℝ × State)
  | none => (expMeasure 1).prod (Measure.dirac none)
  | some k =>
      if totalRate σ ϑ ν k = 0 then
        (expMeasure 1).prod (Measure.dirac (some k))
      else
        (expMeasure (totalRate σ ϑ ν k)).prod
          (∑ e : Channel k,
            ((ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k) •
              Measure.dirac (ancestralTarget k e))

/-- Successive holding durations and next counts. -/
abbrev JumpStream := ℕ → ℝ × State

/-- The count before the `j`th holding duration, starting from the sample size `n`. -/
def embeddedState (n : ℕ) (ω : JumpStream) : ℕ → State
  | 0 => some n
  | j + 1 => (ω j).2

/-- Backward time of the `j`th event, with event zero at the sampling time. -/
noncomputable def jumpTime (ω : JumpStream) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (ω i).1

/-- Right-continuous reading of the jump stream at backward time `r`. Infinite event
counts are totalized to zero; the wanted law excludes them on bounded time intervals. -/
noncomputable def lineCount (n : ℕ) (ω : JumpStream) (r : ℝ≥0) : State :=
  embeddedState n ω {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}.ncard

/-- **Killed ancestral selection graph in the diffusion limit of the two-type Moran model.**
The backward-time law for a sample of `n` individuals, bundled with its defining conditions.
It starts with `n` lines. Each line branches at rate `σ`, is pruned at rate `ϑ ν₁`, and
kills the whole process at rate `ϑ ν₀`; each unordered pair coalesces at rate `1`.
The count takes values in `ℕ ∪ {Δ}`, with both `0` and `Δ` absorbing. Its rates are
`k σ`, `k.choose 2 + k ϑ ν₁`, and `k ϑ ν₀`, with no other jumps.
The predecessor rate at zero is zero, rather than a self-transition.

The conditional integral identity specifies the Markov jump-and-hold law given every finite
history: holding times are exponential and independent of the next event target conditional
on the current count. Positive durations and divergence of event times ensure nonexplosion;
measurable chronological reading gives the continuous-time chain. Rate-one self-loops at
zero exit rate only pad the stream.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 4, Definition 1 and
equation (6); numbering as in arXiv:1710.08209v1, pp. 8–10. We follow equation (6)'s
unordered-pair rate `k(k - 1)/2`, despite the ordered-pair wording in Definition 1. -/
public def_wanted killedAncestralSelectionGraph (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) (n : ℕ) :
    {P : Measure JumpStream //
      (∀ k : ℕ,
        jumpRate σ ϑ ν (some k) (some (k + 1)) = k * σ ∧
        jumpRate σ ϑ ν (some k) (some (k - 1)) =
          (k.choose 2 : ℝ≥0) + k * ϑ * ν 1 ∧
        jumpRate σ ϑ ν (some k) none = k * ϑ * ν 0 ∧
        ∀ y : State, y ≠ some (k + 1) → y ≠ some (k - 1) → y ≠ none →
          jumpRate σ ϑ ν (some k) y = 0) ∧
      (∀ y : State, jumpRate σ ϑ ν (some 0) y = 0 ∧ jumpRate σ ϑ ν none y = 0) ∧
      IsProbabilityMeasure P ∧
      (∀ j : ℕ, ∀ A : Set (Fin j → ℝ × State), MeasurableSet A →
        ∀ B : Set (ℝ × State), MeasurableSet B →
          P {ω | (fun i : Fin j => ω i) ∈ A ∧ ω j ∈ B} =
            ∫⁻ ω in {ω | (fun i : Fin j => ω i) ∈ A},
              stepLaw σ ϑ ν (embeddedState n ω j) B ∂P) ∧
      (∀ r : ℝ≥0, Measurable (fun ω => lineCount n ω r)) ∧
      (∀ᵐ ω ∂P,
        (∀ j, 0 < (ω j).1) ∧ Tendsto (jumpTime ω) atTop atTop ∧
        (∀ r : ℝ≥0, {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}.Finite) ∧
        lineCount n ω 0 = some n ∧
        ∀ r s : ℝ≥0, r ≤ s →
          (lineCount n ω r = some 0 → lineCount n ω s = some 0) ∧
          (lineCount n ω r = none → lineCount n ω s = none))}

end WantedExt.Biology.KilledAncestralSelectionGraphWanted
