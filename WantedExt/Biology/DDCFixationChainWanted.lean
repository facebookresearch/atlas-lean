/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteMarkovChain
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace WantedExt.Biology.DDCFixationChainWanted

open MeasureTheory
open scoped BigOperators

/-- The two gene copies, labelled `0` and `1`. -/
abbrev Copy := Fin 2

/-- Each subfunction has a nonempty set of retaining copies. -/
abbrev State (z : ℕ) := Fin z → {s : Finset Copy // s.Nonempty}

def initialState (z : ℕ) : State z :=
  fun _ => ⟨Finset.univ, Finset.univ_nonempty⟩

def SoleCarrier {z : ℕ} (s : State z) (c : Copy) (j : Fin z) : Prop :=
  (s j).val = {c}

def Nonfunctionalized {z : ℕ} (s : State z) : Prop :=
  ∃ c : Copy, ∀ j : Fin z, c ∉ (s j).val

def Subfunctionalized {z : ℕ} (s : State z) : Prop :=
  ∀ c : Copy, ∃ j : Fin z, SoleCarrier s c j

def Resolved {z : ℕ} (s : State z) : Prop :=
  Nonfunctionalized s ∨ Subfunctionalized s

/-- Left: loss of one subfunction by one copy. Right: a coding-null mutation. -/
abbrev Mutation (z : ℕ) := (Fin z × Copy) ⊕ Copy

def Permitted {z : ℕ} (s : State z) (e : Mutation z) : Prop :=
  ¬Resolved s ∧ match e with
    | .inl (j, c) => c ∈ (s j).val ∧ ¬SoleCarrier s c j
    | .inr c => ∀ j : Fin z, ¬SoleCarrier s c j

/-- The carrier sets after mutation `e` in state `s`: the loss of subfunction `j` by copy `c`
removes `c` from the carrier set of `j` and leaves the other sets unchanged; a coding-null
mutation of copy `c` removes `c` from every carrier set. -/
def mutationResult {z : ℕ} (s : State z) (e : Mutation z) : Fin z → Finset Copy :=
  match e with
  | .inl (j, c) => fun k => if k = j then (s k).val.erase c else (s k).val
  | .inr c => fun k => (s k).val.erase c

def mutationRate {z : ℕ} (μ_r μ_c : ℝ) (e : Mutation z) : ℝ :=
  match e with
  | .inl _ => μ_r
  | .inr _ => μ_c

noncomputable def totalRate {z : ℕ} (μ_r μ_c : ℝ) (s : State z) : ℝ := by
  classical
  exact ∑ e : Mutation z, if Permitted s e then mutationRate μ_r μ_c e else 0

/-- The sum, over the mutation events permitted in state `s` whose result is the state `t`, of
their rates: `μ_r` for each subfunction loss and `μ_c` for each coding-null mutation. Distinct
events with the same destination are counted separately. -/
noncomputable def destinationRate {z : ℕ} (μ_r μ_c : ℝ) (s t : State z) : ℝ := by
  classical
  exact ∑ e : Mutation z,
    if Permitted s e ∧ (∀ j, mutationResult s e j = (t j).val)
    then mutationRate μ_r μ_c e else 0

noncomputable def transitionProbability {z : ℕ} (μ_r μ_c : ℝ)
    (s t : State z) : ℝ := by
  classical
  exact if Resolved s then (if s = t then 1 else 0)
    else destinationRate μ_r μ_c s t / totalRate μ_r μ_c s

/-- The discrete fixation-event chain of the duplication–degeneration–complementation
(DDC) model exists for any positive number of independently mutable subfunctions and
positive subfunction-loss and coding-null rates. Its states are exactly the nonempty
carrier-set tuples, indexed bijectively by a finite interval. It starts with both copies
retaining every subfunction, permits precisely the two mutation classes in `Permitted`,
and normalizes the sum of event rates into each destination by the positive total rate.
Both nonfunctionalization and subfunctionalization are absorbing. The coordinate process
on discrete path space realizes the chain, with its initial state fixed almost surely.
The labels `0` and `1` represent copies `1` and `2` in the sources.

Sources: A. Force et al., "Preservation of duplicate genes by complementary, degenerative
mutations", Genetics 151 (1999), 1531–1545, pp. 1533–1535, equation 1 and Figure 2,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability of
duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
pp. 461–466, Figures 1, 3 and 6, https://doi.org/10.1093/genetics/154.1.459. -/
public theorem_wanted fixationChain_exists (z : ℕ) (hz : 1 ≤ z)
    (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c) :
    ∃ (M : ℕ) (encode : State z ≃ Fin (M + 1)) (P : StochasticMatrix M)
      (μ : Measure (ℕ → Fin (M + 1)))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1)))),
      IsProbabilityMeasure μ ∧
      MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain
        (fun n ω => ω n) P ℱ μ ∧
      (∀ᵐ ω ∂μ, ω 0 = encode (initialState z)) ∧
      (∀ s : State z, ¬Resolved s → 0 < totalRate μ_r μ_c s) ∧
      (∀ (s : State z) (e : Mutation z), Permitted s e →
        ∀ j, (mutationResult s e j).Nonempty) ∧
      (∀ s t : State z, P.prob (encode s) (encode t) = transitionProbability μ_r μ_c s t)

end WantedExt.Biology.DDCFixationChainWanted
