/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.SignalStrengthening
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped Set

namespace MathlibExt.Economics.StrongBlackwellDominanceWanted

open Domains.Economics.SignalStrengthening

abbrev DecisionProblem (Ω : Type*) :=
  {A : Set (Ω → ℝ) // A.Nonempty ∧ IsCompact A}

noncomputable def sectionProbability (Ω : Type*) (s : Set (Ω × ℝ)) (ω : Ω) : ℝ :=
  MeasureTheory.volume.real {x : ℝ | (ω, x) ∈ s}

noncomputable def eventProbability (Ω : Type*) [Fintype Ω]
    (μ : Ω → ℝ) (s : Set (Ω × ℝ)) : ℝ :=
  ∑ ω, μ ω * sectionProbability Ω s ω

noncomputable def signalValue (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (D : DecisionProblem Ω) (π : Signal Ω) : ℝ :=
  ∑ s ∈ π.realizations,
    sSup ((fun a : Ω → ℝ => ∑ ω, μ ω * sectionProbability Ω s ω * a ω) '' D.val)

def valueDominates (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (𝒟 : Set (DecisionProblem Ω)) (π π' : Signal Ω) : Prop :=
  ∀ D ∈ 𝒟, signalValue Ω μ D π' ≤ signalValue Ω μ D π

def blackwellDominates (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) : Signal Ω → Signal Ω → Prop :=
  valueDominates Ω μ Set.univ

def IsDiscriminating (Ω : Type*) (𝒟 : Set (DecisionProblem Ω)) : Prop :=
  ∀ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ → ∃ D ∈ 𝒟,
    ¬ ∃ a ∈ D.val, IsMaxOn (fun b => b ω₁) D.val a ∧
      IsMaxOn (fun b => b ω₂) D.val a

def revealOrRefine (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (π π' : Signal Ω) : Prop :=
  ∀ s ∈ π.realizations, 0 < eventProbability Ω μ s →
    Set.Subsingleton {ω : Ω | 0 < sectionProbability Ω s ω} ∨
      ∃ s' ∈ π'.realizations, eventProbability Ω μ (s \ s') = 0

/-- **Strong Blackwell dominance is reveal-or-refine.** On a nonempty finite state space,
fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use Lebesgue measure
on `[0, 1]` conditional on each state. A decision problem is a nonempty compact set
`A ⊆ (Ω → ℝ)` of payoff vectors: this represents compact action spaces with utilities
continuous in the action, by taking their payoff-vector image. Its signal value is
`∑ s ∈ π.realizations, max a ∈ A, ∑ ω, μ ω * p(s | ω) * a ω`, with the maximum written
as `sSup`; null realizations contribute zero. A class is discriminating if each pair of
distinct states has a problem in the class with no action optimal at both states.

Write `V_𝒟` for value dominance in every problem in `𝒟`, and `B` for value dominance in
all decision problems. A signal reveals-or-refines another if every positive-probability
realization either has positive conditional probability in at most one state or is contained
in a realization of the other signal modulo a `μ`-null set. For every discriminating class,
`strengthening V_𝒟` is exactly reveal-or-refine; in particular `strengthening B` is this
same relation. If reveal-or-refine fails, there is an auxiliary signal `πh` with
`π.join πh = πh` such that `π'.join πh` has strictly higher value than `πh` in some problem
in the class and at least its value in every decision problem. Join equality is literal.

Source: B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
American Economic Review 114(9) (2024), 2981–3006,
https://doi.org/10.1257/aer.20230430: Section II.B, Theorem 1 (p. 2987) and the
strengthened converse following its proof (p. 2988); Section IV, Theorem 1′ (p. 2994). -/
theorem_wanted strongBlackwellDominance_iff_revealOrRefine
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ (𝒟 : Set (DecisionProblem Ω)), IsDiscriminating Ω 𝒟 →
      (∀ π π' : Signal Ω,
        strengthening Ω (valueDominates Ω μ 𝒟) π π' ↔ revealOrRefine Ω μ π π') ∧
      (∀ π π' : Signal Ω, ¬ revealOrRefine Ω μ π π' →
        ∃ πh : Signal Ω, Signal.join Ω π πh = πh ∧
          (∃ D ∈ 𝒟, signalValue Ω μ D πh <
            signalValue Ω μ D (Signal.join Ω π' πh)) ∧
          (∀ D : DecisionProblem Ω, signalValue Ω μ D πh ≤
            signalValue Ω μ D (Signal.join Ω π' πh)))) ∧
    strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ

end MathlibExt.Economics.StrongBlackwellDominanceWanted
