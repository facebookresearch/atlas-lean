/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Regular safety properties
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.RegularSafetyPropertyWanted

def wordPrefix {α : Type*} (w : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => w i

def safePaths {S A AP : Type*} [Fintype S] [Fintype A]
    {αP Q : Type*} [Fintype αP] [Fintype Q]
    (M : MarkovDecisionProcessWanted.MDP S A AP) (s : S)
    (err : DFA αP Q) (proj : A → Option αP) :
    Set (MarkovDecisionProcessWanted.InfinitePath M s) :=
  { π | ∀ n : ℕ, ∀ u : List αP,
    u <+: List.filterMap proj (wordPrefix π.actions n) → u ∉ err.accepts }

structure RegularSafetyData {αP Q : Type*} [Fintype αP] [Fintype Q] (err : DFA αP Q)
    {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP) where
  langInf : Set (ℕ → αP)
  langFin : Set (List αP)
  prob : MarkovDecisionProcessWanted.Adversary M → S → ℝ≥0∞
  sat : S → ℝ≥0∞ → Prop
  minProb : S → ℝ≥0∞

/-- **Regular safety property.** A regular safety property `Φ_P` over a finite alphabet `αP`
is given by an error automaton `A ^err_P`, a complete DFA over `αP` accepting its bad
prefixes. Here `err : DFA αP Q` is that error automaton, with finite states `Q` (`Fintype Q`)
and finite alphabet `αP` (`Fintype αP`); a Mathlib `DFA` has a total transition function, so it
is complete by construction, and it accepts the finite words whose run from `err.start` ends
in `err.accept`. Write `Φ` for the returned data. Let `A` be the finite action alphabet of the
finite-state MDP `M`, `s` a state, `σ` an adversary, and `ρ` a finite history starting at `s`.
The property is the infinite-word language
`L(Φ_P) = {w ∈ αP ^ω | no prefix of w is in L(A ^err_P)}` (`Φ.langInf`) and the finite-word
language `L ^*(Φ_P) = {w ∈ αP ^* | no prefix of w is in L(A ^err_P)}` (`Φ.langFin`).
For an MDP `M` with `αP ⊆ α_M`, modelled by an injective embedding `ι : αP → A`, the
satisfaction probability `Pr ^σ _M,s (Φ_P)` (`Φ.prob σ s`) is the `μ σ s`-measure of the
infinite paths from `s` whose `proj`-projected trace has no bad prefix, where `proj` is the
partial inverse of `ι` (`hproj_some`, `hproj_none`) and `μ σ s` is the path measure `σ`
induces from `s`, characterized by `hμ` (a probability measure) and `hcyl` (cylinder values
`ρ.probability σ`, as in `adversary_induced_chain_exists`). A state satisfies the
probabilistic safety property `P _≥p [Φ_P]` (`Φ.sat s p`), for `p ∈ (0, 1]`, if every
adversary gives satisfaction probability at least `p`; equivalently (the final clause), if the
infimum `Pr ^min _M,s (Φ_P)` (`Φ.minProb s`) over all adversaries is at least `p`.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification
techniques for probabilistic systems*, SFM 2011, LNCS 6659, §7.1, Definitions 14, 15 and 16.
https://www.prismmodelchecker.org/papers/sfm11.pdf
-/
public def_wanted regular_safety_property (αP : Type*) [Fintype αP] {Q : Type*} [Fintype Q]
    (err : DFA αP Q)
    {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP)
    (ι : αP → A) (hι : Function.Injective ι)
    (proj : A → Option αP)
    (hproj_some : ∀ a b, proj a = some b ↔ ι b = a)
    (hproj_none : ∀ a, proj a = none ↔ ∀ b, ι b ≠ a)
    (μ : ∀ σ : MarkovDecisionProcessWanted.Adversary M, ∀ s : S,
      Measure (MarkovDecisionProcessWanted.InfinitePath M s))
    (hμ : ∀ (σ : MarkovDecisionProcessWanted.Adversary M) (s : S),
      IsProbabilityMeasure (μ σ s))
    (hcyl : ∀ (σ : MarkovDecisionProcessWanted.Adversary M) (s : S)
      (ρ : MarkovDecisionProcessWanted.History M), ρ.origin = s →
      (μ σ s) (MarkovDecisionProcessWanted.cylinder s ρ) = ρ.probability σ) :
    { Φ : RegularSafetyData err M //
      Φ.langInf = { w | ∀ n : ℕ, wordPrefix w n ∉ err.accepts } ∧
      Φ.langFin = { w | ∀ u : List αP, u <+: w → u ∉ err.accepts } ∧
      Φ.prob = (fun σ s => (μ σ s) (safePaths M s err proj)) ∧
      Φ.sat = (fun s p => 0 < p ∧ p ≤ 1 ∧ ∀ σ, p ≤ Φ.prob σ s) ∧
      Φ.minProb = (fun s => iInf fun σ => Φ.prob σ s) ∧
      ∀ s p, Φ.sat s p ↔ (0 < p ∧ p ≤ 1 ∧ p ≤ Φ.minProb s) }

end Cslib.Probabilistic.RegularSafetyPropertyWanted
