/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Extinction of stochastic absolute-concentration-robust networks

A deterministic mass-action system has absolute concentration robustness (ACR) in species `Xᵢ`
if `Xᵢ` takes the same value at every positive equilibrium. The Shinar–Feinberg theorem says
that if a mass-action system admits a positive equilibrium, its network has deficiency one,
and two non-terminal complexes differ only in `Xᵢ`, then the system has ACR in `Xᵢ`.

**Corollary** (extinction of ACR networks; Anderson–Enciso–Johnston 2014). Let a conservative
network satisfy the hypotheses of the Shinar–Feinberg theorem: deficiency one, a positive
equilibrium of its deterministic mass-action model for some rate constants, and two
non-terminal complexes `y₁`, `y₂` that differ only in `Xᵢ`, say `y₁ - y₂ = k eᵢ` with `k > 0`.
Then, for every choice of stoichiometrically admissible kinetics, the stochastic model
undergoes an extinction event: with probability one the chain is absorbed in a set of states
at which every non-terminal complex is turned off, so the reactions that sustain robustness
can no longer fire.

Since `y₂ ≤ y₁` componentwise, the cited theorem (Theorem 3.2 of Anderson, Enciso and Johnston,
stated in `WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted`)
applies: every non-terminal complex is turned off at every positive recurrent state. The
network is conservative, so the chain lives on a finite set and is eventually absorbed in a
closed communication class, all of whose states are positive recurrent. That absorption is
stated combinatorially here: from every state `x`, the chain reaches a state `x'` such that
every non-terminal complex is turned off at every state reachable from `x'`. The absorbing
states need not lie on the boundary of the orthant; following the source's Theorem 3.2, only
the turned-off conclusion is stated. The deficiency, complexes and linkage classes are those
of `MathlibExt.Dynamics.PolynomialNetworks.Deficiency`; conservativity, non-terminal
complexes, turned-off complexes and chain steps are those of
`WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted`.

Sources: D. F. Anderson, G. A. Enciso, M. D. Johnston, "Stochastic analysis of biochemical
reaction networks with absolute concentration robustness", J. R. Soc. Interface 11 (2014)
20130943, Section 3.1, the extinction corollary to Theorem 3.2 (Theorem 2 in arXiv:1310.3761v2).
https://doi.org/10.1098/rsif.2013.0943, https://doi.org/10.48550/arXiv.1310.3761.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Logic.Relation
public import WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

@[expose] public section

namespace WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

/-- Two complexes differ only in species `i`: `y₁` exceeds `y₂` by a positive amount `k` at `i`
and agrees with `y₂` at every other species, that is `y₁ - y₂ = k eᵢ` with `k > 0`. -/
def DifferOnlyIn {S : Type*} (y₁ y₂ : S → ℕ) (i : S) : Prop :=
  ∃ k : ℕ, 0 < k ∧ y₁ i = y₂ i + k ∧ ∀ s, s ≠ i → y₁ s = y₂ s

/-- **Extinction of ACR networks** (Anderson–Enciso–Johnston 2014, extinction corollary to
Theorem 3.2). Let `N` have finitely many species and reactions, be conservative, have deficiency
one, and have a positive equilibrium of the deterministic mass-action system for some positive
rate constants `k`. Suppose two non-terminal complexes `y₁` and `y₂` differ only in species
`i`, with `y₁ - y₂ = k eᵢ` for some `k > 0`. Then, for the stochastic model with
stoichiometrically admissible kinetics, from every state `x` the chain reaches a state `x'`
from which every reachable state has every non-terminal complex turned off. As the network is
conservative, the chain moves on a finite set, so this is the same as absorption, with
probability one, in a set of states at which no non-terminal complex can react.

Source: D. F. Anderson, G. A. Enciso, M. D. Johnston, J. R. Soc. Interface 11 (2014) 20130943,
Section 3.1, extinction corollary to Theorem 3.2 (Theorem 2 in arXiv:1310.3761v2). -/
theorem_wanted exists_reachable_forall_isTurnedOff {S ρ : Type*} (N : ReactionNetwork S ρ)
    [Fintype S] [Fintype ρ] (hcons : IsConservative N)
    (hδ : N.deficiency = 1)
    (heq : ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0)
    {y₁ y₂ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hy₂ : IsNonTerminal N y₂)
    {i : S} (hdiff : DifferOnlyIn y₁ y₂ i) (x : S → ℕ) :
    ∃ x' : S → ℕ, Relation.ReflTransGen (Step N) x x' ∧
      ∀ x'' : S → ℕ, Relation.ReflTransGen (Step N) x' x'' →
        ∀ y : S → ℕ, IsNonTerminal N y → IsTurnedOff y x''

end WantedExt.Biology.Biophysics.AbsoluteConcentrationRobustnessExtinctionWanted
