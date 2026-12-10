/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BayesianGame
public import MathlibExt.GameTheory.MechanismDesign.ExPostNash
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

namespace WantedExt.GameTheory

open MathlibExt.GameTheory MathlibExt.GameTheory.MechanismDesign

/-- An indirect mechanism records an outcome and one real payment per player for each
action profile (Nisan 2007, Definition 9.22). -/
def indirectMechanism {ι : Type*} {X : ι → Type*} {O : Type*}
    (g : (∀ i, X i) → O) (p : (∀ i, X i) → (ι → ℝ)) :
    (∀ i, X i) → O × (ι → ℝ) :=
  fun x => (g x, p x)

/-- **Games with strict incomplete information and their equilibria.** Construct the
complete-information game at every type profile from private-value utilities and an indirect
mechanism. Each player's strategy maps its own type to its action. Dominance means weak
utility maximization for every own type against every opponents' action profile; ex-post Nash
means pure Nash equilibrium at every type profile, with negative utility used as cost.

Utilities on action profiles are the instance `O = (∀ i, X i)`, `g = id`, `p = fun _ _ => 0`,
and `u i ti o = w i ti o.1` for arbitrary private-value utilities `w`. No prior on types or
finiteness of players, types or actions is required. Action spaces are assumed nonempty only
to supply the `strategy_nonempty` field of the reused `StrategicGame` structure.

Source: Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Chapter 9
of *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.4, Definitions 9.21,
9.22 and 9.24. -/
public def_wanted gameWithIncompleteInformation
    (ι : Type*) [DecidableEq ι] (Θ X : ι → Type*)
    [∀ i, Nonempty (X i)] (O : Type*)
    (u : ∀ i, Θ i → (O × (ι → ℝ)) → ℝ)
    (g : (∀ i, X i) → O) (p : (∀ i, X i) → (ι → ℝ)) :
    {G : (∀ i, Θ i) → StrategicGame ι X //
      (∀ (t : ∀ i, Θ i) (i : ι) (x : ∀ i, X i),
        (G t).payoff i x = u i (t i) (indirectMechanism g p x)) ∧
      (∀ s : ∀ i, Θ i → X i,
        IsDominantStrategyProfile u (indirectMechanism g p) s ↔
          ∀ (i : ι) (ti : Θ i) (x : ∀ j, X j) (a : X i),
            u i ti (indirectMechanism g p (Function.update x i a)) ≤
              u i ti (indirectMechanism g p (Function.update x i (s i ti)))) ∧
      (∀ s : ∀ i, Θ i → X i,
        IsExPostNash u (indirectMechanism g p) s ↔
          ∀ t : ∀ i, Θ i,
            PotentialGame.IsPureNash
              (fun i x => -(G t).payoff i x) (fun i => s i (t i)))}

end WantedExt.GameTheory
