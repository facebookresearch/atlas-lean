/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExPostNash
public import MathlibExt.GameTheory.StrategicGame

/-!
# Games with strict incomplete information and indirect mechanisms

An indirect mechanism maps each action profile to an outcome and one real payment per player.
With private-value utilities $u_i(t_i, \cdot)$ on outcomes and payments, it induces at every type
profile $t$ a complete-information game whose payoff to player $i$ at an action profile $x$ is
$u_i(t_i, (g(x), p(x)))$. Dominant-strategy profiles and ex-post Nash equilibria of the game with
strict incomplete information are main's `IsDominantStrategyProfile` and `IsExPostNash`, applied to
the indirect mechanism.

## Main definitions

* `WantedExt.GameTheory.indirectMechanism`: the outcome and payments of each action profile.
* `WantedExt.GameTheory.gameWithIncompleteInformation`: the complete-information game at every
  type profile, with its payoffs and the two equilibrium notions.

## Implementation notes

The two declarations keep the full names, statements and docstrings of the statements that
`WantedExt/GameTheory/GameWithIncompleteInformationWanted.lean` posed, so their pages stay linked
(`WantedExt/README.md`). The game at a type profile is a `StrategicGame`; the payoff identity holds
by definition, and the two equivalences are the definitions of `IsDominantStrategyProfile` and
`IsExPostNash`.

## References

* N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*, Chapter 9 of
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §9.4, Definitions 9.21, 9.22 and
  9.24; read in the author's copy, where the chapter is numbered 1 (§1.4, Definitions 1.21, 1.22
  and 1.24, pp. 20–22).
-/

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
def gameWithIncompleteInformation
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
              (fun i x => -(G t).payoff i x) (fun i => s i (t i)))} :=
  ⟨fun t => ⟨fun i x => u i (t i) (indirectMechanism g p x), inferInstance⟩,
    fun _ _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end WantedExt.GameTheory
