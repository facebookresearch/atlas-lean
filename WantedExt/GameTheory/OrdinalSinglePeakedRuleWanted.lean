/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked

/-!
# Ordinal single-peaked rules on an interval

Ordinal single-peaked preferences on a closed interval `[a, b]`: a weak order
with peak `p` under which preference strictly decreases as one moves away from
`p` on either side, with comparisons across the peak unrestricted. A rule maps
profiles of such preferences of finitely many agents to points of `[a, b]`; it
is strategy-proof if no agent obtains a strictly preferred outcome by
misreporting, unanimous if a common peak is chosen, and Pareto optimal if no
point is weakly preferred by all and strictly by some. The definitions are
`MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked` and
`OrdinalSinglePeaked.Rule` (`IsStrategyProof`, `IsUnanimous`, `IsParetoOptimal`).

Source: James Schummer and Rakesh V. Vohra, "Mechanism Design without Money",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 10, §10.2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Single-peaked rules and their properties.** Let `[a, b]` be a closed real interval and `V`
a finite voter type. Under every ordinal single-peaked preference `P` on `[a, b]`, an
alternative `x` is weakly preferred to every alternative (in the preference preorder `P.order`,
where `P.order.le y x` means `x` is weakly preferred to `y`) if and only if `x` is the peak
`P.peak`. For a rule `f` on `[a, b]`, strategy-proofness holds exactly when no voter strictly
prefers, under the true profile, the outcome of a profile agreeing with it off that voter;
unanimity holds exactly when a profile whose every peak is `p` maps to `p`; and Pareto
optimality holds exactly when no alternative is weakly preferred to the outcome by all voters
and strictly by some voter.

Source: James Schummer and Rakesh V. Vohra, "Mechanism Design without Money",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 10, §10.2. -/
public theorem_wanted ordinalSinglePeaked_rule_characterization
    {a b : ℝ} {V : Type*} [Finite V]
    (f : MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule V a b) :
    (∀ (P : MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b)
      (x : Set.Icc a b),
      (∀ (y : Set.Icc a b), P.order.le y x) ↔ x = P.peak) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsStrategyProof f ↔
      ∀ (P Q : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b) (i : V),
        Set.EqOn P Q {i}ᶜ → ¬ (P i).order.lt (f P) (f Q)) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsUnanimous f ↔
      ∀ (P : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b)
        (p : Set.Icc a b),
        (∀ (i : V), (P i).peak = p) → f P = p) ∧
    (MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked.Rule.IsParetoOptimal f ↔
      ∀ (P : V → MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked a b),
        ¬ ∃ (y : Set.Icc a b),
          (∀ (i : V), (P i).order.le (f P) y) ∧
          (∃ (i : V), (P i).order.lt (f P) y))

end

end MetaMathlibExt
