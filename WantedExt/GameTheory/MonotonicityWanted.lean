/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite

@[expose] public section

open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

namespace MathlibExt.GameTheory.SocialChoice.MonotonicityWanted

/-- **Maskin monotonicity and single-voter monotonicity.** A social choice function on profiles
of strict rankings is Maskin monotone exactly when a chosen alternative remains chosen whenever,
for every voter, every alternative below it in the original profile remains below it in the new
profile. It is single-voter monotone exactly when a unilateral ranking change that changes the
outcome from `a` to `a'` makes that voter prefer `a` to `a'` before the change and `a'` to `a`
afterwards. Here `(p i).lt a b` means that voter `i` ranks `a` above `b`; unchanged outcomes
impose no strict-preference condition. Neither definition requires finiteness.

Sources: Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)",
*Algorithmic Game Theory*, Cambridge University Press (2007); Eitan Muller and
Mark A. Satterthwaite, "The Equivalence of Strong Positive Association and Strategy-Proofness",
*Journal of Economic Theory* (1977). -/
theorem_wanted monotonicity_definitions {Alt Voter : Type*}
    (F : SocialChoiceFunction Alt Voter) :
    (IsMaskinMonotone F ↔
      ∀ (p q : Profile Alt Voter) (a : Alt), F p = a →
        (∀ (i : Voter) (b : Alt), (p i).lt a b → (q i).lt a b) → F q = a) ∧
    (IsSingleVoterMonotone F ↔
      ∀ (p q : Profile Alt Voter) (i : Voter) (a a' : Alt),
        DiffAtMostAt p q i → F p = a → F q = a' → a ≠ a' →
          (p i).lt a a' ∧ (q i).lt a' a)

end MathlibExt.GameTheory.SocialChoice.MonotonicityWanted
