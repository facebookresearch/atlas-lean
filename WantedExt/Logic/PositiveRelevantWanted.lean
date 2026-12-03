/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.PositiveRelevant.Correspondence

/-!
# Completeness and strict separations for positive relevant logics

These are the canonical-model and separation results reported in S. B. Knudstorp,
*Undecidability in relevant logic*, [§2.2](https://arxiv.org/abs/2605.29880v2). The soundness
inclusions go in the opposite direction and do not imply these claims.
-/

public section

namespace MathlibExt.Logic.PositiveRelevant

/-- For TWJ⁺, C⁺, T⁺ and R⁺: every formula valid throughout the indicated structural class
is Hilbert-derivable (§2.2). For TWJ⁺ this is the completeness half of the article's
soundness-and-completeness statement. No completeness assertion is made here for the
right-normal subclass used to prove positive E⁺ soundness. -/
public theorem_wanted complete_of_ne_e (L : System) (hne : L ≠ .e) :
    classLogic.{0} (fun F => F.ForSystem L) ⊆ L.logic

/-- For B⁺, validity on *all* Routley–Meyer frames implies derivability from the basic
schemes and rules. No TWJ⁺ relational laws are assumed. -/
public theorem_wanted basic_complete :
    classLogic.{0} (fun _ => True) ⊆ {a | BasicDerives a}

/-- The theorem sets satisfy the strict chain `C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺`: at each of the three
steps every theorem of the smaller calculus belongs to the larger, and at least one formula
of the larger calculus does not belong to the smaller. -/
public theorem_wanted properExtensions : System.c.logic ⊂ System.t.logic ∧
    System.t.logic ⊂ System.e.logic ∧ System.e.logic ⊂ System.r.logic

end MathlibExt.Logic.PositiveRelevant
