/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.TemptationDrivenPreferences

@[expose] public section

namespace TemptationDrivenPreferences

open MathlibExt.Economics

/-- **One positive state if and only if positive set betweenness.** Let `B` be a finite nonempty
prize type and `P` a preference on nonempty closed menus of lotteries on `B`. Suppose `P` is
represented by a sum of finitely many statewise maximum expected utilities minus a sum of
finitely many other statewise maximum expected utilities. Then `P` has such a representation
with exactly one positive state if and only if whenever `x` is weakly preferred to `y`, `x` is
weakly preferred to `x ∪ y`. The number of negative states is unrestricted; the conclusion is
about the existence of a representation, not the number of states in every representation.

Source: [Dekel, Lipman and Rustichini, *Temptation-driven preferences*
(§5, Axiom 5 and Lemma 1, p. 952; Appendix F, pp. 969–970)][dekel2009temptation]. -/
theorem_wanted onePositiveState_iff_positiveSetBetweenness {B : Type*} [Fintype B] [Nonempty B]
    (P : Preference (Menu B))
    (h : ∃ (I J : ℕ) (w : Fin I → B → ℝ) (v : Fin J → B → ℝ),
      IsFiniteAdditiveEURepresentation P w v) :
    (∃ (J : ℕ) (w : Fin 1 → B → ℝ) (v : Fin J → B → ℝ),
      IsFiniteAdditiveEURepresentation P w v) ↔ PositiveSetBetweenness P

end TemptationDrivenPreferences
