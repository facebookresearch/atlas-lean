/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StableStrategyproofMenOptimal
import Mathlib.Data.Fintype.Option

/-! # Tests for men-optimality of stable strategy-proof rules

Concrete checks for `MetaMathlibExt.stable_strategyproof_for_men_is_men_optimal`:
a corollary for a second stable rule, and an application to a non-degenerate
two-by-two market with two stable matchings, where strategy-proofness genuinely
constrains the rule's pick.

## Main results

- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.stable_rule_menOptimal`:
  no man prefers another stable rule's pick.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.mpTwo`: men's lists.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.wpTwo`: women's lists.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.matchMenOpt`: men-optimal stable matching.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.matchWomenOpt`: women-optimal stable matching.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.stable_matchMenOpt`:
  identity is stable.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.stable_matchWomenOpt`:
  swap is stable.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.prefOrder`: orders from rank tables.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.prefOrder_lt`: they compare ranks.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.rankId`: rank table preferring `0`.
- `MathlibExtTest.GameTheory.StableStrategyproofMenOptimal.rankFlip`: rank table preferring `1`.
-/

namespace MathlibExtTest.GameTheory.StableStrategyproofMenOptimal

open MathlibExt.GameTheory.Matching.RuralHospitals (MPrefsSingle WPrefsSingle IsStableSingle)
open MathlibExt.Order (StrictTotalOrder)

/-- Rank table preferring `0`, then `1`, then single. -/
private def rankId : Option (Fin 2) → Nat
  | none => 2
  | some i => i.val

/-- Rank table preferring `1`, then `0`, then single. -/
private def rankFlip : Option (Fin 2) → Nat
  | none => 2
  | some i => 1 - i.val

/-- Strict total order on `Option (Fin 2)` comparing rank tables. -/
private def prefOrder (r : Option (Fin 2) → Nat) (inj : Function.Injective r) :
    StrictTotalOrder (Option (Fin 2)) where
  lt a b := r a < r b
  irrefl a := Nat.lt_irrefl (r a)
  trans h1 h2 := Nat.lt_trans h1 h2
  total {a b} h := by
    have hne : r a ≠ r b := fun e => h (inj e)
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

/-- The order built from a rank table compares ranks. -/
private theorem prefOrder_lt (r : Option (Fin 2) → Nat)
    (h : Function.Injective r) (a b : Option (Fin 2)) :
    (prefOrder r h).lt a b = (r a < r b) := rfl

/-- Men's lists: man `0` prefers woman `0`, man `1` prefers woman `1`. -/
private def mpTwo : MPrefsSingle (Fin 2) (Fin 2) := fun m =>
  if m.val = 0 then prefOrder rankId (by decide) else prefOrder rankFlip (by decide)

/-- Women's lists: woman `0` prefers man `1`, woman `1` prefers man `0`. -/
private def wpTwo : WPrefsSingle (Fin 2) (Fin 2) := fun w =>
  if w.val = 0 then prefOrder rankFlip (by decide) else prefOrder rankId (by decide)

/-- The men-optimal stable matching: identity. -/
private def matchMenOpt : (Fin 2) ≃. (Fin 2) := (Equiv.refl (Fin 2)).toPEquiv

/-- The women-optimal stable matching: swap. -/
private def matchWomenOpt : (Fin 2) ≃. (Fin 2) := (Equiv.swap (0 : Fin 2) 1).toPEquiv

/-- Identity is stable in the two-by-two market. -/
private theorem stable_matchMenOpt : IsStableSingle mpTwo wpTwo matchMenOpt := by
  simp [IsStableSingle, Fin.forall_fin_two, mpTwo, wpTwo, prefOrder_lt, rankId,
    rankFlip, matchMenOpt]

/-- Swap is stable in the two-by-two market. -/
private theorem stable_matchWomenOpt : IsStableSingle mpTwo wpTwo matchWomenOpt := by
  simp [IsStableSingle, Fin.forall_fin_two, mpTwo, wpTwo, prefOrder_lt, rankId,
    rankFlip, matchWomenOpt, ← Equiv.toPEquiv_symm]

/-- **Men-optimality against any stable rule**: if `C` is stable and strategy-proof
for men and `D` always returns a stable matching, no man strictly prefers `D`'s pick
to `C`'s. -/
private theorem stable_rule_menOptimal {M W : Type*} [Finite M] [Finite W]
    (wp : WPrefsSingle M W) (C D : MPrefsSingle M W → (M ≃. W))
    (hC : ∀ mp, IsStableSingle mp wp (C mp))
    (hSP : ∀ (m : M) (mp mp' : MPrefsSingle M W),
      (∀ m', m' ≠ m → mp' m' = mp m') →
      ¬ (mp m).lt ((C mp') m) ((C mp) m))
    (hD : ∀ mp, IsStableSingle mp wp (D mp)) (mp : MPrefsSingle M W) (m : M) :
    ¬ (mp m).lt ((D mp) m) ((C mp) m) :=
  MetaMathlibExt.stable_strategyproof_for_men_is_men_optimal wp C hC hSP mp (D mp)
    (hD mp) m

/-- Man `0` strictly prefers the men-optimal matching to the women-optimal one. -/
example : (mpTwo 0).lt (matchMenOpt 0) (matchWomenOpt 0) := by
  simp [mpTwo, prefOrder_lt, rankId, matchMenOpt, matchWomenOpt]

/-- Man `1` strictly prefers the men-optimal matching to the women-optimal one. -/
example : (mpTwo 1).lt (matchMenOpt 1) (matchWomenOpt 1) := by
  simp [mpTwo, prefOrder_lt, rankFlip, matchMenOpt, matchWomenOpt]

/-- No man strictly prefers the women-optimal matching to a stable, strategy-proof rule's pick. -/
example (C : MPrefsSingle (Fin 2) (Fin 2) → ((Fin 2) ≃. (Fin 2)))
    (hC : ∀ mp, IsStableSingle mp wpTwo (C mp))
    (hSP : ∀ (m : Fin 2) (mp mp' : MPrefsSingle (Fin 2) (Fin 2)),
      (∀ m', m' ≠ m → mp' m' = mp m') →
      ¬ (mp m).lt ((C mp') m) ((C mp) m))
    (m : Fin 2) : ¬ (mpTwo m).lt (matchWomenOpt m) ((C mpTwo) m) :=
  MetaMathlibExt.stable_strategyproof_for_men_is_men_optimal wpTwo C hC hSP mpTwo
    matchWomenOpt stable_matchWomenOpt m

end MathlibExtTest.GameTheory.StableStrategyproofMenOptimal
