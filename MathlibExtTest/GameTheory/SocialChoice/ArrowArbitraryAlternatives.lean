/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives
import MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation

/-! # Tests for Arrow's theorem over an arbitrary type of alternatives

- T1: the exact statement, universe polymorphic, with no finiteness of alternatives.
- T2: the finite canonical form follows as a special case.
- T3: a dictatorship on infinitely many alternatives (`ℕ`), and on alternatives and voters in
  higher universes.
- T4: the constant social welfare function on `ℕ` is IIA and not dictatorial, so the theorem
  shows it is not Pareto.
- T5: the finite-electorate hypothesis cannot be dropped, even with infinitely many alternatives.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ArrowArbitraryAlternatives

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives

universe u v

/-- T1: the statement, with alternatives of any type in any universe. -/
example : ∀ {Alt : Type u} {Voter : Type v} [Finite Voter] [Nonempty Voter],
    (∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∀ F : SocialWelfareFunction Alt Voter, IsPareto F → IsIIA F → IsDictatorial F :=
  fun hAlt F hP hI => arrow_impossibility_arbitrary_alternatives hAlt F hP hI

/-- T1: every type carries a strict total order. -/
example (α : Type u) : Nonempty (StrictTotalOrder α) := nonempty_strictTotalOrder α

/-- T2: the finite canonical statement is a special case. -/
example {Alt Voter : Type*} [Fintype Alt] [DecidableEq Alt]
    [Fintype Voter] [DecidableEq Voter] [Nonempty Voter]
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (F : SocialWelfareFunction Alt Voter) (hPareto : IsPareto F) (hIIA : IsIIA F) :
    IsDictatorial F :=
  arrow_impossibility_arbitrary_alternatives hAlt F hPareto hIIA

/-- Voter `1` decides, over the infinitely many alternatives `ℕ` (T3). -/
def dictNat : SocialWelfareFunction ℕ (Fin 2) := fun p => p 1

/-- T3: `dictNat` is dictatorial, by the theorem. -/
theorem dictNat_dictatorial : IsDictatorial dictNat :=
  arrow_impossibility_arbitrary_alternatives ⟨0, 1, 2, by decide, by decide, by decide⟩ dictNat
    (fun _ _ _ h => h 1) (fun _ _ _ _ h => h 1)

/-- T3: alternatives in `Type 1`, voters in `Type 2`. -/
example : IsDictatorial (fun p : Profile (ULift.{1} ℕ) (ULift.{2} (Fin 3)) => p ⟨2⟩) :=
  arrow_impossibility_arbitrary_alternatives
    ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, by simp, by simp, by simp⟩ _
    (fun _ _ _ h => h ⟨2⟩) (fun _ _ _ _ h => h ⟨2⟩)

/-- The usual order on `ℕ` as a strict total order (T4). -/
def natLt : StrictTotalOrder ℕ :=
  StrictTotalOrder.mk (· < ·) (fun a => Nat.lt_irrefl a) (fun h1 h2 => Nat.lt_trans h1 h2)
    (fun h => Nat.lt_or_gt_of_ne h)

/-- The reverse of the usual order on `ℕ` (T4). -/
def natGt : StrictTotalOrder ℕ :=
  StrictTotalOrder.mk (· > ·) (fun a => Nat.lt_irrefl a) (fun h1 h2 => Nat.lt_trans h2 h1)
    (fun h => (Nat.lt_or_gt_of_ne h).symm)

/-- The constant social welfare function on `ℕ` with two voters (T4). -/
def constNat : SocialWelfareFunction ℕ (Fin 2) := fun _ => natLt

/-- T4: `constNat` is IIA. -/
theorem constNat_iia : IsIIA constNat := fun _ _ _ _ _ => Iff.rfl

/-- T4: `constNat` is not dictatorial. -/
theorem constNat_not_dictatorial : ¬ IsDictatorial constNat := by
  rintro ⟨d, hd⟩
  have h : (1 : ℕ) < 0 := hd (fun _ => natGt) 1 0 (show 0 < 1 by decide)
  exact absurd h (by decide)

/-- T4: by the theorem, `constNat` is not Pareto. -/
theorem constNat_not_pareto : ¬ IsPareto constNat := fun hP =>
  constNat_not_dictatorial (arrow_impossibility_arbitrary_alternatives
    ⟨0, 1, 2, by decide, by decide, by decide⟩ constNat hP constNat_iia)

/-- T5: with infinitely many voters there is a Pareto, IIA, non-dictatorial social welfare
function on `ℕ`, so the finite-electorate hypothesis is needed. -/
example : ∃ f : SocialWelfareFunction ℕ ℕ, IsPareto f ∧ IsIIA f ∧ ¬ IsDictatorial f :=
  MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation.exists_nondictatorial

end MathlibExtTest.GameTheory.SocialChoice.ArrowArbitraryAlternatives
