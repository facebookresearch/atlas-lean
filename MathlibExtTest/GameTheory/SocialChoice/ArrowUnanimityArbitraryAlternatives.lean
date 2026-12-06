/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ArrowUnanimityArbitraryAlternatives
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! # Tests for Nisan's form of Arrow's theorem over any type of alternatives

- T1: the exact statement, universe polymorphic, with no finiteness of alternatives.
- T2: over the infinitely many alternatives `ℕ`, a rule that returns identical ballots and
  otherwise defaults to the usual order is unanimous and not a dictatorship, so the theorem shows
  it violates IIA.
- T3: the projection to one voter, over `ℕ`, meets both hypotheses.
- T4: with no voters, no social welfare function on `ℕ` is unanimous.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ArrowUnanimityArbitraryAlternatives

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives

universe u v

/-- T1: the statement, with alternatives of any type in any universe. -/
example : ∀ {Alt : Type u} {Voter : Type v} [Finite Voter],
    (∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∀ F : SocialWelfareFunction Alt Voter,
      (∀ r, F (fun _ => r) = r) → IsIIA F → ∃ v, ∀ p, F p = p v :=
  fun hAlt F hU hI => exists_eq_ballot_of_unanimous_of_isIIA_arbitrary hAlt F hU hI

private def natLt : StrictTotalOrder ℕ :=
  StrictTotalOrder.mk (· < ·) (fun a => Nat.lt_irrefl a) (fun h1 h2 => Nat.lt_trans h1 h2)
    (fun h => Nat.lt_or_gt_of_ne h)

private def natGt : StrictTotalOrder ℕ :=
  StrictTotalOrder.mk (· > ·) (fun a => Nat.lt_irrefl a) (fun h1 h2 => Nat.lt_trans h2 h1)
    (fun h => (Nat.lt_or_gt_of_ne h).symm)

private theorem natLt_ne_natGt : natLt ≠ natGt := by
  intro e
  have h : natLt.lt 0 1 := show 0 < 1 by decide
  rw [e] at h
  exact absurd (show 1 < 0 from h) (by decide)

/-- Identical ballots are returned; otherwise the usual order of `ℕ` (T2). -/
private noncomputable def consensusOrNat : SocialWelfareFunction ℕ (Fin 2) := by
  classical
  exact fun p => if p 0 = p 1 then p 0 else natLt

private theorem consensusOrNat_unanimous (r : StrictTotalOrder ℕ) :
    consensusOrNat (fun _ => r) = r := by
  simp [consensusOrNat]

private theorem consensusOrNat_not_dictatorship : ¬ ∃ v, ∀ p, consensusOrNat p = p v := by
  rintro ⟨v, hv⟩
  have hne : natGt ≠ natLt := fun e => natLt_ne_natGt e.symm
  -- The voter `v` submits `natGt` and the other voter `natLt`; the rule then returns `natLt`.
  let p : Profile ℕ (Fin 2) := fun i => if i = v then natGt else natLt
  have hp : p 0 ≠ p 1 := by
    fin_cases v <;> simp [p, hne, Ne.symm hne]
  have hout : consensusOrNat p = natLt := by simp [consensusOrNat, hp]
  have hpv : p v = natGt := by simp [p]
  exact hne (hpv.symm.trans ((hv p).symm.trans hout))

/-- T2: by the theorem, `consensusOrNat` is not IIA. -/
theorem consensusOrNat_not_iia : ¬ IsIIA consensusOrNat := fun hI =>
  consensusOrNat_not_dictatorship (exists_eq_ballot_of_unanimous_of_isIIA_arbitrary
    ⟨0, 1, 2, by decide, by decide, by decide⟩ consensusOrNat consensusOrNat_unanimous hI)

/-- T3: the projection to voter `1`, over `ℕ`, is a dictatorship by the theorem. -/
example : ∃ v, ∀ p, (fun p : Profile ℕ (Fin 2) => p 1) p = p v :=
  exists_eq_ballot_of_unanimous_of_isIIA_arbitrary ⟨0, 1, 2, by decide, by decide, by decide⟩ _
    (fun _ => rfl) (fun _ _ _ _ h => h 1)

/-- T4: with no voters, every social welfare function on `ℕ` is IIA, so none is unanimous. -/
example (F : SocialWelfareFunction ℕ Empty) : ¬ ∀ r, F (fun _ => r) = r := fun hU => by
  have hI : IsIIA F := fun p₁ p₂ _ _ _ => by
    rw [show p₁ = p₂ from funext fun i => i.elim]
  obtain ⟨v, -⟩ := exists_eq_ballot_of_unanimous_of_isIIA_arbitrary
    ⟨0, 1, 2, by decide, by decide, by decide⟩ F hU hI
  exact v.elim

end MathlibExtTest.GameTheory.SocialChoice.ArrowUnanimityArbitraryAlternatives
