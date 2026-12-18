/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWallUnsanitizedFlow

/-! # Regressions for unsanitized information staying in its company dataset -/

namespace Cslib.Security.AccessControl.ChineseWall.UnsanitizedFlowTests

private inductive File where
  | oilA | oilB | bank | bankMemo | digest
  deriving DecidableEq

private inductive Company where
  | oilA | oilB | bank | sanitized
  deriving DecidableEq

private inductive Sector where
  | oil | finance | sanitized
  deriving DecidableEq

private def company : File → Company
  | .oilA => .oilA
  | .oilB => .oilB
  | .bank | .bankMemo => .bank
  | .digest => .sanitized

private def sector : Company → Sector
  | .oilA | .oilB => .oil
  | .bank => .finance
  | .sanitized => .sanitized

private def coi (c : File) : Sector := sector (company c)

private theorem sameClass : coi.FactorsThrough company := fun _ _ h => congrArg sector h

-- Axiom 5 holds: the digest's dataset is the only dataset of its class.
private theorem sanitizedClass : ∀ o, company o = .sanitized ↔ coi o = .sanitized := by
  intro o
  cases o <;> decide

private abbrev fixture := model Bool coi company sameClass

private abbrev Permitted :=
  WritePermitted (Subject := Bool) coi company sameClass Company.sanitized Sector.sanitized
    sanitizedClass

-- One step of information flow in the theorem's hypothesis, for this fixture.
private abbrev Step (c d : File) : Prop :=
  ∃ (N : Bool → File → Bool) (u : Bool) (granted : Bool) (N' : Bool → File → Bool),
    fixture.2.Tr N (u, d, granted) N' ∧ N' u c = true ∧ N' u d = true ∧ Permitted N u d

private def history (seen : List (Bool × File)) (u : Bool) (c : File) : Bool :=
  decide ((u, c) ∈ seen)

-- Subject `false` has read the digest only; its request for the bank is granted, and its write to
-- the bank is permitted, since the digest is sanitized.
private theorem step_digest_bank : Step .digest .bank := by
  refine ⟨history [(false, .digest)], false, true, history [(false, .bank), (false, .digest)],
    ⟨⟨fun _ c hc => ?_, fun _ => rfl⟩, by decide, fun v c hne => ?_⟩, by decide, by decide,
    writePermitted_iff.mpr ⟨Or.inl fun c hc => ?_, fun a ha => ?_⟩⟩
  · cases c <;> first | exact Or.inl (by decide) | exact absurd hc (by decide)
  · simp only [history, List.mem_cons, hne, false_or]
  · cases c <;> first | exact Or.inl (by decide) | exact absurd hc (by decide)
  · cases a <;> first | exact Or.inr rfl | exact absurd ha (by decide)

-- Subject `true` has read the bank only; it may then read and write the bank memo, which is in the
-- bank's company dataset.
private theorem step_bank_bankMemo : Step .bank .bankMemo := by
  refine ⟨history [(true, .bank)], true, true, history [(true, .bankMemo), (true, .bank)],
    ⟨⟨fun _ c hc => ?_, fun _ => rfl⟩, by decide, fun v c hne => ?_⟩, by decide, by decide,
    writePermitted_iff.mpr ⟨Or.inl fun c hc => ?_, fun a ha => ?_⟩⟩
  · cases c <;> first | exact Or.inr rfl | exact absurd hc (by decide)
  · simp only [history, List.mem_cons, hne, false_or]
  · cases c <;> first | exact Or.inr rfl | exact absurd hc (by decide)
  · cases a <;> first | exact Or.inl rfl | exact absurd ha (by decide)

-- A chain of two steps from the digest to the bank memo, through two subjects. The digest is not in
-- the memo's company dataset, so the theorem says that it is sanitized.
example : Sanitized company Company.sanitized File.digest :=
  (company_eq_or_sanitized_of_reflTransGen
    ((Relation.ReflTransGen.single step_digest_bank).tail step_bank_bankMemo)).resolve_left
    (by decide)

-- Client use: no chain of permitted flows takes the first oil company's unsanitized information to
-- the bank.
example : ¬Relation.ReflTransGen Step .oilA .bank :=
  fun h => (company_eq_or_sanitized_of_reflTransGen h).elim (by decide) (by decide)

-- The write rule is what confines the flows: after reading the first oil company, subject `false`
-- is granted the bank and can then read both objects, but it may not write to the bank.
example : ∃ (N : Bool → File → Bool) (u : Bool) (granted : Bool) (N' : Bool → File → Bool),
    fixture.2.Tr N (u, .bank, granted) N' ∧ N' u .oilA = true ∧ N' u .bank = true ∧
      ¬Permitted N u .bank := by
  refine ⟨history [(false, .oilA)], false, true, history [(false, .bank), (false, .oilA)],
    ⟨⟨fun _ c hc => ?_, fun _ => rfl⟩, by decide, fun v c hne => ?_⟩, by decide, by decide,
    fun h => ?_⟩
  · cases c <;> first | exact Or.inl (by decide) | exact absurd hc (by decide)
  · simp only [history, List.mem_cons, hne, false_or]
  · exact (writePermitted_iff.mp h).2 .oilA (by decide) |>.elim (by decide) (by decide)

end Cslib.Security.AccessControl.ChineseWall.UnsanitizedFlowTests
