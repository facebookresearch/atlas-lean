/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.NestedEqualitySynthesis
import Mathlib.Tactic.FinCases

namespace Cslib.Automata.Register.NestedEqualitySynthesisTests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Homogeneity and subsupports on `(ℕ × ℕ, =₁, =)` without least supports -/

example : Homogeneous (nestedEqStructure ℕ ℕ) := homogeneous_nestedEqStructure ℕ ℕ

example : HasSubsupports (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ) :=
  hasSubsupports_nestedEqStructure ℕ ℕ

-- Contrast: `HasSubsupports` holds on `(ℕ × ℕ, =₁, =)` while `SupportIntersection` fails.
example : HasSubsupports (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ) ∧
    ¬SupportIntersection (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ) :=
  ⟨hasSubsupports_nestedEqStructure ℕ ℕ, not_supportIntersection_nestedEqStructure⟩

/-! ### End-to-end Theorems 2 and 3 on `(ℕ × ℕ, =₁, =)` for class repetition -/

/-- States for recognizing whether the first atom's `=₁`-class reappears later. -/
private inductive ClassRepState
  | init
  | wait
  | hit
  deriving DecidableEq

private instance : Fintype ClassRepState :=
  ⟨{.init, .wait, .hit}, fun x => by cases x <;> simp⟩

/-- Guard `x =₁ x₀`: the input atom shares its first coordinate with register `0`. -/
private def sameClassGuard : QFFormula NestedEqSig 1 :=
  .rel .eqFst ![none, some 0]

/-- Complete deterministic 1-register automaton accepting words over `ℕ × ℕ` where some later atom
lies in the same `=₁`-class as the first atom. -/
private def firstClassRepDRA :
    RegisterAutomaton (nestedEqStructure ℕ ℕ) Unit ClassRepState 1 where
  init := {.init}
  accept := {.hit}
  rules :=
    { ⟨.init, (), .top, some 0, .wait⟩,
      ⟨.wait, (), sameClassGuard, none, .hit⟩,
      ⟨.wait, (), .neg sameClassGuard, none, .wait⟩,
      ⟨.hit, (), .top, none, .hit⟩ }
  rules_finite := by simp

/-- Complement 1-register automaton: flip accepting states to `{.init, .wait}`. -/
private def firstClassFreshDRA :
    RegisterAutomaton (nestedEqStructure ℕ ℕ) Unit ClassRepState 1 where
  init := {.init}
  accept := {.init, .wait}
  rules := firstClassRepDRA.rules
  rules_finite := firstClassRepDRA.rules_finite

private theorem firstClassRepDRA_isDeterministic : firstClassRepDRA.IsDeterministic := by
  refine ⟨⟨.init, rfl, fun _ h => h⟩, ?_⟩
  rintro t₁ ht₁ t₂ ht₂ hsrc _ ⟨reg, x, hg₁, hg₂⟩
  simp only [firstClassRepDRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl <;>
    dsimp only [QFFormula.evalTotal] at hg₁ hg₂ <;>
    first
    | exact ⟨rfl, rfl⟩
    | (cases hsrc; done)
    | exact absurd hg₁ hg₂
    | exact absurd hg₂ hg₁

private theorem firstClassRep_total (w : List (Unit × (ℕ × ℕ))) :
    ∃ c, firstClassRepDRA.Run (Config.init .init) w c := by
  have haux : ∀ (u : List (Unit × (ℕ × ℕ))) (q : ClassRepState) (a : ℕ × ℕ),
      q = .wait ∨ q = .hit →
      ∃ c, firstClassRepDRA.Run ⟨q, fun _ => some a⟩ u c := by
    intro u
    induction u with
    | nil => exact fun q a _ => ⟨_, .nil _⟩
    | cons p u ih =>
      intro q a hq
      rcases hq with rfl | rfl
      · by_cases heq : p.2.1 = a.1
        · obtain ⟨c, hr⟩ := ih .hit a (Or.inr rfl)
          have hs : firstClassRepDRA.Step ⟨.wait, fun _ => some a⟩ p ⟨.hit, fun _ => some a⟩ :=
            ⟨⟨.wait, (), sameClassGuard, none, .hit⟩, by simp [firstClassRepDRA],
              rfl, rfl, rfl, ⟨fun i _ => by fin_cases i; rfl, heq⟩, rfl⟩
          exact ⟨c, .cons hs hr⟩
        · obtain ⟨c, hr⟩ := ih .wait a (Or.inl rfl)
          have hs : firstClassRepDRA.Step ⟨.wait, fun _ => some a⟩ p ⟨.wait, fun _ => some a⟩ :=
            ⟨⟨.wait, (), .neg sameClassGuard, none, .wait⟩, by simp [firstClassRepDRA],
              rfl, rfl, rfl, ⟨fun i _ => by fin_cases i; rfl, heq⟩, rfl⟩
          exact ⟨c, .cons hs hr⟩
      · obtain ⟨c, hr⟩ := ih .hit a (Or.inr rfl)
        have hs : firstClassRepDRA.Step ⟨.hit, fun _ => some a⟩ p ⟨.hit, fun _ => some a⟩ :=
          ⟨⟨.hit, (), .top, none, .hit⟩, by simp [firstClassRepDRA],
            rfl, rfl, rfl, ⟨by simp [QFFormula.usedRegs], trivial⟩, rfl⟩
        exact ⟨c, .cons hs hr⟩
  cases w with
  | nil => exact ⟨_, .nil _⟩
  | cons p u =>
    obtain ⟨c, hr⟩ := haux u .wait p.2 (Or.inl rfl)
    have hs : firstClassRepDRA.Step (Config.init .init) p ⟨.wait, fun _ => some p.2⟩ :=
      ⟨⟨.init, (), .top, some 0, .wait⟩, by simp [firstClassRepDRA],
        rfl, rfl, rfl, ⟨by simp [QFFormula.usedRegs], trivial⟩, funext fun i => by fin_cases i; rfl⟩
    exact ⟨c, .cons hs hr⟩

private theorem firstClassFresh_eq_compl :
    firstClassFreshDRA.language = firstClassRepDRA.languageᶜ := by
  have hsameRun : ∀ {c₁ c₂} {w : List (Unit × (ℕ × ℕ))},
      firstClassFreshDRA.Run c₁ w c₂ ↔ firstClassRepDRA.Run c₁ w c₂ := by
    intro c₁ c₂ w
    constructor <;> intro h <;> induction h with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons hs ih
  ext w
  obtain ⟨c, hc⟩ := firstClassRep_total w
  have hreach : c ∈ firstClassRepDRA.reachable w := ⟨.init, rfl, hc⟩
  constructor
  · rintro ⟨c', ⟨q₀, hq₀, hr'⟩, hacc⟩ ⟨c'', hc'', hacc''⟩
    have hq₀' : q₀ = .init := hq₀
    subst hq₀'
    have hc' : c' ∈ firstClassRepDRA.reachable w := ⟨.init, rfl, hsameRun.mp hr'⟩
    have heq1 := RegisterAutomaton.reachable_subsingleton_of_isDeterministic
      firstClassRepDRA_isDeterministic w hc' hreach
    have heq2 := RegisterAutomaton.reachable_subsingleton_of_isDeterministic
      firstClassRepDRA_isDeterministic w hc'' hreach
    rw [heq1] at hacc
    rw [heq2] at hacc''
    have hhit : c.state = .hit := hacc''
    rcases hacc with h1 | h2
    · rw [hhit] at h1; cases h1
    · rw [hhit] at h2; cases h2
  · intro hnot
    refine ⟨c, ⟨.init, rfl, hsameRun.mpr hc⟩, ?_⟩
    have hnhit : c.state ≠ .hit := fun h => hnot ⟨c, hreach, h⟩
    cases hs : c.state with
    | init => exact Or.inl rfl
    | wait => exact Or.inr rfl
    | hit => exact absurd hs hnhit

-- Concrete acceptance check: `[(0, 0), (0, 5)]` is accepted even though `(0, 0) ≠ (0, 5)`.
example : [((), (0, 0)), ((), (0, 5))] ∈ firstClassRepDRA.language := by
  let c₁ : Config ClassRepState (ℕ × ℕ) 1 := ⟨.wait, fun _ => some (0, 0)⟩
  let c₂ : Config ClassRepState (ℕ × ℕ) 1 := ⟨.hit, fun _ => some (0, 0)⟩
  have hs₁ : firstClassRepDRA.Step (Config.init .init) ((), (0, 0)) c₁ :=
    ⟨⟨.init, (), .top, some 0, .wait⟩, by simp [firstClassRepDRA], rfl, rfl, rfl,
      ⟨by simp [QFFormula.usedRegs], trivial⟩, funext fun i => by fin_cases i; rfl⟩
  have hs₂ : firstClassRepDRA.Step c₁ ((), (0, 5)) c₂ :=
    ⟨⟨.wait, (), sameClassGuard, none, .hit⟩, by simp [firstClassRepDRA], rfl, rfl, rfl,
      ⟨fun i _ => by fin_cases i; rfl, rfl⟩, rfl⟩
  exact ⟨c₂, ⟨.init, rfl, .cons hs₁ (.cons hs₂ (.nil _))⟩, rfl⟩

-- End-to-end Theorem 2 over `(ℕ × ℕ, =₁, =)`: complementary 1-NRAs yield syntactic DRAs for both.
example : IsDRARecognizable (nestedEqStructure ℕ ℕ) firstClassRepDRA.language ∧
    IsDRARecognizable (nestedEqStructure ℕ ℕ) firstClassRepDRA.languageᶜ := by
  have h1 : IsOneNRARecognizable (nestedEqStructure ℕ ℕ) firstClassRepDRA.language :=
    ⟨ClassRepState, inferInstance, firstClassRepDRA, rfl⟩
  have h2 : IsOneNRARecognizable (nestedEqStructure ℕ ℕ) firstClassRepDRA.languageᶜ :=
    ⟨ClassRepState, inferInstance, firstClassFreshDRA, firstClassFresh_eq_compl⟩
  exact oneNra_and_coOneNra_imp_dra_nestedEq_nat h1 h2

-- End-to-end Theorem 3 over `(ℕ × ℕ, =₁, =)` in both directions.
example : OrbitFinite (RelAut (nestedEqStructure ℕ ℕ)) (ℕ × ℕ)
    (Set.univ : Set (DataNerodeClass firstClassRepDRA.language
      firstClassRepDRA.language_equivariant)) :=
  (draRecognizable_iff_orbitFinite_nerodeClass_nestedEq_nat
    firstClassRepDRA.language_equivariant).mp
    (isDRARecognizable_of_finite Nat.one_pos firstClassRepDRA firstClassRepDRA_isDeterministic)

end Cslib.Automata.Register.NestedEqualitySynthesisTests
