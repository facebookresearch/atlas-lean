/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryOrderContainment

/-! # Tests for ordered rank containment -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryOrderContainmentTests

open Cslib.Databases.ConjunctiveQueries.WithLt

private def source : Query := ⟨⟨[], [(0, [0]), (0, [1])]⟩, []⟩
private def target : Query := ⟨source.cq, [(0, 1)]⟩

private theorem source_safe : source.Safe := by
  constructor
  · intro x hx
    change x ∈ ([] : List ℕ) at hx
    cases hx
  · intro a ha
    change a ∈ ([] : List (ℕ × ℕ)) at ha
    cases ha

private theorem target_safe : target.Safe := by
  constructor
  · intro x hx
    change x ∈ ([] : List ℕ) at hx
    cases hx
  · intro a ha
    have he : a = (0, 1) := by simpa [target] using ha
    subst a
    exact ⟨by decide, by decide⟩

private def tied : RankAssign source source.bodyVars.card := fun _ => ⟨0, by decide⟩

private def splitRanks : RankAssign source source.bodyVars.card := fun x =>
  if x.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

example (p q : Query) (hp : p.Safe) (hq : q.Safe) : Contained p q ↔ RankTests p q :=
  containedLt_iff_rankTests p q hp hq

-- One rank per variable, without ties, gives two distinct values and passes this test.
example : target.Satisfies (frozenDB source splitRanks.extend) id := by
  constructor
  · intro a ha
    have hcases : a = (0, [0]) ∨ a = (0, [1]) := by simpa [source, target] using ha
    rcases hcases with h₀ | h₁
    · subst a
      decide
    · subst a
      decide
  · intro a ha
    have he : a = (0, 1) := by simpa [target] using ha
    subst a
    decide

-- Identifying the source variables gives a singleton database and refutes containment.
example : ¬ Contained source target := by
  intro h
  have ht : source.LtHolds tied.extend := by
    intro a ha
    change a ∈ ([] : List (ℕ × ℕ)) at ha
    cases ha
  obtain ⟨τ, ⟨hbody, hlt⟩, _⟩ :=
    (containedLt_iff_rankTests source target source_safe target_safe).mp h tied ht
  have hdb : frozenDB source tied.extend 0 = ({[0]} : Finset (List ℕ)) := by decide
  have h₀ := hbody (0, [0]) (by simp [source, target])
  have h₁ := hbody (0, [1]) (by simp [source, target])
  change [τ.extend 0] ∈ frozenDB source tied.extend 0 at h₀
  change [τ.extend 1] ∈ frozenDB source tied.extend 0 at h₁
  rw [hdb] at h₀ h₁
  have he₀ : τ.extend 0 = 0 := (List.cons.inj (Finset.mem_singleton.mp h₀)).1
  have he₁ : τ.extend 1 = 0 := (List.cons.inj (Finset.mem_singleton.mp h₁)).1
  have hr := hlt (0, 1) (by simp [target])
  change τ.extend 0 < τ.extend 1 at hr
  rw [he₀, he₁] at hr
  exact Nat.lt_irrefl 0 hr

end Cslib.Databases.ConjunctiveQueryOrderContainmentTests
