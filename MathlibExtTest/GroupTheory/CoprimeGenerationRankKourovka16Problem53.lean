/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoprimeGenerationRankKourovka16Problem53

/-! Tests for the coprime generation bound and its refutation. -/

open MathlibExt.GroupTheory.CoprimeGenerationRankKourovka16Problem53Wanted

example : coprimeGeneratedRankBound ↔
    ∀ (G : Type) [Group G] [Finite G] (A B : Subgroup G) (d : ℕ),
      Nat.Coprime (Nat.card A) (Nat.card B) → A ⊔ B = ⊤ →
      (∃ a : Fin d → A, Subgroup.closure (Set.range a) = ⊤) →
      (∃ b : Fin d → B, Subgroup.closure (Set.range b) = ⊤) →
      ∃ g : Fin (d + 1) → G, Subgroup.closure (Set.range g) = ⊤ :=
  Iff.rfl

example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (A B : Subgroup G) (d : ℕ),
    Nat.Coprime (Nat.card A) (Nat.card B) ∧ A ⊔ B = ⊤ ∧
    (∃ a : Fin d → A, Subgroup.closure (Set.range a) = ⊤) ∧
    (∃ b : Fin d → B, Subgroup.closure (Set.range b) = ⊤) ∧
    ¬ (∃ g : Fin (d + 1) → G, Subgroup.closure (Set.range g) = ⊤) := by
  classical
  by_contra h
  apply coprimeGeneratedRankBound_refuted
  intro G _ _ A B d hcop hjoin ha hb
  by_contra hg
  exact h ⟨G, inferInstance, inferInstance, A, B, d, hcop, hjoin, ha, hb, hg⟩
