/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.DynamicStability

/-!
# Tests for dynamic stability

* One period and one agent on each side, with utilities `1` and discount factors `2`, outside the
  source's `[0, 1]`: by the general construction, the matching that pairs the two agents is
  dynamically stable and the one that leaves them single is not.
* With discount factors `1 / 2`, the wanted definition's family excludes the single matching too,
  and it is the general construction's family.
* Two periods with no arrivals: by the characterization for lengths at least `2`, the matching that
  leaves everyone single is dynamically stable.
-/

open MathlibExt.GameTheory.DynamicStabilityWanted

namespace MathlibExtTest.GameTheory.Matching.DynamicStability

/-- The general construction, with discount factors `δ` and utilities `1` on both sides. -/
abbrev general (δ : ℝ) :=
  MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability (A := Unit) (B := Unit)
    (fun _ => δ) (fun _ => δ) (fun _ _ => 1) (fun _ _ => 1)

/-- The matching that leaves every agent single. -/
def single {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ} (E : DynEcon A B T) :
    DynMatching E where
  toFun _ := id
  period_ok _ := ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  irreversible _ _ _ _ h := (h rfl).elim

/-- One period, one agent on each side. -/
def oneOne : DynEcon Unit Unit 1 where
  Aarr _ := {()}
  Barr _ := {()}

/-- The swap of the two agents. -/
def swap : Unit ⊕ Unit → Unit ⊕ Unit
  | Sum.inl () => Sum.inr ()
  | Sum.inr () => Sum.inl ()

/-- The matching that pairs the two agents in period `1`. -/
def together : DynMatching oneOne where
  toFun _ := swap
  period_ok i := by
    fin_cases i
    unfold IsPeriodMatching
    decide
  irreversible _ _ _ _ _ := rfl

theorem isPairwiseDisjoint_oneOne : IsPairwiseDisjoint oneOne :=
  ⟨fun i j h => (h (Subsingleton.elim i j)).elim, fun i j h => (h (Subsingleton.elim i j)).elim⟩

/-- In a one-period economy, an agent's first matching date is `1`. -/
theorem matchTimeA_one {A B : Type*} [DecidableEq A] [DecidableEq B] (E : DynEcon A B 1)
    (m : DynMatching E) (a : A) : matchTimeA E m 1 a = 1 := by
  unfold matchTimeA
  dsimp only
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    omega
  · rfl

/-- In a one-period economy, a side-`B` agent's first matching date is `1`. -/
theorem matchTimeB_one {A B : Type*} [DecidableEq A] [DecidableEq B] (E : DynEcon A B 1)
    (m : DynMatching E) (b : B) : matchTimeB E m 1 b = 1 := by
  unfold matchTimeB
  dsimp only
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    omega
  · rfl

/-- With discount factors `2`, outside `[0, 1]`, the pair is dynamically stable. -/
theorem together_mem : together ∈ (general 2).1 1 oneOne := by
  rw [(general 2).2.1]
  have hU : payoffU oneOne together (fun _ => (2 : ℝ)) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    simp [payoffU, matchTimeA_one, together, swap]
  have hV : payoffV oneOne together (fun _ => (2 : ℝ)) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    simp [payoffV, matchTimeB_one, together, swap]
  refine ⟨fun a _ => ?_, fun b _ => ?_, ?_⟩
  · rw [hU]
    norm_num
  · rw [hV]
    norm_num
  · rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
    rw [hU] at h
    exact lt_irrefl _ h

/-- With discount factors `2`, leaving both agents single is not dynamically stable: they block. -/
theorem single_not_mem : single oneOne ∉ (general 2).1 1 oneOne := by
  rw [(general 2).2.1]
  rintro ⟨-, -, h⟩
  exact h ⟨(), by simp [oneOne], (), by simp [oneOne], by simp [payoffU, single],
    by simp [payoffV, single]⟩

/-- Discount factors `1 / 2` lie in `[0, 1]`. -/
theorem half_mem : ∀ _ : Unit, 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 :=
  fun _ => ⟨by norm_num, by norm_num⟩

/-- Through the wanted definition, leaving both agents single is not dynamically stable. -/
example : single oneOne ∉ (MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability
    (A := Unit) (B := Unit) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => 1) (fun _ _ => 1)
    half_mem half_mem).1 1 oneOne := by
  rw [(MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability _ _ _ _ half_mem
    half_mem).2.1 oneOne isPairwiseDisjoint_oneOne]
  rintro ⟨-, -, h⟩
  exact h ⟨(), by simp [oneOne], (), by simp [oneOne], by simp [payoffU, single],
    by simp [payoffV, single]⟩

/-- The wanted definition's family is the general construction's. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) (hδA : ∀ a, 0 ≤ δA a ∧ δA a ≤ 1)
    (hδB : ∀ b, 0 ≤ δB b ∧ δB b ≤ 1) :
    (MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability δA δB u v hδA hδB).1 =
      (MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v).1 :=
  rfl

/-- Two periods with no arrivals. -/
def emptyTwo : DynEcon Unit Unit 2 where
  Aarr _ := ∅
  Barr _ := ∅

theorem availA_emptyTwo (m : DynMatching emptyTwo) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ 2) :
    availA emptyTwo m t ht1 htT = ∅ := by
  unfold availA
  split_ifs <;> simp [emptyTwo, DynEcon.cumA]

theorem availB_emptyTwo (m : DynMatching emptyTwo) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ 2) :
    availB emptyTwo m t ht1 htT = ∅ := by
  unfold availB
  split_ifs <;> simp [emptyTwo, DynEcon.cumB]

/-- With no arrivals, the matching that leaves everyone single is dynamically stable, by the
characterization for lengths at least `2`, whatever the discount factors. -/
theorem single_mem_emptyTwo (δ : ℝ) : single emptyTwo ∈ (general δ).1 2 emptyTwo := by
  rw [(general δ).2.2 2 le_rfl]
  intro t ht1 htT
  refine ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
  · simp [availA_emptyTwo] at ha
  · simp [availB_emptyTwo] at hb
  · rintro ⟨a, ha, -⟩
    simp [availA_emptyTwo] at ha

end MathlibExtTest.GameTheory.Matching.DynamicStability
