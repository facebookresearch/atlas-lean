/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ManyToOneDemandTypes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for many-to-one matching with preferences over sets of workers

Huang's two introductory markets (Theoretical Economics 18 (2023), (1.1) and (1.2)), taken from
Che, Kim and Kojima, with firms `f₁ = 0`, `f₂ = 1` and workers `w₁ = 0`, `w₂ = 1`. Worker `w₁`
ranks `f₁ ≻ f₂ ≻ ∅` and `w₂` ranks `f₂ ≻ f₁ ≻ ∅`; firm `f₁` ranks `{w₁, w₂} ≻ ∅` above its other
sets. In the first market `f₂` ranks `{w₁} ≻ {w₂} ≻ ∅` above `{w₁, w₂}`; in the second,
`{w₁, w₂} ≻ {w₁} ≻ {w₂} ≻ ∅`.

* In the first market, `f₁`'s preference is not substitutable, the firms' demand type is
  `{(1, 1), (1, 0), (0, 1), (1, -1)}`, which is not totally unimodular, and no matching is stable.
* In the second market, `f₂`'s preference is substitutable, the firms' demand type is
  `{(1, 1), (1, 0), (0, 1)}`, which is totally unimodular, and the matching in which `f₂` hires
  both workers is stable.
-/

namespace MathlibExtTest.GameTheory.Matching.ManyToOneDemandTypes

open MathlibExt.Order MathlibExt.GameTheory.Matching.ManyToOne Finset
open MathlibExt.GameTheory.Matching.CollegeAdmissions (roster mem_roster)

-- The strict total order ranking `a` above `b` when `r a < r b`.
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total hne := lt_or_gt_of_ne fun e => hne (hr e)

-- The workers' ranks: `w₁` ranks `f₁ ≻ f₂ ≻ ∅`, `w₂` ranks `f₂ ≻ f₁ ≻ ∅`.
def wr : Fin 2 → Option (Fin 2) → ℕ :=
  ![fun o => o.elim 2 fun f => if f = 0 then 0 else 1,
    fun o => o.elim 2 fun f => if f = 1 then 0 else 1]

theorem wr_injective : ∀ w, Function.Injective (wr w) := by decide

-- The firms' ranks in the first market.
def fr₁ : Fin 2 → Finset (Fin 2) → ℕ :=
  ![fun S => if S = univ then 0 else if S = ∅ then 1 else if S = {0} then 2 else 3,
    fun S => if S = {0} then 0 else if S = {1} then 1 else if S = ∅ then 2 else 3]

-- The firms' ranks in the second market.
def fr₂ : Fin 2 → Finset (Fin 2) → ℕ :=
  ![fun S => if S = univ then 0 else if S = ∅ then 1 else if S = {0} then 2 else 3,
    fun S => if S = univ then 0 else if S = {0} then 1 else if S = {1} then 2 else 3]

theorem fr₁_injective : ∀ f, Function.Injective (fr₁ f) := by decide

theorem fr₂_injective : ∀ f, Function.Injective (fr₂ f) := by decide

-- The first market.
def M₁ : Market (Fin 2) (Fin 2) where
  workerPrefs w := ofRank (wr w) (wr_injective w)
  firmPrefs f := ofRank (fr₁ f) (fr₁_injective f)

-- The second market.
def M₂ : Market (Fin 2) (Fin 2) where
  workerPrefs w := ofRank (wr w) (wr_injective w)
  firmPrefs f := ofRank (fr₂ f) (fr₂_injective f)

-- The firms' choices in the first market: `f₁` hires both workers or no one, and `f₂` hires `w₁`
-- when both are available.
def c₁ : Fin 2 → Finset (Fin 2) → Finset (Fin 2) :=
  ![fun S => if S = univ then univ else ∅, fun S => if S = univ then {0} else S]

-- The firms' choices in the second market: `f₂` hires every available worker.
def c₂ : Fin 2 → Finset (Fin 2) → Finset (Fin 2) :=
  ![fun S => if S = univ then univ else ∅, fun S => S]

theorem choice₁ (f : Fin 2) (S : Finset (Fin 2)) : M₁.choice f S = c₁ f S :=
  M₁.choice_eq_of (spec f S).1 (spec f S).2
where spec : ∀ f S, c₁ f S ⊆ S ∧ ∀ T ⊆ S, T ≠ c₁ f S → fr₁ f (c₁ f S) < fr₁ f T := by decide

theorem choice₂ (f : Fin 2) (S : Finset (Fin 2)) : M₂.choice f S = c₂ f S :=
  M₂.choice_eq_of (spec f S).1 (spec f S).2
where spec : ∀ f S, c₂ f S ⊆ S ∧ ∀ T ⊆ S, T ≠ c₂ f S → fr₂ f (c₂ f S) < fr₂ f T := by decide

/-! ### Substitutability -/

-- In the first market, `w₁` and `w₂` are complements for `f₁`.
example : ¬ M₁.IsSubstitutable 0 := by
  intro h
  have := h univ 0 1 (mem_univ _) (mem_univ _) (by decide) (by rw [choice₁]; decide)
  rw [choice₁] at this
  exact absurd this (by decide)

-- In the second market, `f₂` chooses every available worker, so its preference is substitutable.
example : M₂.IsSubstitutable 1 := by
  intro S w w' hw _ hww' _
  rw [choice₂]
  exact mem_erase.2 ⟨hww', hw⟩

/-! ### Demand types -/

theorem demandType₁ :
    ⋃ f, M₁.demandType f = ({![1, 1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ)) := by
  have key : ∀ f (S S' : Finset (Fin 2)), S' ⊂ S →
      Market.ind (c₁ f S) - Market.ind (c₁ f S') ≠ 0 →
      Market.ind (c₁ f S) - Market.ind (c₁ f S') = ![1, 1] ∨
        Market.ind (c₁ f S) - Market.ind (c₁ f S') = ![1, 0] ∨
        Market.ind (c₁ f S) - Market.ind (c₁ f S') = ![0, 1] ∨
        Market.ind (c₁ f S) - Market.ind (c₁ f S') = ![1, -1] := by decide
  ext d
  simp only [Set.mem_iUnion, Market.demandType, choice₁, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hd, S, S', hSS', rfl⟩
    exact key f S S' hSS' hd
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, univ, ∅, by decide, by decide⟩
    · exact ⟨1, by decide, {0}, ∅, by decide, by decide⟩
    · exact ⟨1, by decide, {1}, ∅, by decide, by decide⟩
    · exact ⟨1, by decide, univ, {1}, by decide, by decide⟩

theorem demandType₂ :
    ⋃ f, M₂.demandType f = ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℤ)) := by
  have key : ∀ f (S S' : Finset (Fin 2)), S' ⊂ S →
      Market.ind (c₂ f S) - Market.ind (c₂ f S') ≠ 0 →
      Market.ind (c₂ f S) - Market.ind (c₂ f S') = ![1, 1] ∨
        Market.ind (c₂ f S) - Market.ind (c₂ f S') = ![1, 0] ∨
        Market.ind (c₂ f S) - Market.ind (c₂ f S') = ![0, 1] := by decide
  ext d
  simp only [Set.mem_iUnion, Market.demandType, choice₂, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hd, S, S', hSS', rfl⟩
    exact key f S S' hSS' hd
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, univ, ∅, by decide, by decide⟩
    · exact ⟨1, by decide, {0}, ∅, by decide, by decide⟩
    · exact ⟨1, by decide, {1}, ∅, by decide, by decide⟩

/-! ### Total unimodularity -/

theorem mem_range_signType_cast {x : ℤ} :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨-1, rfl⟩]

-- In the first market, the columns `(1, 1)` and `(1, -1)` have determinant `-2`.
example : ¬ (columnMatrix (⋃ f, M₁.demandType f)).IsTotallyUnimodular := by
  rw [demandType₁]
  intro h
  have hv : (![1, 1] : Fin 2 → ℤ) ∈
      ({![1, 1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ)) := by simp
  have hw : (![1, -1] : Fin 2 → ℤ) ∈
      ({![1, 1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ)) := by simp
  have hinj : Function.Injective ![(⟨_, hv⟩ : ({![1, 1], ![1, 0], ![0, 1], ![1, -1]} :
      Set (Fin 2 → ℤ))), ⟨_, hw⟩] := by
    intro i j hij
    have h1 := congrArg (fun d : ({![1, 1], ![1, 0], ![0, 1], ![1, -1]} : Set (Fin 2 → ℤ)) =>
      (d : Fin 2 → ℤ) 1) hij
    fin_cases i <;> fin_cases j <;> simp at h1 ⊢
  have hs := h 2 ![0, 1] _ (by decide) hinj
  rw [Matrix.det_fin_two, mem_range_signType_cast] at hs
  simp [columnMatrix] at hs

-- In the second market, every square submatrix has determinant `0`, `1` or `-1`.
example : (columnMatrix (⋃ f, M₂.demandType f)).IsTotallyUnimodular := by
  rw [demandType₂]
  intro k f g hf hg
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective f hf
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hD : ∀ d : ({![1, 1], ![1, 0], ![0, 1]} : Set (Fin 2 → ℤ)),
      (d : Fin 2 → ℤ) = ![1, 1] ∨ (d : Fin 2 → ℤ) = ![1, 0] ∨ (d : Fin 2 → ℤ) = ![0, 1] :=
    fun d => d.2
  rw [mem_range_signType_cast]
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one]
    rcases two (f 0) with h0 | h0 <;> rcases hD (g 0) with a | a | a <;>
      simp [columnMatrix, h0, a]
  · rw [Matrix.det_fin_two]
    rcases two (f 0) with h0 | h0 <;> rcases two (f 1) with h1 | h1 <;>
      rcases hD (g 0) with a | a | a <;> rcases hD (g 1) with b | b | b <;>
      first
        | exact absurd (hf (h0.trans h1.symm)) (by decide)
        | exact absurd (hg (Subtype.ext (a.trans b.symm))) (by decide)
        | simp [columnMatrix, h0, h1, a, b]

/-! ### Stability -/

-- Stability in the two markets, with the ranks and choices written out.
theorem isStable_iff (M : Market (Fin 2) (Fin 2)) (fr : Fin 2 → Finset (Fin 2) → ℕ)
    (c : Fin 2 → Finset (Fin 2) → Finset (Fin 2))
    (hw : ∀ w x y, (M.workerPrefs w).lt x y ↔ wr w x < wr w y)
    (hf : ∀ f S T, (M.firmPrefs f).lt S T ↔ fr f S < fr f T) (hc : ∀ f S, M.choice f S = c f S)
    (μ : Fin 2 → Option (Fin 2)) :
    M.IsStable μ ↔ (∀ w, ¬ wr w none < wr w (μ w)) ∧
      (∀ f, c f (univ.filter (μ · = some f)) = univ.filter (μ · = some f)) ∧
      ∀ f (S : Finset (Fin 2)), ¬ ((∀ w ∈ S, ¬ wr w (μ w) < wr w (some f)) ∧
        fr f S < fr f (univ.filter (μ · = some f))) := by
  have hr : ∀ f, roster μ f = univ.filter (μ · = some f) := fun f => by
    ext w
    simp [mem_roster]
  simp only [Market.IsStable, Market.IsIndividuallyRational, Market.Blocks, hr, hw, hf, hc,
    and_assoc]

-- In the first market, no matching is stable.
example (μ : Fin 2 → Option (Fin 2)) : ¬ M₁.IsStable μ := by
  rw [isStable_iff M₁ fr₁ c₁ (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) choice₁]
  revert μ
  decide

-- In the second market, the matching in which `f₂` hires both workers is stable.
example : M₂.IsStable fun _ => some 1 := by
  rw [isStable_iff M₂ fr₂ c₂ (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) choice₂]
  decide

end MathlibExtTest.GameTheory.Matching.ManyToOneDemandTypes
