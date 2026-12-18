/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Matching.CadetBranching
import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic

/-!
# Tests for cadet branching with price responsiveness schemes

Two cadets, `0` and `1`, compete for the one position of one branch, at the base price `0` or the
increased price `1`. Cadet `0` has the higher baseline priority and would rather stay unmatched
than pay the increased price; cadet `1` would pay it.

* Under the ultimate scheme, where a higher price beats any baseline priority, giving cadet `0`
  the position at the base price leaves cadet `1` a legitimate claim for a price-elevated version
  of it, unless the branch has no flexible-price position. Giving cadet `1` the position at the
  increased price is individually rational, nonwasteful, free of priority reversals and respects
  the scheme.
* Under the scheme where baseline priority beats any price, cadet `0` has a legitimate claim for a
  price-reduced version of cadet `1`'s position at the increased price.
* Giving cadet `1` the position at the base price is a priority reversal, giving cadet `0` the
  position at the increased price is not individually rational, and leaving the position empty is
  wasteful.
* A constant direct mechanism is strategy-proof; one that gives cadet `0` the position exactly when
  cadet `0` reports preferring to stay unmatched is not.
* A property of a mechanism may judge each selected allocation against fixed preferences or against
  the reported ones: the constant mechanism is individually rational for the fixed preferences but
  not for every reported profile.
-/

namespace Domains.Economics.Matching.CadetBranching

open MathlibExt.Order Market Market.Allocation
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

private theorem rankOrder_lt {α : Type*} {r : α → ℕ} {hr : Function.Injective r} {a b : α} :
    (rankOrder r hr).lt a b ↔ r a < r b :=
  Iff.rfl

/-! ### Preferences, priorities and schemes -/

/-- Cadet `0`: the base-price position, then staying unmatched, then the increased price. -/
private def rank0 : Option (Unit × Fin 2) → ℕ
  | none => 1
  | some (_, t) => if t = 0 then 0 else 2

/-- Cadet `1`: the base-price position, then the increased price, then staying unmatched. -/
private def rank1 : Option (Unit × Fin 2) → ℕ
  | none => 2
  | some (_, t) => t.val

/-- A report that ranks staying unmatched first. -/
private def rankOut : Option (Unit × Fin 2) → ℕ
  | none => 0
  | some (_, t) => t.val + 1

private def pref0 : CadetPreference Unit (Fin 2) where
  toStrictTotalOrder := rankOrder rank0 (by unfold Function.Injective; decide)
  lt_of_price_lt := by simp only [rankOrder_lt]; decide

private def pref1 : CadetPreference Unit (Fin 2) where
  toStrictTotalOrder := rankOrder rank1 (by unfold Function.Injective; decide)
  lt_of_price_lt := by simp only [rankOrder_lt]; decide

private def prefOut : CadetPreference Unit (Fin 2) where
  toStrictTotalOrder := rankOrder rankOut (by unfold Function.Injective; decide)
  lt_of_price_lt := by simp only [rankOrder_lt]; decide

private theorem pref0_lt {a b : Option (Unit × Fin 2)} : pref0.lt a b ↔ rank0 a < rank0 b :=
  Iff.rfl

private theorem pref1_lt {a b : Option (Unit × Fin 2)} : pref1.lt a b ↔ rank1 a < rank1 b :=
  Iff.rfl

private theorem prefOut_lt {a b : Option (Unit × Fin 2)} : prefOut.lt a b ↔ rankOut a < rankOut b :=
  Iff.rfl

/-- The preference profile: cadet `0` has `pref0` and cadet `1` has `pref1`. -/
private def prefs (i : Fin 2) : CadetPreference Unit (Fin 2) := if i = 0 then pref0 else pref1

private theorem prefs_zero : prefs 0 = pref0 := rfl

private theorem prefs_one : prefs 1 = pref1 := rfl

/-- Cadet `0` has the higher baseline priority. -/
private def byIndex : StrictTotalOrder (Fin 2) := rankOrder (fun i => i.val) Fin.val_injective

private theorem byIndex_lt {i j : Fin 2} : byIndex.lt i j ↔ i.val < j.val := Iff.rfl

/-- The rank of a cadet-price pair under the ultimate scheme: a higher price comes first. -/
private def ultimateRank (p : Fin 2 × Fin 2) : ℕ := (1 - p.2.val) * 2 + p.1.val

/-- The rank of a cadet-price pair when baseline priority comes first. -/
private def priorityFirstRank (p : Fin 2 × Fin 2) : ℕ := p.1.val * 2 + (1 - p.2.val)

/-- The ultimate scheme: a higher price beats any baseline priority. -/
private def ultimate : PriceResponsivenessScheme byIndex (Fin 2) where
  toStrictTotalOrder := rankOrder ultimateRank (by unfold Function.Injective; decide)
  lt_iff_priority_lt := by simp only [rankOrder_lt, byIndex_lt]; decide
  lt_of_price_lt := by simp only [rankOrder_lt]; decide

/-- Baseline priority beats any price; a cadet's own claim still rises with the price. -/
private def priorityFirst : PriceResponsivenessScheme byIndex (Fin 2) where
  toStrictTotalOrder := rankOrder priorityFirstRank (by unfold Function.Injective; decide)
  lt_iff_priority_lt := by simp only [rankOrder_lt, byIndex_lt]; decide
  lt_of_price_lt := by simp only [rankOrder_lt]; decide

private theorem ultimate_lt {p q : Fin 2 × Fin 2} :
    ultimate.lt p q ↔ ultimateRank p < ultimateRank q :=
  Iff.rfl

private theorem priorityFirst_lt {p q : Fin 2 × Fin 2} :
    priorityFirst.lt p q ↔ priorityFirstRank p < priorityFirstRank q :=
  Iff.rfl

/-- One branch with one position, `flex` flexible-price positions and the scheme `ω`. -/
private def market (flex : ℕ) (ω : PriceResponsivenessScheme byIndex (Fin 2)) :
    Market (Fin 2) Unit (Fin 2) where
  capacity _ := 1
  flexCapacity _ := flex
  priority _ := byIndex
  scheme _ := ω

private theorem market_scheme_lt {flex : ℕ} {ω : PriceResponsivenessScheme byIndex (Fin 2)}
    {b : Unit} {p q : Fin 2 × Fin 2} : ((market flex ω).scheme b).lt p q ↔ ω.lt p q :=
  Iff.rfl

private theorem market_priority_lt {flex : ℕ} {ω : PriceResponsivenessScheme byIndex (Fin 2)}
    {b : Unit} {i j : Fin 2} : ((market flex ω).priority b).lt i j ↔ i.val < j.val :=
  Iff.rfl

/-! ### Allocations -/

/-- The allocation of the single contract `(i, b, t)`. -/
private def single (flex : ℕ) (ω : PriceResponsivenessScheme byIndex (Fin 2)) (i : Fin 2)
    (t : Fin 2) (ht : t ≠ ⊥ → 1 ≤ flex) : (market flex ω).Allocation where
  contracts := {⟨i, (), t⟩}
  card_filter_cadet_le_one j := by
    rw [Finset.filter_singleton]
    split_ifs <;> simp
  card_filter_branch_le b := by
    rw [Finset.filter_singleton]
    split_ifs <;> simp [market]
  card_filter_flex_le b := by
    rw [Finset.filter_singleton]
    split_ifs with h
    · simpa [market] using ht h.2
    · simp

/-- The empty allocation. -/
private def empty (flex : ℕ) (ω : PriceResponsivenessScheme byIndex (Fin 2)) :
    (market flex ω).Allocation where
  contracts := ∅
  card_filter_cadet_le_one _ := by simp
  card_filter_branch_le _ := by simp
  card_filter_flex_le _ := by simp

private theorem single_assignment_self {flex : ℕ} {ω} {i t : Fin 2} {ht} :
    (single flex ω i t ht).assignment i = some ((), t) :=
  (assignment_eq_some_iff _).mpr (Finset.mem_singleton_self _)

private theorem single_assignment_other {flex : ℕ} {ω} {i j t : Fin 2} {ht} (h : j ≠ i) :
    (single flex ω i t ht).assignment j = none :=
  (assignment_eq_none_iff _).mpr fun x hx => by
    rw [Finset.mem_singleton.mp hx]
    exact Ne.symm h

private theorem empty_assignment {flex : ℕ} {ω} {i : Fin 2} :
    (empty flex ω).assignment i = none :=
  (assignment_eq_none_iff _).mpr fun _ hx => absurd hx (Finset.notMem_empty _)

/-- Two contracts with cadet `0` make no allocation. -/
example : ¬ ∀ i : Fin 2,
    (({⟨0, (), 0⟩, ⟨0, (), 1⟩} : Finset (Contract (Fin 2) Unit (Fin 2))).filter
      fun x => x.cadet = i).card ≤ 1 := by
  decide

/-! ### Cadet `0` at the base price -/

/-- Under the ultimate scheme with a flexible-price position, cadet `1` has a legitimate claim for
a price-elevated version of cadet `0`'s base-price position. -/
theorem single_ultimate_hasPriceElevatedClaim :
    (single 1 ultimate 0 0 (by decide)).HasPriceElevatedClaim prefs 1 0 := by
  refine ⟨by decide, (), 0, single_assignment_self, ⟨1, by decide, ?_, ?_⟩, ?_⟩
  · rw [single_assignment_other (j := 1) (i := 0) (by decide), prefs_one, pref1_lt]
    decide
  · rw [market_scheme_lt, ultimate_lt]
    decide
  · simp [single, market, bot_eq_zero]

example : ¬ (single 1 ultimate 0 0 (by decide)).RespectsPriceResponsiveness prefs :=
  fun h => (h 0 1).2 single_ultimate_hasPriceElevatedClaim

/-- Without flexible-price positions, the same claim is not legitimate. -/
example : ¬ (single 0 ultimate 0 0 (by decide)).HasPriceElevatedClaim prefs 1 0 := by
  rintro ⟨-, b, t, -, -, h⟩
  simp [single, market] at h

/-! ### Cadet `1` at the increased price -/

/-- Under the ultimate scheme, cadet `1`'s position at the increased price respects the scheme. -/
example : (single 1 ultimate 1 1 (by decide)).RespectsPriceResponsiveness prefs := by
  refine Fin.forall_fin_two.mpr ⟨fun j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨-, b, t, hX, -⟩
    rw [single_assignment_other (j := 0) (i := 1) (by decide)] at hX
    cases hX
  · rintro ⟨-, b, t, hX, -⟩
    rw [single_assignment_other (j := 0) (i := 1) (by decide)] at hX
    cases hX
  · rintro ⟨-, b, t, hX, t', ht', -, hω⟩
    rw [single_assignment_self] at hX
    cases hX
    rw [market_scheme_lt, ultimate_lt] at hω
    revert ht' hω
    revert j t'
    decide
  · rintro ⟨-, b, t, hX, ⟨t', ht', -, -⟩, -⟩
    rw [single_assignment_self] at hX
    cases hX
    revert ht'
    revert t'
    decide

example : (single 1 ultimate 1 1 (by decide)).IsIndividuallyRational prefs := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact Or.inr (single_assignment_other (j := 0) (i := 1) (by decide))
  · left
    rw [single_assignment_self, prefs_one, pref1_lt]
    decide

example : (single 1 ultimate 1 1 (by decide)).IsNonwasteful prefs := by
  intro b i h
  simp [single, market] at h

example : (single 1 ultimate 1 1 (by decide)).HasNoPriorityReversal prefs := by
  intro i j b t hj hi
  revert hj hi
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro hj
    rw [single_assignment_other (j := 0) (i := 1) (by decide)] at hj
    cases hj
  · intro hj hi
    rw [single_assignment_self] at hj
    cases hj
    rw [single_assignment_other (j := 0) (i := 1) (by decide), prefs_zero, pref0_lt] at hi
    exact absurd hi (by decide)
  · intro hj
    rw [single_assignment_other (j := 0) (i := 1) (by decide)] at hj
    cases hj
  · intro hj hi
    rw [single_assignment_self] at hj
    cases hj
    rw [single_assignment_self] at hi
    exact absurd hi ((prefs 1).irrefl _)

/-- When baseline priority beats any price, cadet `0` has a legitimate claim for a price-reduced
version of cadet `1`'s position at the increased price. -/
example : (single 1 priorityFirst 1 1 (by decide)).HasPriceReducedClaim prefs 0 1 := by
  refine ⟨by decide, (), 1, single_assignment_self, 0, by decide, ?_, ?_⟩
  · rw [single_assignment_other (j := 0) (i := 1) (by decide), prefs_zero, pref0_lt]
    decide
  · rw [market_scheme_lt, priorityFirst_lt]
    decide

/-! ### Priority reversals, individual rationality and waste -/

/-- Cadet `1` at the base price is a priority reversal: cadet `0` prefers that position to staying
unmatched and has the higher baseline priority. -/
example : ¬ (single 1 ultimate 1 0 (by decide)).HasNoPriorityReversal prefs := by
  intro h
  have h01 := h 0 1 () 0 single_assignment_self (by
    rw [single_assignment_other (j := 0) (i := 1) (by decide), prefs_zero, pref0_lt]
    decide)
  rw [market_priority_lt] at h01
  exact absurd h01 (by decide)

/-- Cadet `0` at the increased price is not individually rational: cadet `0` would rather stay
unmatched than pay it. -/
example : ¬ (single 1 ultimate 0 1 (by decide)).IsIndividuallyRational prefs := by
  intro h
  rcases h 0 with h0 | h0
  · rw [single_assignment_self, prefs_zero, pref0_lt] at h0
    exact absurd h0 (by decide)
  · rw [single_assignment_self] at h0
    cases h0

/-- Leaving the position empty is wasteful: cadet `0` would take it at the base price. -/
example : ¬ (empty 1 ultimate).IsNonwasteful prefs := by
  intro h
  have h0 := h () 0 (by simp [empty, market]) empty_assignment
  rw [prefs_zero, pref0_lt, bot_eq_zero] at h0
  exact absurd h0 (by decide)

/-! ### Mechanisms -/

/-- The direct mechanism that always selects cadet `1` at the increased price. -/
private def constant : (market 1 ultimate).DirectMechanism :=
  fun _ => single 1 ultimate 1 1 (by decide)

example : constant.IsStrategyProof := fun _ _ _ => Or.inr rfl

/-- Judged against fixed preferences, a mechanism has a property when every allocation it selects
has it. -/
example {S : Fin 2 → Type*} (φ : (market 1 ultimate).Mechanism S)
    (P : Fin 2 → CadetPreference Unit (Fin 2)) :
    φ.Satisfies (fun _ X => X.IsIndividuallyRational P) ↔
      ∀ s, (φ s).IsIndividuallyRational P :=
  Iff.rfl

/-- Judged against the reports, a direct mechanism has a property when the allocation it selects
for every reported profile has it for that profile. -/
example (φ : (market 1 ultimate).DirectMechanism) :
    φ.Satisfies (fun P X => X.IsIndividuallyRational P) ↔
      ∀ P, (φ P).IsIndividuallyRational P :=
  Iff.rfl

/-- The constant mechanism is individually rational for the fixed preferences `prefs`. -/
example : constant.Satisfies fun _ X => X.IsIndividuallyRational prefs := by
  intro s
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact Or.inr (single_assignment_other (j := 0) (i := 1) (by decide))
  · left
    change (prefs 1).lt ((single 1 ultimate 1 1 _).assignment 1) none
    rw [single_assignment_self, prefs_one, pref1_lt]
    decide

/-- The constant mechanism is not individually rational for the reported preferences: when cadet `1`
reports preferring to stay unmatched, it still selects cadet `1` at the increased price. -/
example : ¬ constant.Satisfies fun P X => X.IsIndividuallyRational P := by
  intro h
  rcases h (Function.update prefs 1 prefOut) 1 with h1 | h1
  · change (Function.update prefs 1 prefOut 1).lt ((single 1 ultimate 1 1 _).assignment 1) none
      at h1
    rw [Function.update_self, single_assignment_self, prefOut_lt] at h1
    exact absurd h1 (by decide)
  · change (single 1 ultimate 1 1 _).assignment 1 = none at h1
    rw [single_assignment_self] at h1
    cases h1

open Classical in
/-- The direct mechanism that gives cadet `0` the base-price position exactly when cadet `0`
reports preferring to stay unmatched. -/
private noncomputable def perverse : (market 1 ultimate).DirectMechanism := fun P =>
  if (P 0).lt none (some ((), 0)) then single 1 ultimate 0 0 (by decide) else empty 1 ultimate

example : ¬ perverse.IsStrategyProof := by
  intro h
  have hP : ¬ (prefs 0).lt none (some ((), 0)) := by
    rw [prefs_zero, pref0_lt]
    decide
  have hQ : prefOut.lt none (some ((), 0)) := by
    rw [prefOut_lt]
    decide
  have hT : perverse prefs = empty 1 ultimate := by simp [perverse, hP]
  have hM : perverse (Function.update prefs 0 prefOut) = single 1 ultimate 0 0 (by decide) := by
    simp [perverse, hQ]
  rcases h prefs 0 prefOut with h' | h'
  · rw [hT, hM, empty_assignment, single_assignment_self, prefs_zero, pref0_lt] at h'
    exact absurd h' (by decide)
  · rw [hT, hM, empty_assignment, single_assignment_self] at h'
    cases h'

end Domains.Economics.Matching.CadetBranching
