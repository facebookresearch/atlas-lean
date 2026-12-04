/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.RentalHarmony
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for rental harmony

* A two-room instance with threshold preferences, solved both by explicit prices and through
  the general theorem.
* The `Fin n` specialization, the textbook description of the price simplex, and the one-room
  case.
* Negative controls: an identical constant favorite room violates miserliness and admits no
  envy-free assignment at any price; identical preferences that switch rooms at an open
  threshold (no tie) satisfy every hypothesis except closedness, and also admit none, so the
  theorem forces the closedness hypothesis to fail there.
* Axiom audit of the public declarations.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.RentalHarmony
open MathlibExt.GameTheory.FairDivision.RentalHarmony

/-! ### Two rooms with threshold preferences -/

/-- Housemate `i` takes room `0` when its price is at most `t i`, room `1` when it is at least
`t i`, and is indifferent exactly at `t i`. -/
def thresholdDemand (t : Fin 2 → ℝ) (i : Fin 2) (p : Fin 2 → ℝ) : Set (Fin 2) :=
  {j | (j = 0 ∧ p 0 ≤ t i) ∨ (j = 1 ∧ t i ≤ p 0)}

theorem thresholdDemand_nonempty (t : Fin 2 → ℝ) (i : Fin 2) (p : Fin 2 → ℝ) :
    (thresholdDemand t i p).Nonempty := by
  rcases le_total (p 0) (t i) with h | h
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, h⟩⟩

theorem thresholdDemand_closed (t : Fin 2 → ℝ) (i j : Fin 2) :
    IsClosed {p | p ∈ priceSimplex (Fin 2) ∧ j ∈ thresholdDemand t i p} := by
  rw [Set.ofPred_and, Set.ofPred_mem_eq]
  refine (isCompact_priceSimplex (ι := Fin 2)).isClosed.inter ?_
  fin_cases j
  · simp only [thresholdDemand, Fin.zero_eta, Fin.isValue, Set.mem_ofPred_eq, true_and,
      zero_ne_one, false_and, or_false]
    exact isClosed_le (continuous_apply 0) continuous_const
  · simp only [thresholdDemand, Fin.mk_one, Fin.isValue, Set.mem_ofPred_eq, one_ne_zero,
      false_and, true_and, false_or]
    exact isClosed_le continuous_const (continuous_apply 0)

theorem thresholdDemand_miserly (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) (i : Fin 2) :
    ∀ p ∈ priceSimplex (Fin 2), ∀ j, p j = 0 → ∀ k ∈ thresholdDemand t i p, p k = 0 := by
  intro p hp j hj k hk
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_priceSimplex.1 hp).2
  have := ht i
  fin_cases j <;> fin_cases k <;>
    simp_all [thresholdDemand] <;> linarith

/-- Thresholds `1/3` and `2/3`: at equal prices the first housemate takes room `1` and the
second takes room `0`. -/
example : ∃ p ∈ priceSimplex (Fin 2), ∃ σ : Equiv.Perm (Fin 2),
    ∀ i, σ i ∈ thresholdDemand ![1 / 3, 2 / 3] i p := by
  refine ⟨![1 / 2, 1 / 2], mem_priceSimplex.2 ⟨fun j => by fin_cases j <;> norm_num, by
    simp [Fin.sum_univ_two]; norm_num⟩, Equiv.swap 0 1, fun i => ?_⟩
  fin_cases i <;> norm_num [thresholdDemand, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The general theorem applies to every two-room threshold instance. -/
example (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i ∧ t i < 1) :
    ∃ p ∈ priceSimplex (Fin 2), ∃ σ : Equiv.Perm (Fin 2), ∀ i, σ i ∈ thresholdDemand t i p :=
  exists_prices_perm_mem_demand (thresholdDemand t)
    (fun i p _ => thresholdDemand_nonempty t i p) (thresholdDemand_closed t)
    (thresholdDemand_miserly t ht)

/-! ### `Fin n` with `n ≥ 1` -/

/-- The general theorem specializes to `Fin n` once `0 < n` supplies a room. -/
example {n : ℕ} (hn : 0 < n) (D : Fin n → (Fin n → ℝ) → Set (Fin n))
    (hne : ∀ i, ∀ p ∈ priceSimplex (Fin n), (D i p).Nonempty)
    (hclosed : ∀ i j, IsClosed {p | p ∈ priceSimplex (Fin n) ∧ j ∈ D i p})
    (hmiserly : ∀ i, ∀ p ∈ priceSimplex (Fin n), ∀ j, p j = 0 → ∀ k ∈ D i p, p k = 0) :
    ∃ p ∈ priceSimplex (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ D i p :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exists_prices_perm_mem_demand D hne hclosed hmiserly

/-- The price simplex has its textbook description. -/
example (p : Fin 3 → ℝ) :
    p ∈ priceSimplex (Fin 3) ↔ (∀ j, 0 ≤ p j) ∧ p 0 + p 1 + p 2 = 1 := by
  rw [mem_priceSimplex, Fin.sum_univ_three]

/-! ### One room -/

example (D : Fin 1 → (Fin 1 → ℝ) → Set (Fin 1))
    (hne : ∀ i, ∀ p ∈ priceSimplex (Fin 1), (D i p).Nonempty) :
    ∃ p ∈ priceSimplex (Fin 1), ∃ σ : Equiv.Perm (Fin 1), ∀ i, σ i ∈ D i p := by
  refine exists_prices_perm_mem_demand D hne (fun i j => ?_) ?_
  · -- in one room every best-room set is all of the simplex
    have : {p | p ∈ priceSimplex (Fin 1) ∧ j ∈ D i p} = priceSimplex (Fin 1) := by
      ext p
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      obtain ⟨k, hk⟩ := hne i p h
      rwa [Subsingleton.elim j k]
    rw [this]
    exact (isCompact_priceSimplex (ι := Fin 1)).isClosed
  · intro i p hp j hj k _
    rwa [Subsingleton.elim k j]

/-! ### Negative control: an identical constant favorite -/

/-- Both housemates always want room `0` only. -/
def constFavorite (_ : Fin 2) (_ : Fin 2 → ℝ) : Set (Fin 2) := {0}

/-- No prices give an envy-free assignment. -/
theorem constFavorite_no_harmony (p : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)) :
    ¬ ∀ i, σ i ∈ constFavorite i p := by
  intro h
  have h0 : σ 0 = 0 := h 0
  have h1 : σ 1 = 0 := h 1
  exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- The failing hypothesis is miserliness: at prices `(1, 0)` room `1` is free yet the paid room
`0` is the only best room. -/
theorem constFavorite_not_miserly :
    ¬ ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ j, p j = 0 → ∀ k ∈ constFavorite i p, p k = 0 := by
  intro h
  have hp : ![1, 0] ∈ priceSimplex (Fin 2) :=
    mem_priceSimplex.2 ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have := h 0 ![1, 0] hp 1 (by simp) 0 rfl
  norm_num at this

/-- Nonemptiness and closedness do hold for the constant favorite. -/
example : (∀ i, ∀ p ∈ priceSimplex (Fin 2), (constFavorite i p).Nonempty) ∧
    ∀ i j, IsClosed {p | p ∈ priceSimplex (Fin 2) ∧ j ∈ constFavorite i p} := by
  refine ⟨fun _ _ _ => ⟨0, rfl⟩, fun i j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    have : {p | p ∈ priceSimplex (Fin 2) ∧ (0 : Fin 2) ∈ constFavorite i p} =
        priceSimplex (Fin 2) := by
      ext p
      simp [constFavorite]
    rw [this]
    exact (isCompact_priceSimplex (ι := Fin 2)).isClosed
  · have : {p | p ∈ priceSimplex (Fin 2) ∧ j ∈ constFavorite i p} = ∅ := by
      ext p
      simp [constFavorite, hj]
    rw [this]
    exact isClosed_empty

/-! ### Negative control: no tie at the switching price -/

/-- Both housemates take room `0` while its price is below `1/2` and room `1` otherwise. -/
noncomputable def openSwitch (_ : Fin 2) (p : Fin 2 → ℝ) : Set (Fin 2) :=
  if p 0 < 1 / 2 then {0} else {1}

theorem openSwitch_no_harmony (p : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)) :
    ¬ ∀ i, σ i ∈ openSwitch i p := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  unfold openSwitch at h0 h1
  split_ifs at h0 h1 <;> exact hne (h0.trans h1.symm)

theorem openSwitch_miserly :
    ∀ i, ∀ p ∈ priceSimplex (Fin 2), ∀ j, p j = 0 → ∀ k ∈ openSwitch i p, p k = 0 := by
  intro i p hp j hj k hk
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using (mem_priceSimplex.1 hp).2
  unfold openSwitch at hk
  split_ifs at hk with hlt
  · rw [Set.mem_singleton_iff.1 hk]
    fin_cases j
    · exact hj
    · have hj' : p 1 = 0 := hj
      linarith
  · rw [Set.mem_singleton_iff.1 hk]
    fin_cases j
    · have hj' : p 0 = 0 := hj
      rw [hj'] at hlt
      norm_num at hlt
    · exact hj

/-- Every hypothesis except closedness holds and harmony fails, so by the theorem some best-room
set is not closed: the tie at the switching price is essential. -/
theorem openSwitch_not_closed :
    ¬ ∀ i j, IsClosed {p | p ∈ priceSimplex (Fin 2) ∧ j ∈ openSwitch i p} := by
  intro hcl
  obtain ⟨p, -, σ, hσ⟩ := exists_prices_perm_mem_demand openSwitch
    (fun i p _ => by unfold openSwitch; split_ifs <;> exact Set.singleton_nonempty _) hcl
    openSwitch_miserly
  exact openSwitch_no_harmony p σ hσ

/-! ### Axiom audit -/

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.exists_prices_perm_mem_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_prices_perm_mem_demand

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.exists_perm_pos_of_doublyStochastic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_perm_pos_of_doublyStochastic

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.mem_priceSimplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_priceSimplex

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.single_mem_priceSimplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_mem_priceSimplex

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.convex_priceSimplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_priceSimplex

/--
info: 'MathlibExt.GameTheory.FairDivision.RentalHarmony.isCompact_priceSimplex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_priceSimplex

end MathlibExtTest.GameTheory.FairDivision.RentalHarmony
