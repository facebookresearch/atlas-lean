/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Order.WeightedDilworth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# A strict gap without monotonicity

The four-point fence of Hujdurović et al., DOI 10.1145/3182178, §3.1, Remark 3.4.
Its only strict relations are `a < ab`, `b < ab` and `b < bc`.
-/

@[expose] public section

namespace WeightedDilworth

open MathlibExt.Combinatorics.Order.DilworthWanted

/-- The four vertices of the inclusion order on `{a}`, `{b}`, `{a,b}`, `{b,c}`. -/
inductive Fence where
  | a | b | ab | bc
  deriving DecidableEq

namespace Fence

instance : Fintype Fence where
  elems := {a, b, ab, bc}
  complete := by intro x; cases x <;> simp

/-- The order of the fence: `below x y ↔ x = y ∨ ((x = a ∨ x = b) ∧ y = ab) ∨ (x = b ∧ y = bc)`,
so its strict comparisons are exactly `a < ab`, `b < ab` and `b < bc`. -/
def below (x y : Fence) : Prop :=
  x = y ∨ (x = a ∨ x = b) ∧ y = ab ∨ x = b ∧ y = bc

instance : PartialOrder Fence where
  le := below
  le_refl := fun _ => Or.inl rfl
  le_trans := by rintro x y z; cases x <;> cases y <;> cases z <;> simp [below]
  le_antisymm := by rintro x y; cases x <;> cases y <;> simp [below]

instance : DecidableLE Fence := fun x y => by
  change Decidable (below x y)
  unfold below
  infer_instance

/-- Give the comparable middle vertices `b, ab` weight `Z` and the other two weight `z`. -/
def weight (z Z : ℕ) : Fence → ℕ
  | b | ab => Z
  | a | bc => z

/-- For `z < Z` the fence weight `weight z Z` is not monotone: `b ≤ bc` in the fence, but
`weight z Z b = Z` exceeds `weight z Z bc = z`. -/
theorem not_monotone {z Z : ℕ} (hzZ : z < Z) : ¬ Monotone (weight z Z) :=
  fun h => hzZ.not_ge (h (show b ≤ bc by decide))

private def twoChains : ChainPartition Fence 2 where
  label x := match x with | a | ab => 0 | b | bc => 1
  onto := by intro i; fin_cases i; exacts [⟨a, rfl⟩, ⟨b, rfl⟩]
  comparable := by decide

private theorem price_twoChains {z Z : ℕ} (h : z ≤ Z) : twoChains.price (weight z Z) = 2 * Z := by
  unfold ChainPartition.price
  rw [Fin.sum_univ_two]
  have h0 : (Finset.univ.filter fun x => twoChains.label x = 0) = {a, ab} := by decide
  have h1 : (Finset.univ.filter fun x => twoChains.label x = 1) = {b, bc} := by decide
  rw [h0, h1]
  simp [weight, Nat.max_eq_right h, Nat.max_eq_left h, two_mul]

private theorem width_eq : maxAntichainSize Fence = 2 := by
  obtain ⟨A, hA, hsize⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := Fence)
  have pairs : ∀ s : Finset Fence, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y) → s.card ≤ 2 := by
    decide
  refine le_antisymm (hsize ▸ pairs A hA) ?_
  have h : IsAntichain (· ≤ ·) (({a, b} : Finset Fence) : Set Fence) := by
    change ∀ x ∈ ({a, b} : Finset Fence), ∀ y ∈ ({a, b} : Finset Fence), x ≠ y → ¬ x ≤ y
    decide
  simpa using card_le_maxAntichainSize h

private theorem lower_price {z Z : ℕ} (h : Z < 2 * z) {n : ℕ} (P : ChainPartition Fence n) :
    2 * Z ≤ P.price (weight z Z) := by
  let cost (i : Fin n) := (Finset.univ.filter fun x => P.label x = i).sup (weight z Z)
  have own (x : Fence) : weight z Z x ≤ cost (P.label x) :=
    Finset.le_sup (f := weight z Z) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  have sumOn (s : Finset (Fin n)) : ∑ i ∈ s, cost i ≤ P.price (weight z Z) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have diff {x y} (h : ¬ (x ≤ y ∨ y ≤ x)) : P.label x ≠ P.label y :=
    fun he => h (P.comparable x y he)
  have hb : Z ≤ cost (P.label b) := own b
  by_cases together : P.label b = P.label ab
  · have hab : P.label a ≠ P.label b := diff (by decide)
    have hbc : P.label b ≠ P.label bc := together ▸ diff (x := ab) (y := bc) (by decide)
    have hac : P.label a ≠ P.label bc := diff (by decide)
    have ha : z ≤ cost (P.label a) := own a
    have hc : z ≤ cost (P.label bc) := own bc
    have hp := sumOn {P.label a, P.label b, P.label bc}
    simp [hab, hbc, hac] at hp
    omega
  · have ht : Z ≤ cost (P.label ab) := own ab
    have hp := sumOn {P.label b, P.label ab}
    simp [together] at hp
    omega

private def levels (i : Fin 2) : Finset Fence := if i = 0 then {b} else {a, b}

private noncomputable def bestTower : Tower Fence where
  level i := levels (Fin.cast width_eq i)
  anti i := by
    have h : ∀ j : Fin 2, ∀ x ∈ levels j, ∀ y ∈ levels j, x ≠ y → ¬ x ≤ y := by decide
    exact h _
  size i := by
    have h : ∀ j : Fin 2, (levels j).card = j.val + 1 := by decide
    exact h (Fin.cast width_eq i)

private theorem tower_sum (T : Tower Fence) (f : Fence → ℕ) :
    T.value f = floorWeight f (T.level (Fin.cast width_eq.symm 0)) +
      floorWeight f (T.level (Fin.cast width_eq.symm 1)) := by
  let e := finCongr width_eq.symm
  change (∑ i, floorWeight f (T.level i)) = _
  rw [← e.sum_comp (fun i => floorWeight f (T.level i)), Fin.sum_univ_two]
  rfl

private theorem floor_pair {z Z : ℕ} (h : z ≤ Z) : floorWeight (weight z Z) {a, b} = z := by
  have hn : ({a, b} : Finset Fence).Nonempty := ⟨a, by simp⟩
  rw [floorWeight, dite_eq_left hn]
  apply le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_insert_self _ _) (by rfl))
  apply Finset.le_inf'
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [weight, h]

private theorem value_bestTower {z Z : ℕ} (h : z ≤ Z) : bestTower.value (weight z Z) = Z + z := by
  rw [tower_sum]
  change floorWeight (weight z Z) {b} + floorWeight (weight z Z) {a, b} = _
  rw [floor_pair h]
  simp [floorWeight, weight]

private theorem upper_value {z Z : ℕ} (h : z ≤ Z) (T : Tower Fence) :
    T.value (weight z Z) ≤ Z + z := by
  let i := Fin.cast width_eq.symm (0 : Fin 2)
  let j := Fin.cast width_eq.symm (1 : Fin 2)
  have one : (T.level i).Nonempty := Finset.card_pos.mp (T.size i ▸ Nat.succ_pos _)
  obtain ⟨x, hx⟩ := one
  have W (v : Fence) : weight z Z v ≤ Z := by cases v <;> simp [weight, h]
  have h1 := (floorWeight_le_of_mem (f := weight z Z) hx).trans (W x)
  have light : ∀ (s : Finset Fence), (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y) →
      s.card = 2 → a ∈ s ∨ bc ∈ s := by decide
  have h2 : floorWeight (weight z Z) (T.level j) ≤ z := by
    obtain ha | hc := light _ (T.anti j) (T.size j)
    · exact floorWeight_le_of_mem (f := weight z Z) ha
    · exact floorWeight_le_of_mem (f := weight z Z) hc
  exact (tower_sum T _).le.trans (Nat.add_le_add h1 h2)

/-- On the four-point fence `Fence`, the inclusion order on `{a}`, `{b}`, `{a,b}`, `{b,c}`, take
the weights `weight z Z`: `Z` on `b` and `ab`, `z` on `a` and `bc`. If `z < Z < 2 * z` (so
`0 < z`), the minimum price over all chain partitions is `2 * Z`, attained with two chains, and
the maximum tower value is `Z + z`, also attained and strictly smaller (Remark 3.4). -/
theorem strict_gap {z Z : ℕ} (hzZ : z < Z) (hZ : Z < 2 * z) :
    ∃ (P : ChainPartition Fence 2) (T : Tower Fence),
      P.price (weight z Z) = 2 * Z ∧ T.value (weight z Z) = Z + z ∧
      (∀ {n} (Q : ChainPartition Fence n), 2 * Z ≤ Q.price (weight z Z)) ∧
      (∀ U : Tower Fence, U.value (weight z Z) ≤ Z + z) ∧ Z + z < 2 * Z :=
  ⟨twoChains, bestTower, price_twoChains hzZ.le, value_bestTower hzZ.le,
    fun Q => lower_price hZ Q, upper_value hzZ.le, by omega⟩

private def threeChains : ChainPartition Fence 3 where
  label x := match x with | b | ab => 0 | a => 1 | bc => 2
  onto := by decide
  comparable := by decide

/-- On the four-point fence `Fence` with the 0,1-weights `weight 0 1` (one on `b` and `ab`, zero
on `a` and `bc`), the width is two. The minimum price over all chain partitions is one, attained
with three chains, and the maximum tower value is one. Every partition into two chains (the
width) has price at least two, and some has price exactly two. -/
theorem binary_fence_optima : maxAntichainSize Fence = 2 ∧
    ∃ (P : ChainPartition Fence 3) (Q : ChainPartition Fence 2) (T : Tower Fence),
      P.price (weight 0 1) = 1 ∧ Q.price (weight 0 1) = 2 ∧ T.value (weight 0 1) = 1 ∧
      (∀ {n} (R : ChainPartition Fence n), 1 ≤ R.price (weight 0 1)) ∧
      (∀ R : ChainPartition Fence 2, 2 ≤ R.price (weight 0 1)) ∧
      ∀ U : Tower Fence, U.value (weight 0 1) ≤ 1 := by
  have ht : bestTower.value (weight 0 1) = 1 := value_bestTower (z := 0) (Z := 1) (by decide)
  refine ⟨width_eq, threeChains, twoChains, bestTower, by decide, by decide, ht,
    fun R => ht.ge.trans (value_le_price bestTower R _), ?_,
    upper_value (z := 0) (Z := 1) (by decide)⟩
  intro R
  -- The two middle vertices must occupy different blocks: putting them together leaves
  -- the incomparable outer vertices needing two further blocks.
  have separate : R.label b ≠ R.label ab := by
    have diff {x y} (h : ¬ (x ≤ y ∨ y ≤ x)) : R.label x ≠ R.label y :=
      fun he => h (R.comparable x y he)
    have hab : R.label a ≠ R.label b := diff (by decide)
    have hbc : R.label ab ≠ R.label bc := diff (by decide)
    have hac : R.label a ≠ R.label bc := diff (by decide)
    intro he
    have := (R.label a).isLt
    have := (R.label b).isLt
    have := (R.label bc).isLt
    omega
  let cost (i : Fin 2) := (Finset.univ.filter fun x => R.label x = i).sup (weight 0 1)
  have own (x) : weight 0 1 x ≤ cost (R.label x) :=
    Finset.le_sup (f := weight 0 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  have hb : 1 ≤ cost (R.label b) := own b
  have ht : 1 ≤ cost (R.label ab) := own ab
  calc
    2 ≤ cost (R.label b) + cost (R.label ab) := by omega
    _ = ∑ i ∈ {R.label b, R.label ab}, cost i := by simp [separate]
    _ ≤ R.price (weight 0 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Fence
end WeightedDilworth
