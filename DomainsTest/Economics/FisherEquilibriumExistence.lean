/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FisherEquilibriumExistence

open MathlibExt.Economics MathlibExt.Economics.LinearFisherMarket Matrix

/-! ### The general statements, for an arbitrary market -/

section General

variable {B G : Type*} [Fintype B] [Fintype G] (M : LinearFisherMarket B G)

/-- Attainment needs no hypothesis beyond the market's standing assumptions. -/
example : ∃ x, M.IsEisenbergGaleOptimal x := M.exists_isEisenbergGaleOptimal

/-- Existence of an equilibrium, deduced from attainment and the optimum-to-equilibrium step. -/
example : ∃ p x, M.IsEquilibrium p x := M.exists_isEquilibrium

/-- The equilibrium found satisfies the three equilibrium conditions, with positive prices. -/
example : ∃ p x, M.SatisfiesEquilibriumConditions p x ∧ ∀ j, 0 < p j := by
  obtain ⟨p, x, h⟩ := M.exists_isEquilibrium
  exact ⟨p, x, M.isEquilibrium_iff_satisfiesEquilibriumConditions.mp h, h.price_pos⟩

/-- An optimum gives every buyer positive utility and maximizes the product over the whole
feasible region, the zero-utility allocations included. -/
example : ∃ x, IsFeasible x ∧ (∀ i, 0 < M.utility i ⬝ᵥ x i) ∧
    ∀ y, IsFeasible y → M.eisenbergGaleProduct y ≤ M.eisenbergGaleProduct x := by
  obtain ⟨x, hx⟩ := M.exists_isEisenbergGaleOptimal
  exact ⟨x, hx.1, hx.2.1,
    (M.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le.mp hx).2⟩

/-- A feasible allocation leaving some buyer with zero utility is never optimal, and its
product is zero. -/
example {x : B → G → ℝ} {i : B} (h : M.utility i ⬝ᵥ x i = 0) :
    ¬ M.IsEisenbergGaleOptimal x ∧ M.eisenbergGaleProduct x = 0 := by
  refine ⟨fun hx => ?_, M.eisenbergGaleProduct_eq_zero h⟩
  have := hx.2.1 i
  rw [h] at this
  exact lt_irrefl 0 this

/-- The feasible region is compact and the product is continuous on it. -/
example : IsCompact {x : B → G → ℝ | IsFeasible x} ∧ Continuous M.eisenbergGaleProduct :=
  ⟨isCompact_setOf_isFeasible, M.continuous_eisenbergGaleProduct⟩

end General

/-! ### The worked exercise -/

/-- The diagonal allocation is optimal and the equilibrium prices are the budgets. -/
example : ownGoodMarket.IsEquilibrium ![1, 2] ownGoodAllocation :=
  ownGoodMarket_isEquilibrium.1

/-- The prices `(2, 1)`, which swap the budgets, are not equilibrium prices for the diagonal
allocation. -/
example : ¬ ownGoodMarket.IsEquilibrium ![2, 1] ownGoodAllocation := by
  intro h
  have := congrFun (ownGoodMarket_isEquilibrium.2 _ h) 0
  norm_num at this

/-- Splitting each good equally between the buyers is feasible with positive utilities but is
not optimal: its product `(1 / 2) * (1 / 2) ^ 2` is below that of the diagonal allocation. -/
example : ¬ ownGoodMarket.IsEisenbergGaleOptimal (fun _ _ => 1 / 2) := by
  intro h
  have hmax := (ownGoodMarket.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le.mp h).2
    ownGoodAllocation (ownGoodMarket_isEisenbergGaleOptimal.1)
  have hdiag : ownGoodMarket.eisenbergGaleProduct ownGoodAllocation = 1 := by
    simp [eisenbergGaleProduct, ownGoodMarket, ownGoodAllocation, dotProduct]
  have hhalf : ownGoodMarket.eisenbergGaleProduct (fun _ _ => 1 / 2) < 1 := by
    have hu : ∀ i, ownGoodMarket.utility i ⬝ᵥ (fun _ => (1 : ℝ) / 2) = 1 / 2 := by
      intro i
      simp [ownGoodMarket, dotProduct]
    simp only [eisenbergGaleProduct, Fin.prod_univ_two, hu]
    have h1 : ((1 : ℝ) / 2) ^ ownGoodMarket.budget 0 < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (ownGoodMarket.budget_pos 0)
    have h2 : ((1 : ℝ) / 2) ^ ownGoodMarket.budget 1 ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (ownGoodMarket.budget_pos 1).le
    have h0 : 0 ≤ ((1 : ℝ) / 2) ^ ownGoodMarket.budget 0 := Real.rpow_nonneg (by norm_num) _
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    rw [mul_one] at h3
    linarith
  rw [hdiag] at hmax
  linarith

/-! ### The zero-utility boundary -/

/-- The zero allocation is feasible but not optimal. -/
example : ¬ ∀ x : Unit → Unit → ℝ, IsFeasible x → halfValueMarket.IsEisenbergGaleOptimal x :=
  fun h => halfValueMarket_zero_boundary.2.2.1 (h 0 halfValueMarket_zero_boundary.1)

/-- Maximizing the total-logarithm expression over all feasible allocations would be the wrong
program: the zero allocation beats the optimum there. -/
example : ∃ x : Unit → Unit → ℝ, IsFeasible x ∧
    halfValueMarket.eisenbergGaleObjective (fun _ _ => 1) <
      halfValueMarket.eisenbergGaleObjective x :=
  ⟨0, halfValueMarket_zero_boundary.1, halfValueMarket_zero_boundary.2.2.2.2⟩

/-- The product is the right surrogate: it is zero at the zero allocation and positive at the
optimum. -/
example : halfValueMarket.eisenbergGaleProduct 0 <
    halfValueMarket.eisenbergGaleProduct (fun _ _ => 1) := by
  rw [halfValueMarket_zero_boundary.2.2.2.1]
  simp [eisenbergGaleProduct, halfValueMarket, dotProduct]
