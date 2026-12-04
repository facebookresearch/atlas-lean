/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FisherEquilibriumOptimality

open MathlibExt.Economics Matrix

/-! ## Tied market: two buyers and two goods valued alike

Both buyers have budget `1` and value both goods at `1`. At prices `(1, 1)` both the split
`x i j = 1/2` and the two assignments of one whole good to each buyer are equilibria, so the
Eisenberg–Gale program has several optimal allocations, all giving each buyer utility `1`. -/

/-- Two buyers with budget `1`, both valuing both goods at `1`. -/
noncomputable def tiedMarket : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := fun _ => 1
  utility := fun _ _ => 1
  budget_pos := by intro i; norm_num
  utility_nonneg := by intro i j; norm_num
  exists_valued_good := by intro i; exact ⟨0, one_pos⟩
  exists_valuing_buyer := by intro j; exact ⟨0, one_pos⟩

/-- Buyer `0` receives good `0` and buyer `1` receives good `1`. -/
def tiedAssign : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Every buyer receives half of every good. -/
noncomputable def tiedSplit : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

theorem tiedAssign_isEquilibrium : tiedMarket.IsEquilibrium ![1, 1] tiedAssign := by
  refine tiedMarket.isEquilibrium_iff_satisfiesEquilibriumConditions.mpr
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tiedAssign]
  · intro j; fin_cases j <;> norm_num [tiedAssign, Fin.sum_univ_two]
  · intro j _; fin_cases j <;> norm_num [tiedAssign, Fin.sum_univ_two]
  · intro i j _ k; fin_cases j <;> fin_cases k <;> norm_num [tiedMarket]
  · intro i; fin_cases i <;> norm_num [tiedMarket, tiedAssign, dotProduct, Fin.sum_univ_two]

theorem tiedSplit_isEquilibrium : tiedMarket.IsEquilibrium ![1, 1] tiedSplit := by
  refine tiedMarket.isEquilibrium_iff_satisfiesEquilibriumConditions.mpr
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tiedSplit]
  · intro j; fin_cases j <;> norm_num [tiedSplit, Fin.sum_univ_two]
  · intro j _; fin_cases j <;> norm_num [tiedSplit, Fin.sum_univ_two]
  · intro i j _ k; fin_cases j <;> fin_cases k <;> norm_num [tiedMarket]
  · intro i; fin_cases i <;> norm_num [tiedMarket, tiedSplit, dotProduct, Fin.sum_univ_two]

/-- Both equilibrium allocations of the tied market are optimal for the Eisenberg–Gale program. -/
theorem tiedAssign_isEisenbergGaleOptimal : tiedMarket.IsEisenbergGaleOptimal tiedAssign :=
  tiedAssign_isEquilibrium.isEisenbergGaleOptimal

theorem tiedSplit_isEisenbergGaleOptimal : tiedMarket.IsEisenbergGaleOptimal tiedSplit :=
  tiedSplit_isEquilibrium.isEisenbergGaleOptimal

/-- The two optima are distinct allocations: optimal allocations need not be unique. -/
theorem tiedAssign_ne_tiedSplit : tiedAssign ≠ tiedSplit := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [tiedAssign, tiedSplit] at h00

/-- The two optima give every buyer the same utility. -/
example (i : Fin 2) :
    tiedMarket.utility i ⬝ᵥ tiedAssign i = tiedMarket.utility i ⬝ᵥ tiedSplit i := by
  fin_cases i <;> norm_num [tiedMarket, tiedAssign, tiedSplit, dotProduct, Fin.sum_univ_two]

/-- The equilibrium prices `(1, 1)` are themselves the marginal-rate prices of the optimum
`tiedSplit`: each rate `budget i * utility i j / (utility i ⬝ᵥ x i)` equals `1`. -/
example (i j : Fin 2) :
    tiedMarket.budget i * tiedMarket.utility i j / (tiedMarket.utility i ⬝ᵥ tiedSplit i) =
      (![1, 1] : Fin 2 → ℝ) j :=
  tiedSplit_isEquilibrium.price_ratio_le.2 i j (by fin_cases i <;> fin_cases j <;>
    norm_num [tiedSplit])

/-! ### Boundary cases in the tied market -/

/-- **Rescaled prices are not equilibrium prices.** Optimality is a property of the allocation,
but the certificate is tied to the prices: at `(2, 2)` with fixed budgets `1`, buyer `0` cannot
afford her bundle `tiedAssign 0`, so `(2, 2)` is not an equilibrium price for the optimal
allocation `tiedAssign`. -/
theorem not_isEquilibrium_tiedAssign_two : ¬ tiedMarket.IsEquilibrium ![2, 2] tiedAssign := by
  intro h
  have h0 := h.sum_price_eq
  norm_num [tiedMarket, Fin.sum_univ_two] at h0

/-- **A feasible allocation leaving a buyer with nothing is not optimal.** Giving both goods to
buyer `0` is feasible, but buyer `1` receives utility `0`, outside the domain of the logarithm,
so the allocation is not optimal; by the Eisenberg–Gale theorem no prices make it an
equilibrium. -/
def tiedAllToZero : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

theorem tiedAllToZero_isFeasible : LinearFisherMarket.IsFeasible tiedAllToZero := by
  refine ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tiedAllToZero]
  · intro j; fin_cases j <;> norm_num [tiedAllToZero, Fin.sum_univ_two]

theorem not_isEisenbergGaleOptimal_tiedAllToZero :
    ¬ tiedMarket.IsEisenbergGaleOptimal tiedAllToZero := by
  intro h
  have h1 := h.2.1 1
  norm_num [tiedMarket, tiedAllToZero, dotProduct, Fin.sum_univ_two] at h1

theorem not_exists_isEquilibrium_tiedAllToZero :
    ¬ ∃ p, tiedMarket.IsEquilibrium p tiedAllToZero := by
  rw [← LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_isEquilibrium]
  exact not_isEisenbergGaleOptimal_tiedAllToZero

/-! ## One good shared by two buyers with arbitrary positive budgets

Buyers with budgets `a, b > 0` value the single good at `1`. The price `a + b` and the
proportional split `(a / (a + b), b / (a + b))` form an equilibrium, so the proportional split is
optimal for every choice of positive budgets. -/

/-- One good, two buyers with positive budgets `a` and `b` and utility `1`. -/
noncomputable def shareMarket (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    LinearFisherMarket (Fin 2) (Fin 1) where
  budget := ![a, b]
  utility := fun _ _ => 1
  budget_pos := by intro i; fin_cases i <;> simpa
  utility_nonneg := by intro i j; norm_num
  exists_valued_good := by intro i; exact ⟨0, one_pos⟩
  exists_valuing_buyer := by intro j; exact ⟨0, one_pos⟩

/-- The proportional split of the good. -/
noncomputable def shareSplit (a b : ℝ) : Fin 2 → Fin 1 → ℝ :=
  ![![a / (a + b)], ![b / (a + b)]]

theorem shareSplit_isEquilibrium (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (shareMarket a b ha hb).IsEquilibrium ![a + b] (shareSplit a b) := by
  have hab : 0 < a + b := add_pos ha hb
  refine (shareMarket a b ha hb).isEquilibrium_iff_satisfiesEquilibriumConditions.mpr
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j; simpa using hab.le
  · intro i j; fin_cases i <;> fin_cases j
    · simpa [shareSplit] using div_nonneg ha.le hab.le
    · simpa [shareSplit] using div_nonneg hb.le hab.le
  · intro j; fin_cases j
    simp only [shareSplit, Fin.sum_univ_two]
    norm_num
    rw [← add_div, div_self hab.ne']
  · intro j _; fin_cases j
    simp only [shareSplit, Fin.sum_univ_two]
    norm_num
    rw [← add_div, div_self hab.ne']
  · intro i j _ k; fin_cases j; fin_cases k; exact le_refl _
  · intro i; fin_cases i
    · simp only [shareMarket, shareSplit, dotProduct, Fin.sum_univ_one]
      norm_num
      field_simp
    · simp only [shareMarket, shareSplit, dotProduct, Fin.sum_univ_one]
      norm_num
      field_simp

/-- For all positive budgets, the proportional split is optimal for the Eisenberg–Gale
program. -/
theorem shareSplit_isEisenbergGaleOptimal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (shareMarket a b ha hb).IsEisenbergGaleOptimal (shareSplit a b) :=
  (shareSplit_isEquilibrium a b ha hb).isEisenbergGaleOptimal

/-- The proportional split read off as an instance: budgets `1` and `3` give the split
`(1/4, 3/4)` at price `4`. -/
example : (shareMarket 1 3 one_pos (by norm_num)).IsEisenbergGaleOptimal (shareSplit 1 3) :=
  shareSplit_isEisenbergGaleOptimal 1 3 one_pos (by norm_num)

/-! ## A buyer valuing only one good

Buyer `0` values only good `0`; buyer `1` values both goods at `1`; both budgets are `1`. At
prices `(1, 1)` buyer `0` buys good `0` and buyer `1` buys good `1`, a buyer with a zero
valuation receiving none of that good. The equilibrium is optimal, and the marginal-rate bound
holds strictly at the zero valuation. -/

/-- Buyer `0` values only good `0`; buyer `1` values both goods. -/
noncomputable def oneSidedMarket : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := fun _ => 1
  utility := ![![1, 0], ![1, 1]]
  budget_pos := by intro i; norm_num
  utility_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  exists_valued_good := by intro i; exact ⟨0, by fin_cases i <;> norm_num⟩
  exists_valuing_buyer := by intro j; exact ⟨1, by fin_cases j <;> norm_num⟩

theorem oneSided_isEquilibrium : oneSidedMarket.IsEquilibrium ![1, 1] tiedAssign := by
  refine oneSidedMarket.isEquilibrium_iff_satisfiesEquilibriumConditions.mpr
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tiedAssign]
  · intro j; fin_cases j <;> norm_num [tiedAssign, Fin.sum_univ_two]
  · intro j _; fin_cases j <;> norm_num [tiedAssign, Fin.sum_univ_two]
  · intro i j hx k
    revert hx
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [oneSidedMarket, tiedAssign]
  · intro i
    fin_cases i <;> norm_num [oneSidedMarket, tiedAssign, dotProduct, Fin.sum_univ_two]

theorem oneSided_isEisenbergGaleOptimal : oneSidedMarket.IsEisenbergGaleOptimal tiedAssign :=
  oneSided_isEquilibrium.isEisenbergGaleOptimal

/-- At the zero valuation the marginal-rate bound is strict: `budget 0 * utility 0 1 = 0 < 1`. -/
example : oneSidedMarket.budget 0 * oneSidedMarket.utility 0 1 <
    (![1, 1] : Fin 2 → ℝ) 1 * (oneSidedMarket.utility 0 ⬝ᵥ tiedAssign 0) := by
  norm_num [oneSidedMarket, tiedAssign, dotProduct, Fin.sum_univ_two]

/-! ## The price certificate applied directly -/

/-- The certificate theorem proves optimality without building an equilibrium: for the tied
market and `tiedSplit`, the prices `(1, 1)` are nonnegative, total `2 = 1 + 1`, and bound every
marginal rate. -/
example : tiedMarket.IsEisenbergGaleOptimal tiedSplit := by
  refine LinearFisherMarket.isEisenbergGaleOptimal_of_price_certificate (p := ![1, 1])
    tiedSplit_isEquilibrium.2.1 ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [tiedMarket, tiedSplit, dotProduct, Fin.sum_univ_two]
  · intro j; fin_cases j <;> norm_num
  · norm_num [tiedMarket, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [tiedMarket, tiedSplit, dotProduct, Fin.sum_univ_two]

/-- The optimality conditions, read through the characterization, return positive prices at
which every good of the optimum `tiedAssign` is fully sold. -/
example : ∃ p : Fin 2 → ℝ, (∀ j, 0 < p j) ∧ ∀ j, ∑ i, tiedAssign i j = 1 := by
  obtain ⟨-, -, p, hp, -, -, hfull⟩ :=
    LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_price_ratio_le.mp
      tiedAssign_isEisenbergGaleOptimal
  exact ⟨p, hp, hfull⟩

#print axioms LinearFisherMarket.isEisenbergGaleOptimal_of_price_certificate
#print axioms LinearFisherMarket.IsEquilibrium.utility_pos
#print axioms LinearFisherMarket.IsEquilibrium.budget_mul_utility_le
#print axioms LinearFisherMarket.IsEquilibrium.price_ratio_le
#print axioms LinearFisherMarket.IsEquilibrium.sum_price_eq
#print axioms LinearFisherMarket.IsEquilibrium.isEisenbergGaleOptimal
#print axioms LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_isEquilibrium
#print axioms LinearFisherMarket.isEisenbergGaleOptimal_iff_exists_price_ratio_le
#print axioms shareSplit_isEisenbergGaleOptimal
#print axioms not_exists_isEquilibrium_tiedAllToZero
