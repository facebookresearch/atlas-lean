/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarketEisenbergGale
public import Domains.Economics.FisherEquilibriumOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! # Geometry of Fisher equilibria: convex optima, unique utilities and unique prices

For a linear Fisher market, Vazirani's Theorem 5.1 (_Algorithmic Game Theory_, §5.2) states,
besides existence and rationality, that the set of equilibrium allocations is convex and that
the equilibrium utilities and prices are unique; its proof identifies the equilibrium
allocations with the optimal solutions of the Eisenberg–Gale program (5.1). This file proves
the convexity and uniqueness parts only, taking that identification from
`Domains.Economics.LinearFisherMarketEisenbergGale` and
`Domains.Economics.FisherEquilibriumOptimality`; it proves neither existence nor the rationality
and bit-size claims.

The objective `∑ i, budget i * log (utility i ⬝ᵥ x i)` depends on `x` only through the utility
vector, and it is a positively weighted sum of strictly concave functions of the utilities.
Hence two optimal allocations have the same utility vector: otherwise their midpoint, which is
feasible, would have strictly larger objective. Consequently the optimal allocations are
exactly the feasible allocations with the optimal utility vector, and form a convex set.
Allocations themselves need not be unique (see `DomainsTest.Economics.FisherEquilibriumGeometry`
for two distinct optimal allocations).

At an equilibrium `(p, x)`, `budget i * utility i j / (utility i ⬝ᵥ x i) ≤ p j`, with equality
whenever `0 < x i j` (`IsEquilibrium.price_ratio_le`); since every good is fully sold, `p j` is
the greatest of these numbers. The prices are therefore
determined by the utility vector, and, equilibrium allocations being Eisenberg–Gale optimal
(`IsEquilibrium.isEisenbergGaleOptimal`), the equilibrium prices are unique. In particular the
prices of any given equilibrium support every optimal allocation.

## Main results

* `LinearFisherMarket.convex_setOf_isFeasible`: the feasible allocations form a convex set.
* `LinearFisherMarket.eisenbergGaleObjective_midpoint_gt`: weighted strict concavity of the
  objective at the midpoint of two allocations with positive, different utility vectors.
* `LinearFisherMarket.IsEisenbergGaleOptimal.utility_eq`: optimal allocations give every buyer
  the same utility.
* `LinearFisherMarket.IsEisenbergGaleOptimal.isEisenbergGaleOptimal_iff`: the optimal
  allocations are the feasible allocations with the optimal utility vector.
* `LinearFisherMarket.convex_setOf_isEisenbergGaleOptimal`: the optimal allocations form a
  convex set.
* `LinearFisherMarket.IsEquilibrium.isGreatest_price`: an equilibrium price is the largest
  weighted marginal rate `budget i * utility i j / (utility i ⬝ᵥ x i)`.
* `LinearFisherMarket.IsEquilibrium.price_eq_of_utility_eq`: equilibria with the same utility
  vector have the same prices.
* `LinearFisherMarket.IsEquilibrium.utility_eq` and `LinearFisherMarket.IsEquilibrium.price_eq`:
  all equilibria have the same utilities and the same prices.
* `LinearFisherMarket.IsEisenbergGaleOptimal.isEquilibrium`: the prices of any equilibrium
  support every optimal allocation.
* `LinearFisherMarket.convex_setOf_exists_isEquilibrium`: the equilibrium allocations form a
  convex set.
* `LinearFisherMarket.convex_setOf_isEquilibrium`: for fixed prices, the equilibrium
  allocations form a convex set.

## References

* V. V. Vazirani, *Combinatorial algorithms for market equilibria*, Chapter 5 of
  _Algorithmic Game Theory_, edited by N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani,
  Cambridge University Press, 2007, §5.2, program (5.1) and Theorem 5.1 (convexity of the set
  of equilibria and uniqueness of equilibrium utilities and prices).
* E. Eisenberg and D. Gale, "Consensus of subjective probabilities: the pari-mutuel method",
  _Ann. Math. Statist._ 30 (1959), 165–168.
-/

namespace MathlibExt.Economics

open Matrix

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G] {M : LinearFisherMarket B G}

/-! ### Convexity of the feasible region and of the optimum -/

omit [Fintype G] in
/-- **The feasible allocations form a convex set.** -/
theorem convex_setOf_isFeasible : Convex ℝ {x : B → G → ℝ | IsFeasible x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i j)) (mul_nonneg hb (hy.1 i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : a * ∑ i, x i j ≤ a * 1 := mul_le_mul_of_nonneg_left (hx.2 j) ha
    have h2 : b * ∑ i, y i j ≤ b * 1 := mul_le_mul_of_nonneg_left (hy.2 j) hb
    linarith

omit [Fintype B] in
/-- The utility of a buyer is linear in the allocation. -/
theorem utility_dotProduct_smul_add (i : B) (a b : ℝ) (x y : B → G → ℝ) :
    M.utility i ⬝ᵥ (a • x + b • y) i
      = a * (M.utility i ⬝ᵥ x i) + b * (M.utility i ⬝ᵥ y i) := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- The Eisenberg–Gale objective depends on an allocation only through its utility vector. -/
theorem eisenbergGaleObjective_congr {x y : B → G → ℝ}
    (h : ∀ i, M.utility i ⬝ᵥ x i = M.utility i ⬝ᵥ y i) :
    M.eisenbergGaleObjective x = M.eisenbergGaleObjective y := by
  unfold eisenbergGaleObjective
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- **Weighted strict concavity of the Eisenberg–Gale objective.** If `x` and `y` give every
buyer positive utility and some buyer different utilities, the objective at their midpoint is
strictly larger than the average of their objectives: `log` is strictly concave on the
positive reals and the budgets are positive. Feasibility plays no role here. -/
theorem eisenbergGaleObjective_midpoint_gt {x y : B → G → ℝ}
    (hx : ∀ i, 0 < M.utility i ⬝ᵥ x i) (hy : ∀ i, 0 < M.utility i ⬝ᵥ y i)
    (hne : ∃ i, M.utility i ⬝ᵥ x i ≠ M.utility i ⬝ᵥ y i) :
    (M.eisenbergGaleObjective x + M.eisenbergGaleObjective y) / 2
      < M.eisenbergGaleObjective ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hleft : (M.eisenbergGaleObjective x + M.eisenbergGaleObjective y) / 2
      = ∑ i, M.budget i * ((1 / 2) * Real.log (M.utility i ⬝ᵥ x i)
          + (1 / 2) * Real.log (M.utility i ⬝ᵥ y i)) := by
    unfold eisenbergGaleObjective
    rw [div_eq_iff two_ne_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hright : M.eisenbergGaleObjective ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
      = ∑ i, M.budget i * Real.log ((1 / 2) * (M.utility i ⬝ᵥ x i)
          + (1 / 2) * (M.utility i ⬝ᵥ y i)) := by
    unfold eisenbergGaleObjective
    exact Finset.sum_congr rfl fun i _ => by rw [utility_dotProduct_smul_add]
  rw [hleft, hright]
  apply Finset.sum_lt_sum
  · intro i _
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (hx i))
      (Set.mem_Ioi.mpr (hy i)) hhalf.le hhalf.le hsum
    simp only [smul_eq_mul] at hc
    exact mul_le_mul_of_nonneg_left hc (M.budget_pos i).le
  · obtain ⟨i, hi⟩ := hne
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr (hx i))
      (Set.mem_Ioi.mpr (hy i)) hi hhalf hhalf hsum
    simp only [smul_eq_mul] at hc
    exact mul_lt_mul_of_pos_left hc (M.budget_pos i)

/-- **Optimal utilities are unique.** Two optimal solutions of the Eisenberg–Gale program give
every buyer the same utility. The allocations themselves need not agree. -/
theorem IsEisenbergGaleOptimal.utility_eq {x y : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) (hy : M.IsEisenbergGaleOptimal y) (i : B) :
    M.utility i ⬝ᵥ x i = M.utility i ⬝ᵥ y i := by
  by_contra hi
  have hxy : M.eisenbergGaleObjective x = M.eisenbergGaleObjective y :=
    le_antisymm (hy.2.2 x hx.1 hx.2.1) (hx.2.2 y hy.1 hy.2.1)
  have hzfeas : IsFeasible ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    convex_setOf_isFeasible hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hzpos : ∀ k, 0 < M.utility k ⬝ᵥ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) k := by
    intro k
    rw [utility_dotProduct_smul_add]
    have := hx.2.1 k
    have := hy.2.1 k
    positivity
  have hlt := eisenbergGaleObjective_midpoint_gt hx.2.1 hy.2.1 ⟨i, hi⟩
  have hle := hx.2.2 _ hzfeas hzpos
  rw [← hxy] at hlt
  linarith

/-- A feasible allocation with the same utility vector as an optimal one is optimal. -/
theorem IsEisenbergGaleOptimal.of_utility_eq {x y : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) (hy : IsFeasible y)
    (h : ∀ i, M.utility i ⬝ᵥ y i = M.utility i ⬝ᵥ x i) : M.IsEisenbergGaleOptimal y := by
  refine ⟨hy, fun i => (h i).symm ▸ hx.2.1 i, fun z hz hzpos => ?_⟩
  rw [eisenbergGaleObjective_congr h]
  exact hx.2.2 z hz hzpos

/-- **The optimal set is a utility fiber.** Given one optimal allocation `x`, the optimal
allocations are exactly the feasible allocations giving every buyer the utility she gets
at `x`. -/
theorem IsEisenbergGaleOptimal.isEisenbergGaleOptimal_iff {x y : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    M.IsEisenbergGaleOptimal y ↔
      IsFeasible y ∧ ∀ i, M.utility i ⬝ᵥ y i = M.utility i ⬝ᵥ x i :=
  ⟨fun hy => ⟨hy.1, fun i => hy.utility_eq hx i⟩, fun h => hx.of_utility_eq h.1 h.2⟩

/-- **The optimal allocations form a convex set** (AGT, Theorem 5.1). -/
theorem convex_setOf_isEisenbergGaleOptimal :
    Convex ℝ {x : B → G → ℝ | M.IsEisenbergGaleOptimal x} := by
  intro x hx y hy a b ha hb hab
  refine IsEisenbergGaleOptimal.of_utility_eq hx
    (convex_setOf_isFeasible hx.1 hy.1 ha hb hab) fun i => ?_
  rw [utility_dotProduct_smul_add, ← hx.utility_eq hy i]
  linear_combination (M.utility i ⬝ᵥ x i) * hab

/-! ### Equilibrium prices from the utility vector -/

/-- **An equilibrium price is the largest weighted marginal rate.** At an equilibrium `(p, x)`,
`p j` is the greatest of the numbers `budget i * utility i j / (utility i ⬝ᵥ x i)`: each is at
most `p j`, and the good, being fully sold at its positive price, goes partly to some buyer,
whose number is `p j`. These are the prices of the given equilibrium, computed from its
own allocation. -/
theorem IsEquilibrium.isGreatest_price {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) (j : G) :
    IsGreatest (Set.range fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i))
      (p j) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, 0 < x i j := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i, x i j ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      have hfull := h.2.2.2 j (h.price_pos j)
      linarith
    exact ⟨i, h.price_ratio_le.2 i j hi⟩
  · rintro _ ⟨i, rfl⟩
    exact h.price_ratio_le.1 i j

/-- **Utilities determine equilibrium prices.** Two equilibria whose allocations give every
buyer the same utility have the same prices. -/
theorem IsEquilibrium.price_eq_of_utility_eq {p q : G → ℝ} {x y : B → G → ℝ}
    (hpx : M.IsEquilibrium p x) (hqy : M.IsEquilibrium q y)
    (h : ∀ i, M.utility i ⬝ᵥ x i = M.utility i ⬝ᵥ y i) : p = q := by
  funext j
  have h1 := hpx.isGreatest_price j
  have h2 := hqy.isGreatest_price j
  have hfun : (fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i))
      = fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ y i) :=
    funext fun i => by rw [h i]
  rw [hfun] at h1
  exact h1.unique h2

/-! ### Uniqueness of equilibrium utilities and prices -/

/-- **Equilibrium utilities are unique** (AGT, Theorem 5.1). Any two equilibria give every
buyer the same utility, their allocations being Eisenberg–Gale optimal. -/
theorem IsEquilibrium.utility_eq {p q : G → ℝ} {x y : B → G → ℝ}
    (hpx : M.IsEquilibrium p x) (hqy : M.IsEquilibrium q y) (i : B) :
    M.utility i ⬝ᵥ x i = M.utility i ⬝ᵥ y i :=
  hpx.isEisenbergGaleOptimal.utility_eq hqy.isEisenbergGaleOptimal i

/-- **Equilibrium prices are unique** (AGT, Theorem 5.1). Any two equilibria have the same
prices, although their allocations may differ. -/
theorem IsEquilibrium.price_eq {p q : G → ℝ} {x y : B → G → ℝ}
    (hpx : M.IsEquilibrium p x) (hqy : M.IsEquilibrium q y) : p = q :=
  hpx.price_eq_of_utility_eq hqy (hpx.utility_eq hqy)

/-- **The prices of an equilibrium support every optimal allocation.** If `(q, y)` is an
equilibrium and `x` is an optimal solution of the Eisenberg–Gale program, then `(q, x)` is an
equilibrium: the prices that `x` admits as an optimum coincide with `q`. -/
theorem IsEisenbergGaleOptimal.isEquilibrium {q : G → ℝ} {x y : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) (hqy : M.IsEquilibrium q y) : M.IsEquilibrium q x := by
  obtain ⟨p, hp⟩ := hx.exists_isEquilibrium
  rwa [hp.price_eq hqy] at hp

/-- Given an equilibrium `(q, y)`, the optimal allocations are exactly the allocations forming
an equilibrium with the same prices `q`. -/
theorem IsEquilibrium.isEisenbergGaleOptimal_iff {q : G → ℝ} {x y : B → G → ℝ}
    (hqy : M.IsEquilibrium q y) : M.IsEisenbergGaleOptimal x ↔ M.IsEquilibrium q x :=
  ⟨fun hx => hx.isEquilibrium hqy, fun h => h.isEisenbergGaleOptimal⟩

/-- **For fixed prices, the equilibrium allocations form a convex set** (AGT, Theorem 5.1).
The set is empty unless `q` is the equilibrium price vector, and is then the convex set of
optimal allocations. -/
theorem convex_setOf_isEquilibrium (q : G → ℝ) :
    Convex ℝ {x : B → G → ℝ | M.IsEquilibrium q x} := by
  rcases Set.eq_empty_or_nonempty {x : B → G → ℝ | M.IsEquilibrium q x} with h | ⟨y, hy⟩
  · rw [h]
    exact convex_empty
  · have hset : {x : B → G → ℝ | M.IsEquilibrium q x}
        = {x : B → G → ℝ | M.IsEisenbergGaleOptimal x} :=
      Set.ext fun x => (IsEquilibrium.isEisenbergGaleOptimal_iff hy).symm
    rw [hset]
    exact convex_setOf_isEisenbergGaleOptimal

/-- **The equilibrium allocations form a convex set** (AGT, Theorem 5.1). They are the
optimal solutions of the Eisenberg–Gale program. -/
theorem convex_setOf_exists_isEquilibrium :
    Convex ℝ {x : B → G → ℝ | ∃ p, M.IsEquilibrium p x} := by
  have hset : {x : B → G → ℝ | ∃ p, M.IsEquilibrium p x}
      = {x : B → G → ℝ | M.IsEisenbergGaleOptimal x} :=
    Set.ext fun _ => isEisenbergGaleOptimal_iff_exists_isEquilibrium.symm
  rw [hset]
  exact convex_setOf_isEisenbergGaleOptimal

end LinearFisherMarket

end MathlibExt.Economics
