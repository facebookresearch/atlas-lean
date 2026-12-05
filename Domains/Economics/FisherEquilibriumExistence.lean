/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarketEisenbergGale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Existence of Eisenberg–Gale optima and of linear Fisher market equilibria

The Eisenberg–Gale program of a linear Fisher market maximizes
`∑ i, budget i * log (utility i ⬝ᵥ x i)` over the feasible allocations. The logarithm is
undefined (the objective is `-∞`) where some buyer receives zero utility, so the program is not
a continuous function on the compact feasible region, and attainment needs an argument. This
file gives it by exponentiating: the *Eisenberg–Gale product*
`∏ i, (utility i ⬝ᵥ x i) ^ budget i` (real powers with positive exponents of nonnegative linear
utilities) is continuous on all allocations and attains its maximum on the compact feasible
region. A feasible allocation with positive utilities (`exists_isFeasible_forall_pos`) makes the
maximum positive, so a maximizer gives every buyer positive utility, and on allocations with
positive utilities the logarithm of the product is the Eisenberg–Gale objective. Hence an
optimal solution of the program exists, and the necessity half of the Eisenberg–Gale theorem
(`IsEisenbergGaleOptimal.exists_isEquilibrium`) turns it into a market equilibrium.

No optimum, multiplier or equilibrium is assumed: the only inputs are the standing assumptions
of `LinearFisherMarket` (finitely many buyers and goods, unit supplies, positive budgets,
nonnegative utilities, every buyer valuing some good and every good valued by some buyer).

## Main definitions and results

* `LinearFisherMarket.eisenbergGaleProduct`: the product `∏ i, (utility i ⬝ᵥ x i) ^ budget i`.
* `LinearFisherMarket.isCompact_setOf_isFeasible`: the feasible allocations form a compact set.
* `LinearFisherMarket.continuous_eisenbergGaleProduct`: the product is continuous.
* `LinearFisherMarket.eisenbergGaleProduct_eq_zero`: a buyer with zero utility makes the product
  zero (the zero-utility boundary, where the Eisenberg–Gale objective is `-∞`).
* `LinearFisherMarket.log_eisenbergGaleProduct`: on positive utilities the logarithm of the
  product is `eisenbergGaleObjective`.
* `LinearFisherMarket.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le`: the optimal
  solutions of the program are exactly the feasible maximizers of the product.
* `LinearFisherMarket.exists_isEisenbergGaleOptimal`: **the Eisenberg–Gale program attains its
  optimum.**
* `LinearFisherMarket.exists_isEquilibrium`: **every linear Fisher market has an equilibrium.**

## References

* E. Eisenberg and D. Gale, *Consensus of subjective probabilities: the pari-mutuel method*,
  _Ann. Math. Statist._ 30 (1959), 165–168: the Eisenberg–Gale convex program.
* V. V. Vazirani, *Combinatorial algorithms for market equilibria*, Chapter 5 of
  _Algorithmic Game Theory_, edited by N. Nisan, T. Roughgarden, É. Tardos and
  V. V. Vazirani, Cambridge University Press, 2007, §5.2: program (5.1) and Theorem 5.1, whose
  proof shows that an optimal solution of the program gives equilibrium allocations and prices;
  together with the attainment of the optimum proved here this gives existence of equilibrium.
-/

namespace MathlibExt.Economics

open Matrix

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]

omit [Fintype G] in
/-- In a feasible allocation no buyer receives more than the unit supply of a good. -/
private theorem IsFeasible.le_one {x : B → G → ℝ} (hx : IsFeasible x) (i : B) (j : G) : x i j ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun i' => x i' j) (fun i' _ => hx.1 i' j)
    (Finset.mem_univ i)) (hx.2 j)

omit [Fintype G] in
/-- **The feasible region is compact.** The feasible allocations of a market with finitely many
buyers and goods form a closed subset of the box `[0, 1]^(B × G)`. -/
theorem isCompact_setOf_isFeasible : IsCompact {x : B → G → ℝ | IsFeasible x} := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : B => Set.pi Set.univ fun _ : G => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : B → G → ℝ | ∀ i j, 0 ≤ x i j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed {x : B → G → ℝ | ∀ j, ∑ i, x i j ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le
        (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
    exact h1.inter h2
  · intro x hx i _ j _
    exact ⟨hx.1 i j, hx.le_one i j⟩

variable (M : LinearFisherMarket B G)

/-- **Eisenberg–Gale product.** The product `∏ i, (utility i ⬝ᵥ x i) ^ budget i` of the buyers'
utilities raised to their budgets (real powers). Its logarithm is the Eisenberg–Gale objective
where every utility is positive (`log_eisenbergGaleProduct`), and unlike the objective it is
continuous everywhere and vanishes at the zero-utility boundary. -/
noncomputable def eisenbergGaleProduct (x : B → G → ℝ) : ℝ :=
  ∏ i, (M.utility i ⬝ᵥ x i) ^ M.budget i

omit [Fintype B] in
/-- A buyer's utility is continuous in the allocation. -/
private theorem continuous_utility_dotProduct (i : B) :
    Continuous fun x : B → G → ℝ => M.utility i ⬝ᵥ x i := by
  unfold dotProduct
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- **The Eisenberg–Gale product is continuous**, the exponents `budget i` being positive. -/
theorem continuous_eisenbergGaleProduct : Continuous M.eisenbergGaleProduct := by
  unfold eisenbergGaleProduct
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_rpow_const (M.budget_pos i).le).comp (M.continuous_utility_dotProduct i)

/-- At a feasible allocation every buyer's utility is nonnegative. -/
private theorem utility_dotProduct_nonneg {x : B → G → ℝ} (hx : IsFeasible x) (i : B) :
    0 ≤ M.utility i ⬝ᵥ x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (M.utility_nonneg i j) (hx.1 i j)

/-- The Eisenberg–Gale product is nonnegative at a feasible allocation. -/
private theorem eisenbergGaleProduct_nonneg {x : B → G → ℝ} (hx : IsFeasible x) :
    0 ≤ M.eisenbergGaleProduct x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (M.utility_dotProduct_nonneg hx i) _

/-- The Eisenberg–Gale product is positive when every buyer's utility is positive. -/
private theorem eisenbergGaleProduct_pos {x : B → G → ℝ} (h : ∀ i, 0 < M.utility i ⬝ᵥ x i) :
    0 < M.eisenbergGaleProduct x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (h i) _

/-- **Zero-utility boundary.** If some buyer receives zero utility, the Eisenberg–Gale product
is zero, since her budget is a positive exponent. There the Eisenberg–Gale objective is `-∞`;
the value `eisenbergGaleObjective` computes with `Real.log 0 = 0` is not the program's. -/
theorem eisenbergGaleProduct_eq_zero {x : B → G → ℝ} {i : B}
    (h : M.utility i ⬝ᵥ x i = 0) : M.eisenbergGaleProduct x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, Real.zero_rpow (M.budget_pos i).ne'])

/-- At a feasible allocation the Eisenberg–Gale product is positive exactly when every buyer's
utility is positive. -/
private theorem eisenbergGaleProduct_pos_iff {x : B → G → ℝ} (hx : IsFeasible x) :
    0 < M.eisenbergGaleProduct x ↔ ∀ i, 0 < M.utility i ⬝ᵥ x i := by
  refine ⟨fun hP i => ?_, M.eisenbergGaleProduct_pos⟩
  rcases (M.utility_dotProduct_nonneg hx i).lt_or_eq with h | h
  · exact h
  · rw [M.eisenbergGaleProduct_eq_zero h.symm] at hP
    exact absurd hP (lt_irrefl 0)

/-- On allocations giving every buyer positive utility, the logarithm of the Eisenberg–Gale
product is the Eisenberg–Gale objective `∑ i, budget i * log (utility i ⬝ᵥ x i)`. -/
theorem log_eisenbergGaleProduct {x : B → G → ℝ} (h : ∀ i, 0 < M.utility i ⬝ᵥ x i) :
    Real.log (M.eisenbergGaleProduct x) = M.eisenbergGaleObjective x := by
  unfold eisenbergGaleProduct eisenbergGaleObjective
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (h i) _).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (h i) _

/-- **Optima of the program are the maximizers of the product.** A feasible allocation is an
optimal solution of the Eisenberg–Gale program if and only if it maximizes the Eisenberg–Gale
product over all feasible allocations, including those giving some buyer zero utility. -/
theorem isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le {x : B → G → ℝ} :
    M.IsEisenbergGaleOptimal x ↔
      IsFeasible x ∧ ∀ y, IsFeasible y → M.eisenbergGaleProduct y ≤ M.eisenbergGaleProduct x := by
  constructor
  · rintro ⟨hx, hpos, hopt⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_cases hypos : ∀ i, 0 < M.utility i ⬝ᵥ y i
    · rw [← Real.log_le_log_iff (M.eisenbergGaleProduct_pos hypos)
        (M.eisenbergGaleProduct_pos hpos), M.log_eisenbergGaleProduct hypos,
        M.log_eisenbergGaleProduct hpos]
      exact hopt y hy hypos
    · have hy0 : M.eisenbergGaleProduct y = 0 := by
        by_contra hne
        exact hypos ((M.eisenbergGaleProduct_pos_iff hy).mp
          (lt_of_le_of_ne (M.eisenbergGaleProduct_nonneg hy) (Ne.symm hne)))
      rw [hy0]
      exact (M.eisenbergGaleProduct_pos hpos).le
  · rintro ⟨hx, hmax⟩
    obtain ⟨x₀, hx₀, hpos₀⟩ := M.exists_isFeasible_forall_pos
    have hPx : 0 < M.eisenbergGaleProduct x :=
      lt_of_lt_of_le (M.eisenbergGaleProduct_pos hpos₀) (hmax x₀ hx₀)
    have hpos := (M.eisenbergGaleProduct_pos_iff hx).mp hPx
    refine ⟨hx, hpos, fun y hy hypos => ?_⟩
    rw [← M.log_eisenbergGaleProduct hypos, ← M.log_eisenbergGaleProduct hpos]
    exact Real.log_le_log (M.eisenbergGaleProduct_pos hypos) (hmax y hy)

/-- **The Eisenberg–Gale product attains its maximum** on the feasible region, a continuous
function on a nonempty compact set. -/
theorem exists_forall_eisenbergGaleProduct_le :
    ∃ x, IsFeasible x ∧ ∀ y, IsFeasible y →
      M.eisenbergGaleProduct y ≤ M.eisenbergGaleProduct x := by
  obtain ⟨x₀, hx₀, -⟩ := M.exists_isFeasible_forall_pos
  obtain ⟨x, hx, hmax⟩ := isCompact_setOf_isFeasible.exists_isMaxOn ⟨x₀, hx₀⟩
    M.continuous_eisenbergGaleProduct.continuousOn
  exact ⟨x, hx, fun y hy => isMaxOn_iff.mp hmax y hy⟩

/-- **The Eisenberg–Gale program attains its optimum.** Every linear Fisher market has an
optimal solution of the Eisenberg–Gale program: a feasible allocation giving every buyer
positive utility whose objective is at least that of every such allocation. -/
theorem exists_isEisenbergGaleOptimal : ∃ x, M.IsEisenbergGaleOptimal x := by
  obtain ⟨x, hx, hmax⟩ := M.exists_forall_eisenbergGaleProduct_le
  exact ⟨x, M.isEisenbergGaleOptimal_iff_forall_eisenbergGaleProduct_le.mpr ⟨hx, hmax⟩⟩

/-- **Existence of equilibrium in linear Fisher markets.** Every linear Fisher market has an
equilibrium: an optimal solution of the Eisenberg–Gale program, which exists by
`exists_isEisenbergGaleOptimal`, is an equilibrium allocation for some prices
(`IsEisenbergGaleOptimal.exists_isEquilibrium`). -/
theorem exists_isEquilibrium : ∃ p x, M.IsEquilibrium p x := by
  obtain ⟨x, hx⟩ := M.exists_isEisenbergGaleOptimal
  obtain ⟨p, hp⟩ := hx.exists_isEquilibrium
  exact ⟨p, x, hp⟩

end LinearFisherMarket

end MathlibExt.Economics
