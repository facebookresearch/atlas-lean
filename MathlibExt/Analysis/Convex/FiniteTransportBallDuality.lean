/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteTransport
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
import MathlibExt.Probability.FiniteTransportCostSum

/-!
# Duality over a finite transport ball

For nonnegative weights summing to one on a finite type, nonnegative real transport costs with
zero diagonal, arbitrary real destination losses, and a nonnegative budget, the maximum loss over
plans with the given row sums and cost at most the budget equals the attained dual minimum.
The diagonal plan gives primal feasibility. In the LP, each row equality is encoded as two
inequalities, and their nonnegative dual multipliers combine to give a free row potential.

## References

* Alexander Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and
  University of Amsterdam, 2017, §2.4, Theorem 2.6 and Corollary 2.6a, pp. 34–36
  (linear programming duality). https://homepages.cwi.nl/~lex/files/dict.pdf
* The proof uses ATLAS's `LPDuality.strong_linear_programming_duality` and
  `LPWeakDuality.weak_linear_programming_duality`.
-/

open scoped BigOperators Matrix
open MathlibExt.Probability.FiniteTransport (transportCost transportCost_eq_sum_prod)

namespace MathlibExt.Analysis.Convex.RobustLinearProgramming

/-- **Duality for distributional robustness over a finite transport ball.** On a finite type `ι`,
let `p` be nonnegative nominal weights summing to one, `d` nonnegative real costs with zero
diagonal, `ℓ` arbitrary real destination losses, and `ε ≥ 0` a budget. There is a common value
that is both the greatest `∑ i, ∑ j, π i j * ℓ j` over nonnegative plans `π` with row sums `p`
and total cost `transportCost d π = ∑ i, ∑ j, π i j * d i j` at most `ε`, and the least
`γ * ε + ∑ i, p i * s i` over `γ ≥ 0` and real row potentials `s` satisfying
`ℓ j - γ * d i j ≤ s i` for all `i, j`. Both values are attained. The column sums form the
adversarial distribution and are not prescribed. Neither strictly positive weights nor a strictly
positive budget are required, and `d` need not be a metric. The empty index type is ruled out by
the normalization of `p`.

This is a finite transport specialization of LP duality; see Alexander Schrijver,
*A Course in Combinatorial Optimization*, §2.4, Theorem 2.6 and Corollary 2.6a. -/
public theorem finite_transport_ball_duality {ι : Type*} [Fintype ι]
    (p ℓ : ι → ℝ) (d : Matrix ι ι ℝ) (ε : ℝ) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (_hd : ∀ i j, 0 ≤ d i j) (hdiag : ∀ i, d i i = 0) (hε : 0 ≤ ε) :
    ∃ v : ℝ,
      IsGreatest {v | ∃ π : Matrix ι ι ℝ, (∀ i j, 0 ≤ π i j) ∧
        (∀ i, ∑ j, π i j = p i) ∧ transportCost d π ≤ ε ∧
        v = ∑ i, ∑ j, π i j * ℓ j} v ∧
      IsLeast {v | ∃ (γ : ℝ) (s : ι → ℝ), 0 ≤ γ ∧
        (∀ i j, ℓ j - γ * d i j ≤ s i) ∧ v = γ * ε + ∑ i, p i * s i} v := by
  classical
  -- `none` is the budget row; the two copies of `ι` impose the row equalities.
  let er := Fintype.equivFin (Option (ι ⊕ ι))
  let ec := Fintype.equivFin (ι × ι)
  let coeff (r : Option (ι ⊕ ι)) (ij : ι × ι) : ℝ :=
    match r with
    | none => d ij.1 ij.2
    | some (.inl i) => if ij.1 = i then 1 else 0
    | some (.inr i) => -(if ij.1 = i then 1 else 0)
  let rhs (r : Option (ι ⊕ ι)) : ℝ :=
    match r with
    | none => ε
    | some (.inl i) => p i
    | some (.inr i) => -p i
  let A := fun r k => coeff (er.symm r) (ec.symm k)
  let b := fun r => rhs (er.symm r)
  let c := fun k => ℓ (ec.symm k).2
  let plan (x : Fin (Fintype.card (ι × ι)) → ℝ) : Matrix ι ι ℝ :=
    fun i j => x (ec (i, j))
  let price (y : Fin (Fintype.card (Option (ι ⊕ ι))) → ℝ) := y (er none)
  let potential (y : Fin (Fintype.card (Option (ι ⊕ ι))) → ℝ) (i : ι) :=
    y (er (some (.inl i))) - y (er (some (.inr i)))
  have hAx (x) (r) : (A *ᵥ x) (er r) = ∑ ij, coeff r ij * plan x ij.1 ij.2 := by
    simp only [Matrix.mulVec, dotProduct, A, Equiv.symm_apply_apply]
    simpa only [plan, Equiv.symm_apply_apply] using
      (ec.sum_comp fun k => coeff r (ec.symm k) * x k).symm
  have hrow (x) (i) : (A *ᵥ x) (er (some (.inl i))) = ∑ j, plan x i j := by
    rw [hAx, Fintype.sum_prod_type]
    simp [coeff, ite_mul, Finset.sum_ite_irrel]
  have hnegRow (x) (i) : (A *ᵥ x) (er (some (.inr i))) = -(∑ j, plan x i j) := by
    rw [hAx, ← hrow x i, hAx, ← Finset.sum_neg_distrib]
    simp only [coeff, neg_mul]
  have hbudget (x) : (A *ᵥ x) (er none) = transportCost d (plan x) := by
    rw [hAx, transportCost_eq_sum_prod]
  have hprimal (x) : (∀ r, (A *ᵥ x) r ≤ b r) ↔
      (∀ i, ∑ j, plan x i j = p i) ∧ transportCost d (plan x) ≤ ε := by
    constructor
    · intro hx
      refine ⟨fun i => le_antisymm ?_ ?_, ?_⟩
      · simpa only [b, Equiv.symm_apply_apply, hrow, rhs] using hx (er (some (.inl i)))
      · simpa only [b, Equiv.symm_apply_apply, hnegRow, rhs, neg_le_neg_iff] using
          hx (er (some (.inr i)))
      · simpa only [b, Equiv.symm_apply_apply, hbudget, rhs] using hx (er none)
    · rintro ⟨hrows, hcost⟩ k
      obtain ⟨(_ | i | i), rfl⟩ := er.surjective k
      · simpa only [b, Equiv.symm_apply_apply, hbudget, rhs] using hcost
      · simp [b, hrow, rhs, hrows]
      · simp [b, hnegRow, rhs, hrows]
  have hobj (x) : c ⬝ᵥ x = ∑ i, ∑ j, plan x i j * ℓ j := by
    rw [dotProduct, ← ec.sum_comp, Fintype.sum_prod_type]
    simp only [c, plan, Equiv.symm_apply_apply, mul_comm]
  have sumRows (f : Fin (Fintype.card (Option (ι ⊕ ι))) → ℝ) :
      ∑ r, f r = f (er none) + ((∑ i, f (er (some (.inl i)))) + ∑ i, f (er (some (.inr i)))) := by
    rw [← er.sum_comp, Fintype.sum_option, Fintype.sum_sum_type]
  have haty (y) (i j : ι) : (Aᵀ *ᵥ y) (ec (i, j)) = price y * d i j + potential y i := by
    change (∑ r, coeff (er.symm r) (ec.symm (ec (i, j))) * y r) = _
    rw [ec.symm_apply_apply, sumRows]
    simp only [Equiv.symm_apply_apply, coeff, ite_mul, one_mul, zero_mul, neg_mul,
      Finset.sum_neg_distrib, Fintype.sum_ite_eq, potential, price, sub_eq_add_neg]
    rw [mul_comm (d i j)]
  have hdualObj (y) : b ⬝ᵥ y = price y * ε + ∑ i, p i * potential y i := by
    rw [dotProduct, sumRows]
    simp only [b, Equiv.symm_apply_apply, rhs, price, potential, neg_mul,
      Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    rw [mul_comm ε, sub_eq_add_neg]
  -- Conversely, split an arbitrary real potential into its positive and negative parts.
  let lift (γ : ℝ) (s : ι → ℝ) := fun r =>
    match er.symm r with
    | none => γ
    | some (.inl i) => (s i)⁺
    | some (.inr i) => (s i)⁻
  have hliftPrice (γ s) : price (lift γ s) = γ := by simp [price, lift]
  have hliftPotential (γ s) (i) : potential (lift γ s) i = s i := by
    simpa only [potential, lift, Equiv.symm_apply_apply] using posPart_sub_negPart (s i)
  have hliftNonneg (γ s) (hγ : 0 ≤ γ) : ∀ r, 0 ≤ lift γ s r := by
    intro r
    obtain ⟨(_ | i | i), rfl⟩ := er.surjective r <;> simp [lift, hγ, negPart_nonneg]
  have hliftFeasible (γ s) (hs : ∀ i j, ℓ j - γ * d i j ≤ s i) :
      ∀ k, c k ≤ (Aᵀ *ᵥ lift γ s) k := by
    rintro k
    obtain ⟨⟨i, j⟩, rfl⟩ := ec.surjective k
    simp only [haty, hliftPrice, hliftPotential, c, Equiv.symm_apply_apply]
    exact add_comm (s i) _ ▸ sub_le_iff_le_add.mp (hs i j)
  -- All nominal mass can stay in place, at zero cost.
  have hfeasible : ∃ x, (∀ k, 0 ≤ x k) ∧ ∀ r, (A *ᵥ x) r ≤ b r := by
    let x₀ := fun k => Matrix.diagonal p (ec.symm k).1 (ec.symm k).2
    have hplan : plan x₀ = Matrix.diagonal p := by
      ext i j
      simp [plan, x₀]
    refine ⟨x₀, ?_, (hprimal _).2 ?_⟩
    · intro k
      simp only [x₀, Matrix.diagonal_apply]
      split_ifs <;> simp [hp]
    · rw [hplan]
      refine ⟨fun i => by simp [Matrix.diagonal_apply], ?_⟩
      rw [transportCost_eq_sum_prod, Fintype.sum_prod_type]
      simpa [Matrix.diagonal_apply, mul_ite, hdiag] using hε
  -- A constant upper bound for the losses, paired with zero budget price, bounds the LP.
  let M := ∑ j, |ℓ j|
  have hM (j) : ℓ j ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |ℓ k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j))
  have hbounded : ∃ B : ℝ, ∀ x, (∀ k, 0 ≤ x k) → (∀ r, (A *ᵥ x) r ≤ b r) → c ⬝ᵥ x ≤ B := by
    refine ⟨M, fun x hx hAx => ?_⟩
    have h := LPWeakDuality.weak_linear_programming_duality A b c hx hAx
      (hliftNonneg 0 (fun _ => M) le_rfl)
      (hliftFeasible 0 (fun _ => M) (fun _ j => by simpa using hM j))
    simpa only [hdualObj, hliftPrice, hliftPotential, zero_mul, zero_add,
      ← Finset.sum_mul, hmass, one_mul] using h
  obtain ⟨x, y, hx, hAx, hy, hAy, heq⟩ :=
    LPDuality.strong_linear_programming_duality A b c hfeasible hbounded
  refine ⟨c ⬝ᵥ x, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨hrows, hcost⟩ := (hprimal x).1 hAx
    exact ⟨plan x, fun i j => hx (ec (i, j)), hrows, hcost, hobj x⟩
  · rintro v ⟨π, hπ, hrows, hcost, rfl⟩
    let x' := fun k => π (ec.symm k).1 (ec.symm k).2
    have hplan' : plan x' = π := by
      ext i j
      simp [plan, x']
    have hAx' := (hprimal x').2 (hplan' ▸ ⟨hrows, hcost⟩)
    have h := LPWeakDuality.weak_linear_programming_duality A b c
      (x := x') (fun k => hπ _ _) hAx' hy hAy
    rw [hobj x', hplan', ← heq] at h
    exact h
  · refine ⟨price y, potential y, hy _, fun i j => ?_, heq.trans (hdualObj y)⟩
    have h := hAy (ec (i, j))
    simp only [c, Equiv.symm_apply_apply, haty] at h
    exact sub_le_iff_le_add.mpr ((add_comm (price y * d i j) (potential y i)) ▸ h)
  · rintro v ⟨γ, s, hγ, hs, rfl⟩
    have h := LPWeakDuality.weak_linear_programming_duality A b c hx hAx
      (hliftNonneg γ s hγ) (hliftFeasible γ s hs)
    simpa only [hdualObj, hliftPrice, hliftPotential] using h

end MathlibExt.Analysis.Convex.RobustLinearProgramming
