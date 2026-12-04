/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionLP
public import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices

/-!
# Duality for the configuration LP

The configuration LP `configurationLP v` of a finite combinatorial auction is a packing LP:
its columns are the pairs `(i, S)` of a bidder and a bundle, its rows are the bidders and the
items, and every row bound is one. `packingMatrix` is this matrix, indexed by `ι ⊕ M` and
`ι × Finset M`, and the primal and dual feasible regions and objectives of `configurationLP v`
are exactly those of the matrix LP `max { c ⬝ᵥ x | x ≥ 0, P *ᵥ x ≤ 1 }` and its dual.

Strong LP duality over arbitrary finite index types
(`LPDuality.strong_linear_programming_duality_of_fintype`, a reindexing of
`LPDuality.strong_linear_programming_duality`) then gives weak duality
(`primalObjective_le_dualObjective`), equal primal and dual objectives
(`exists_primalObjective_eq_dualObjective`) and attained optima of equal value
(`exists_isPrimalOptimal_isDualOptimal`). No optimal dual solution is assumed: all are derived
from the general LP theorem.

The indicator of an allocation is primal feasible exactly when its bundles are pairwise disjoint
(`allocationIndicator_mem_primalFeasible_iff`), and its objective is the welfare of the
allocation (`primalObjective_allocationIndicator`).

`maxSurplus v p i` is bidder `i`'s maximum net value `v i S - ∑ j ∈ S, p j` over all bundles.
A pair `(u, p)` is dual feasible exactly when it is nonnegative and `maxSurplus v p ≤ u`
(`mem_dualFeasible_iff_maxSurplus_le`), so `maxSurplus v p` is the least dual utility at `p`
(`maxSurplus_le_of_mem_dualFeasible`); it is itself dual feasible when prices and empty-bundle
values are nonnegative (`maxSurplus_mem_dualFeasible`). In particular, for nonnegative `(u, p)`
it suffices to check each bidder's dual constraint at one bundle of maximum net value.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.3.1, equations (11.3)–(11.9), and §11.5.2.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

variable {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M]

section Packing

variable [DecidableEq ι]

/-- **Packing matrix of the configuration LP.** Rows are bidders `Sum.inl i` and items
`Sum.inr j`; columns are bidder-bundle pairs `(i, S)`. The entry is one when the column belongs
to bidder `i`, respectively when its bundle contains item `j`, and zero otherwise. -/
def packingMatrix (ι M : Type*) [DecidableEq ι] [DecidableEq M] : Matrix (ι ⊕ M) (ι × Finset M) ℝ :=
  Matrix.of fun r k => Sum.elim (fun i => if k.1 = i then 1 else 0)
    (fun j => if j ∈ k.2 then 1 else 0) r

/-- The bidder row of the packing matrix sums the weights of that bidder's bundles. -/
theorem packingMatrix_mulVec_inl (x : ι × Finset M → ℝ) (i : ι) :
    (packingMatrix ι M *ᵥ x) (Sum.inl i) = ∑ S, x (i, S) := by
  simp only [mulVec, dotProduct, packingMatrix, of_apply, Sum.elim_inl, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The item row of the packing matrix sums the weights of all bundles containing the item. -/
theorem packingMatrix_mulVec_inr (x : ι × Finset M → ℝ) (j : M) :
    (packingMatrix ι M *ᵥ x) (Sum.inr j) = ∑ i, ∑ S ∈ univ.filter (j ∈ ·), x (i, S) := by
  simp only [mulVec, dotProduct, packingMatrix, of_apply, Sum.elim_inr, ite_mul, one_mul,
    zero_mul, Fintype.sum_prod_type, Finset.sum_filter]

/-- The column `(i, S)` of the transposed packing matrix sums the bidder variable of `i` and
the item variables of `S`. -/
theorem packingMatrix_transpose_mulVec (y : ι ⊕ M → ℝ) (i : ι) (S : Finset M) :
    ((packingMatrix ι M)ᵀ *ᵥ y) (i, S) = y (Sum.inl i) + ∑ j ∈ S, y (Sum.inr j) := by
  simp only [mulVec, dotProduct, transpose_apply, packingMatrix, of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp), Finset.sum_ite_mem,
    Finset.univ_inter]
  simp

/-- **Primal feasibility as a packing LP.** A fractional allocation is feasible exactly when
its uncurried weights are nonnegative and the packing matrix maps them below the all-ones
vector. -/
theorem mem_primalFeasible_iff_packing (v : ι → Finset M → ℝ) (x : ι × Finset M → ℝ) :
    Function.curry x ∈ (configurationLP v).primalFeasible ↔
      (∀ k, 0 ≤ x k) ∧ ∀ r, (packingMatrix ι M *ᵥ x) r ≤ 1 := by
  rw [mem_primalFeasible_iff]
  simp only [Function.curry_apply, Sum.forall, packingMatrix_mulVec_inl, packingMatrix_mulVec_inr,
    Prod.forall]

/-- **Dual feasibility as a packing LP.** A pair of utilities and prices is dual feasible
exactly when the combined vector `Sum.elim u p` is nonnegative and its image under the
transposed packing matrix dominates the bundle values. -/
theorem mem_dualFeasible_iff_packing (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) :
    (u, p) ∈ (configurationLP v).dualFeasible ↔
      (∀ r, 0 ≤ Sum.elim u p r) ∧
        ∀ k : ι × Finset M, v k.1 k.2 ≤ ((packingMatrix ι M)ᵀ *ᵥ Sum.elim u p) k := by
  rw [mem_dualFeasible_iff]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, packingMatrix_transpose_mulVec]
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun i S => ?_))
  constructor <;> intro h <;> linarith

omit [DecidableEq ι] in
/-- **Primal objective as a dot product.** -/
theorem primalObjective_eq_dotProduct (v : ι → Finset M → ℝ) (x : ι × Finset M → ℝ) :
    (configurationLP v).primalObjective (Function.curry x) =
      (fun k : ι × Finset M => v k.1 k.2) ⬝ᵥ x := by
  rw [primalObjective_eq_welfare]
  simp only [VCG.welfare, dotProduct, Fintype.sum_prod_type, Function.curry_apply, mul_comm]

omit [DecidableEq ι] in
/-- **Dual objective as a dot product with the all-ones vector.** -/
theorem dualObjective_eq_dotProduct (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) :
    (configurationLP v).dualObjective (u, p) = (fun _ : ι ⊕ M => (1 : ℝ)) ⬝ᵥ Sum.elim u p := by
  rw [dualObjective_eq]
  simp [dotProduct, Fintype.sum_sum_type]

end Packing

/-- **Weak duality for the configuration LP.** For arbitrary real valuations, the fractional
welfare of every primal feasible solution is at most the dual objective of every dual feasible
pair of utilities and prices. -/
theorem primalObjective_le_dualObjective (v : ι → Finset M → ℝ) {x : ι → Finset M → ℝ}
    (hx : x ∈ (configurationLP v).primalFeasible) {up : (ι → ℝ) × (M → ℝ)}
    (hup : up ∈ (configurationLP v).dualFeasible) :
    (configurationLP v).primalObjective x ≤ (configurationLP v).dualObjective up := by
  classical
  obtain ⟨u, p⟩ := up
  have hx' : Function.curry (Function.uncurry x) ∈ (configurationLP v).primalFeasible := by
    simpa using hx
  rw [mem_primalFeasible_iff_packing] at hx'
  rw [mem_dualFeasible_iff_packing] at hup
  have h := MathlibExt.Analysis.Convex.LPDuality.weak_linear_programming_duality_of_fintype
    (packingMatrix ι M)
    (fun _ => 1) (fun k : ι × Finset M => v k.1 k.2) hx'.1 hx'.2 hup.1 hup.2
  rw [← primalObjective_eq_dotProduct, ← dualObjective_eq_dotProduct] at h
  simpa using h

/-- **The zero allocation is primal feasible.** -/
theorem zero_mem_primalFeasible (v : ι → Finset M → ℝ) :
    (0 : ι → Finset M → ℝ) ∈ (configurationLP v).primalFeasible := by
  rw [mem_primalFeasible_iff]
  simp

/-- **A dual feasible point with zero prices.** Each bidder's utility is the sum of the
absolute values of its bundle values. -/
theorem absSum_mem_dualFeasible (v : ι → Finset M → ℝ) :
    ((fun i => ∑ S, |v i S|), (0 : M → ℝ)) ∈ (configurationLP v).dualFeasible := by
  rw [mem_dualFeasible_iff]
  refine ⟨fun i => Finset.sum_nonneg fun S _ => abs_nonneg _, fun _ => le_rfl, fun i S => ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun S => |v i S|) (fun _ _ => abs_nonneg _) (mem_univ S))

/-- **Strong duality for the configuration LP.** For arbitrary real valuations of finitely
many bidders and items, some primal feasible fractional allocation and some dual feasible pair
of utilities and prices have equal objective values. This is derived from
`LPDuality.strong_linear_programming_duality` through the packing-matrix reindexing; no optimal
dual solution is assumed. -/
theorem exists_primalObjective_eq_dualObjective (v : ι → Finset M → ℝ) :
    ∃ x ∈ (configurationLP v).primalFeasible, ∃ up ∈ (configurationLP v).dualFeasible,
      (configurationLP v).primalObjective x = (configurationLP v).dualObjective up := by
  classical
  have hfeas : ∃ x : ι × Finset M → ℝ, (∀ k, 0 ≤ x k) ∧
      ∀ r, (packingMatrix ι M *ᵥ x) r ≤ (fun _ => (1 : ℝ)) r :=
    ⟨0, (mem_primalFeasible_iff_packing v 0).mp (zero_mem_primalFeasible v)⟩
  have hbdd : ∃ B : ℝ, ∀ x : ι × Finset M → ℝ, (∀ k, 0 ≤ x k) →
      (∀ r, (packingMatrix ι M *ᵥ x) r ≤ (fun _ => (1 : ℝ)) r) →
        (fun k : ι × Finset M => v k.1 k.2) ⬝ᵥ x ≤ B := by
    refine ⟨(configurationLP v).dualObjective ((fun i => ∑ S, |v i S|), 0), fun x hx hAx => ?_⟩
    rw [← primalObjective_eq_dotProduct]
    exact primalObjective_le_dualObjective v
      ((mem_primalFeasible_iff_packing v x).mpr ⟨hx, hAx⟩) (absSum_mem_dualFeasible v)
  obtain ⟨x, y, hx, hAx, hy, hAty, hobj⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype
      (packingMatrix ι M)
      (fun _ => 1) (fun k : ι × Finset M => v k.1 k.2) hfeas hbdd
  have hy' : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    funext r
    cases r <;> rfl
  refine ⟨Function.curry x, (mem_primalFeasible_iff_packing v x).mpr ⟨hx, hAx⟩,
    (y ∘ Sum.inl, y ∘ Sum.inr), ?_, ?_⟩
  · rw [mem_dualFeasible_iff_packing, hy']
    exact ⟨hy, hAty⟩
  · rw [primalObjective_eq_dotProduct, dualObjective_eq_dotProduct, hy', hobj]

/-- **Primal optimality.** `x` is a feasible fractional allocation whose objective is at least
that of every feasible fractional allocation. -/
def IsPrimalOptimal (v : ι → Finset M → ℝ) (x : ι → Finset M → ℝ) : Prop :=
  x ∈ (configurationLP v).primalFeasible ∧
    ∀ y ∈ (configurationLP v).primalFeasible,
      (configurationLP v).primalObjective y ≤ (configurationLP v).primalObjective x

/-- **Dual optimality.** `up` is a dual feasible pair whose objective is at most that of every
dual feasible pair. -/
def IsDualOptimal (v : ι → Finset M → ℝ) (up : (ι → ℝ) × (M → ℝ)) : Prop :=
  up ∈ (configurationLP v).dualFeasible ∧
    ∀ up' ∈ (configurationLP v).dualFeasible,
      (configurationLP v).dualObjective up ≤ (configurationLP v).dualObjective up'

/-- **Attained primal and dual optima with equal values.** Every configuration LP has a primal
optimal solution and a dual optimal solution, and their objective values coincide. -/
theorem exists_isPrimalOptimal_isDualOptimal (v : ι → Finset M → ℝ) :
    ∃ x up, IsPrimalOptimal v x ∧ IsDualOptimal v up ∧
      (configurationLP v).primalObjective x = (configurationLP v).dualObjective up := by
  obtain ⟨x, hx, up, hup, heq⟩ := exists_primalObjective_eq_dualObjective v
  refine ⟨x, up, ⟨hx, fun y hy => ?_⟩, ⟨hup, fun up' hup' => ?_⟩, heq⟩
  · rw [heq]
    exact primalObjective_le_dualObjective v hy hup
  · rw [← heq]
    exact primalObjective_le_dualObjective v hx hup'

/-- **A dual feasible pair matching a primal objective certifies primal optimality.** -/
theorem isPrimalOptimal_of_primalObjective_eq (v : ι → Finset M → ℝ)
    {x : ι → Finset M → ℝ} (hx : x ∈ (configurationLP v).primalFeasible)
    {up : (ι → ℝ) × (M → ℝ)} (hup : up ∈ (configurationLP v).dualFeasible)
    (heq : (configurationLP v).primalObjective x = (configurationLP v).dualObjective up) :
    IsPrimalOptimal v x :=
  ⟨hx, fun _ hy => heq ▸ primalObjective_le_dualObjective v hy hup⟩

/-- **Optimal values coincide.** Any primal optimal solution and any dual optimal solution of
the configuration LP have equal objective values. -/
theorem IsPrimalOptimal.primalObjective_eq_of_isDualOptimal {v : ι → Finset M → ℝ}
    {x : ι → Finset M → ℝ} (hx : IsPrimalOptimal v x) {up : (ι → ℝ) × (M → ℝ)}
    (hup : IsDualOptimal v up) :
    (configurationLP v).primalObjective x = (configurationLP v).dualObjective up := by
  obtain ⟨x₀, up₀, hx₀, hup₀, heq⟩ := exists_isPrimalOptimal_isDualOptimal v
  refine le_antisymm (primalObjective_le_dualObjective v hx.1 hup.1) ?_
  calc (configurationLP v).dualObjective up ≤ (configurationLP v).dualObjective up₀ :=
        hup.2 _ hup₀.1
    _ = (configurationLP v).primalObjective x₀ := heq.symm
    _ ≤ (configurationLP v).primalObjective x := hx.2 _ hx₀.1

section Indicator

/-- **Indicator of an allocation.** Bidder `i` puts weight one on its bundle `A i` and weight
zero on every other bundle. -/
def allocationIndicator (A : ι → Finset M) : ι → Finset M → ℝ :=
  fun i S => if S = A i then 1 else 0

omit [Fintype ι] [Fintype M] in
theorem allocationIndicator_apply (A : ι → Finset M) (i : ι) (S : Finset M) :
    allocationIndicator A i S = if S = A i then 1 else 0 :=
  rfl

private theorem sum_filter_allocationIndicator (A : ι → Finset M) (j : M) :
    ∑ i, ∑ S ∈ univ.filter (j ∈ ·), allocationIndicator A i S =
      ∑ i, if j ∈ A i then (1 : ℝ) else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [allocationIndicator, Finset.sum_filter]
  rw [Finset.sum_eq_single (A i) (fun S _ hS => by simp [hS]) (by simp)]
  simp

/-- **Indicators are feasible exactly for disjoint allocations.** The indicator of `A` is a
feasible fractional allocation of the configuration LP if and only if the bundles of distinct
bidders are disjoint. Unallocated items are allowed. -/
theorem allocationIndicator_mem_primalFeasible_iff (v : ι → Finset M → ℝ) (A : ι → Finset M) :
    allocationIndicator A ∈ (configurationLP v).primalFeasible ↔
      Set.univ.PairwiseDisjoint A := by
  classical
  rw [mem_primalFeasible_iff]
  have hrow : ∀ i, ∑ S, allocationIndicator A i S = 1 := fun i => by
    simp [allocationIndicator]
  have hnn : ∀ i S, 0 ≤ allocationIndicator A i S := fun i S => by
    unfold allocationIndicator
    split <;> norm_num
  simp only [hrow, le_refl, implies_true, true_and, hnn, sum_filter_allocationIndicator]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    have hpair : ∑ k ∈ ({i, i'} : Finset ι), (if j ∈ A k then (1 : ℝ) else 0) ≤
        ∑ k, if j ∈ A k then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun k _ _ => by split <;> norm_num
    rw [Finset.sum_pair hii'] at hpair
    simp only [hj, hj', ↓reduceIte] at hpair
    linarith [h j]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (univ.filter fun i => j ∈ A i).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi i' hi' => ?_
      by_contra hne
      have hdisj := h (Set.mem_univ i) (Set.mem_univ i') hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2
    exact_mod_cast hcard

/-- **Objective of an indicator.** The fractional welfare of the indicator of `A` is the
welfare `∑ i, v i (A i)` of the allocation, written with `VCG.welfare` over allocations. -/
theorem primalObjective_allocationIndicator (v : ι → Finset M → ℝ) (A : ι → Finset M) :
    (configurationLP v).primalObjective (allocationIndicator A) =
      VCG.welfare (fun i (B : ι → Finset M) => v i (B i)) A := by
  rw [primalObjective_eq_welfare]
  simp [VCG.welfare, allocationIndicator]

end Indicator

section Separation

/-- **Maximum net value.** The largest value of `v i S - ∑ j ∈ S, p j` over all bundles `S`,
including the empty one. -/
noncomputable def maxSurplus (v : ι → Finset M → ℝ) (p : M → ℝ) (i : ι) : ℝ :=
  (univ : Finset (Finset M)).sup' univ_nonempty fun S => v i S - ∑ j ∈ S, p j

omit [Fintype ι] [DecidableEq M] in
theorem le_maxSurplus (v : ι → Finset M → ℝ) (p : M → ℝ) (i : ι) (S : Finset M) :
    v i S - ∑ j ∈ S, p j ≤ maxSurplus v p i :=
  Finset.le_sup' (fun S => v i S - ∑ j ∈ S, p j) (mem_univ S)

omit [Fintype ι] [DecidableEq M] in
/-- The maximum net value is attained by a bundle. -/
theorem exists_maxSurplus_eq (v : ι → Finset M → ℝ) (p : M → ℝ) (i : ι) :
    ∃ S, v i S - ∑ j ∈ S, p j = maxSurplus v p i := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Finset M))
    fun S => v i S - ∑ j ∈ S, p j
  exact ⟨S, hS.symm⟩

/-- **Maximum net values give a dual feasible point.** At nonnegative prices `p`, if every
empty-bundle value is nonnegative, the utilities `maxSurplus v p` together with `p` are dual
feasible. -/
theorem maxSurplus_mem_dualFeasible (v : ι → Finset M → ℝ) {p : M → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h0 : ∀ i, 0 ≤ v i ∅) :
    (maxSurplus v p, p) ∈ (configurationLP v).dualFeasible := by
  rw [mem_dualFeasible_iff]
  refine ⟨fun i => ?_, hp, fun i S => le_maxSurplus v p i S⟩
  simpa using (h0 i).trans (le_maxSurplus v p i ∅ |>.trans_eq' (by simp))

/-- **Maximum net values are the least dual utilities.** Every dual feasible pair `(u, p)` has
`maxSurplus v p i ≤ u i` for each bidder. -/
theorem maxSurplus_le_of_mem_dualFeasible (v : ι → Finset M → ℝ) {u : ι → ℝ} {p : M → ℝ}
    (hup : (u, p) ∈ (configurationLP v).dualFeasible) (i : ι) : maxSurplus v p i ≤ u i :=
  Finset.sup'_le _ _ fun S _ => ((mem_dualFeasible_iff v u p).mp hup).2.2 i S

/-- **Dual feasibility through maximum net values.** A pair `(u, p)` is dual feasible exactly
when utilities and prices are nonnegative and each utility is at least the bidder's maximum net
value at `p`. -/
theorem mem_dualFeasible_iff_maxSurplus_le (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) :
    (u, p) ∈ (configurationLP v).dualFeasible ↔
      (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ ∀ i, maxSurplus v p i ≤ u i := by
  rw [mem_dualFeasible_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i => Finset.sup'_le _ _ fun S _ => h i S,
    fun h i S => (le_maxSurplus v p i S).trans (h i)⟩)

end Separation

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
