/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionWelfareLP

/-!
# The first and second welfare theorems for combinatorial auctions

For finitely many bidders and items with arbitrary real bundle valuations `v`:

* **First welfare theorem, integral form** (`IsWalrasian.welfare_le`). A Walrasian allocation
  has at least the welfare of every feasible allocation, that is, of every family of pairwise
  disjoint bundles. No normalization or monotonicity is assumed.
* **First welfare theorem, fractional form** (`IsWalrasian.primalObjective_le`). If every
  empty-bundle value is nonnegative, a Walrasian allocation has at least the objective of every
  feasible solution of the configuration LP: the Walrasian utilities and prices form a dual
  feasible pair (`IsWalrasian.mem_dualFeasible`) whose objective is the Walrasian welfare. The
  hypothesis cannot be dropped (`exists_isWalrasian_welfare_lt_primalObjective`).
* **Second welfare theorem** (`exists_isWalrasian_of_isPrimalOptimal_allocationIndicator`). If
  the indicator of a feasible allocation is optimal for the configuration LP, there are
  nonnegative prices supporting it as a Walrasian equilibrium. The prices come from strong
  duality and complementary slackness: the price part of every optimal dual solution works
  (`IsDualOptimal.isWalrasian`), and unsold items get price zero.
* **Existence** (`exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal`). If every
  empty-bundle value is nonnegative, a Walrasian equilibrium exists exactly when the
  configuration LP has an optimal solution with all weights in `{0, 1}`. A bidder with no
  bundle of weight one in such a solution is given the empty bundle (`allocationOf`).

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.3.2, Theorem 11.13 (both forms of the first
  welfare theorem), Theorem 11.15 (second welfare theorem) and Corollary 11.16 (existence).
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

variable {ι M : Type*} [Fintype ι] [Fintype M]

section Prices

/-- **Bundle prices of a feasible allocation.** If the bundles `B i` are pairwise disjoint and
prices are nonnegative, the total price of all assigned bundles is at most the total price of
all items. -/
theorem sum_bundlePrice_le_of_pairwiseDisjoint {B : ι → Finset M}
    (hB : Set.univ.PairwiseDisjoint B) {p : M → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∑ i, ∑ j ∈ B i, p j ≤ ∑ j, p j := by
  classical
  rw [← Finset.sum_biUnion (by simpa using hB)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hp j

/-- **Walrasian revenue.** At a Walrasian equilibrium the assigned bundles sell for the total
price of all items, since unassigned items have price zero. -/
theorem IsWalrasian.sum_bundlePrice_eq {v : ι → Finset M → ℝ} {A : ι → Finset M}
    {p : M → ℝ} (h : IsWalrasian v A p) : ∑ i, ∑ j ∈ A i, p j = ∑ j, p j := by
  classical
  rw [← Finset.sum_biUnion (by simpa using h.disjoint)]
  refine Finset.sum_subset (subset_univ _) fun j _ hj =>
    h.unallocated_price_eq_zero j fun i hi => hj ?_
  exact Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩

end Prices

/-- **First welfare theorem, integral form.** For arbitrary real valuations, a Walrasian
allocation `A` has at least the welfare of every feasible allocation `B`, that is, every
family of pairwise disjoint bundles, which need not cover all items. See Blumrosen and Nisan
(2007), §11.3.2, Theorem 11.13. -/
theorem IsWalrasian.welfare_le {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ}
    (h : IsWalrasian v A p) {B : ι → Finset M} (hB : Set.univ.PairwiseDisjoint B) :
    ∑ i, v i (B i) ≤ ∑ i, v i (A i) := by
  have hd : ∑ i, (v i (B i) - ∑ j ∈ B i, p j) ≤ ∑ i, (v i (A i) - ∑ j ∈ A i, p j) :=
    Finset.sum_le_sum fun i _ => h.demand i (B i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h.sum_bundlePrice_eq] at hd
  linarith [sum_bundlePrice_le_of_pairwiseDisjoint hB h.price_nonneg]

variable [DecidableEq M]

section FirstWelfare

variable {v : ι → Finset M → ℝ} {A : ι → Finset M} {p : M → ℝ}

/-- **Walrasian utilities are dual feasible.** If every empty-bundle value is nonnegative, the
utilities `v i (A i) - ∑ j ∈ A i, p j` at a Walrasian equilibrium, together with its prices,
form a dual feasible pair of the configuration LP. -/
theorem IsWalrasian.mem_dualFeasible (h : IsWalrasian v A p) (h0 : ∀ i, 0 ≤ v i ∅) :
    ((fun i => v i (A i) - ∑ j ∈ A i, p j), p) ∈ (configurationLP v).dualFeasible := by
  rw [mem_dualFeasible_iff]
  refine ⟨fun i => ?_, h.price_nonneg, fun i S => h.demand i S⟩
  have hempty := h.demand i ∅
  rw [Finset.sum_empty, sub_zero] at hempty
  linarith [h0 i]

/-- **Walrasian dual objective.** The dual objective of the Walrasian utilities and prices is
the welfare of the Walrasian allocation. -/
theorem IsWalrasian.dualObjective_eq_welfare (h : IsWalrasian v A p) :
    (configurationLP v).dualObjective ((fun i => v i (A i) - ∑ j ∈ A i, p j), p) =
      ∑ i, v i (A i) := by
  rw [dualObjective_eq, Finset.sum_sub_distrib, h.sum_bundlePrice_eq]
  ring

/-- **First welfare theorem, fractional form.** If every empty-bundle value is nonnegative, a
Walrasian allocation has at least the objective of every feasible fractional solution of the
configuration LP. See Blumrosen and Nisan (2007), §11.3.2, Theorem 11.13. -/
theorem IsWalrasian.primalObjective_le (h : IsWalrasian v A p) (h0 : ∀ i, 0 ≤ v i ∅)
    {x : ι → Finset M → ℝ} (hx : x ∈ (configurationLP v).primalFeasible) :
    (configurationLP v).primalObjective x ≤ ∑ i, v i (A i) :=
  h.dualObjective_eq_welfare ▸ primalObjective_le_dualObjective v hx (h.mem_dualFeasible h0)

/-- **A Walrasian allocation is LP optimal.** If every empty-bundle value is nonnegative, the
indicator of a Walrasian allocation is an optimal solution of the configuration LP. -/
theorem IsWalrasian.isPrimalOptimal_allocationIndicator (h : IsWalrasian v A p)
    (h0 : ∀ i, 0 ≤ v i ∅) : IsPrimalOptimal v (allocationIndicator A) := by
  refine ⟨(allocationIndicator_mem_primalFeasible_iff v A).mpr h.disjoint, fun x hx => ?_⟩
  rw [primalObjective_allocationIndicator]
  exact h.primalObjective_le h0 hx

/-- **Walrasian utilities and prices are dual optimal.** If every empty-bundle value is
nonnegative, the utilities and prices of a Walrasian equilibrium solve the dual of the
configuration LP. -/
theorem IsWalrasian.isDualOptimal (h : IsWalrasian v A p) (h0 : ∀ i, 0 ≤ v i ∅) :
    IsDualOptimal v ((fun i => v i (A i) - ∑ j ∈ A i, p j), p) := by
  refine ⟨h.mem_dualFeasible h0, fun up hup => ?_⟩
  have hle := primalObjective_le_dualObjective v
    ((allocationIndicator_mem_primalFeasible_iff v A).mpr h.disjoint) hup
  rw [primalObjective_allocationIndicator] at hle
  rw [h.dualObjective_eq_welfare]
  exact hle

end FirstWelfare

/-- **The fractional form needs nonnegative empty values.** With one bidder, no items and
empty-bundle value `-1`, assigning the empty bundle is Walrasian, yet the zero fractional
solution, which is feasible, has objective `0`, above the Walrasian welfare `-1`. -/
theorem exists_isWalrasian_welfare_lt_primalObjective :
    ∃ (v : Unit → Finset Empty → ℝ) (A : Unit → Finset Empty) (p : Empty → ℝ),
      IsWalrasian v A p ∧ ∃ x ∈ (configurationLP v).primalFeasible,
        ∑ i, v i (A i) < (configurationLP v).primalObjective x := by
  refine ⟨fun _ _ => -1, fun _ => ∅, fun j => j.elim, ⟨?_, fun j => j.elim, ?_, fun j => j.elim⟩,
    0, zero_mem_primalFeasible _, ?_⟩
  · intro i _ i' _ hii'
    exact absurd (Subsingleton.elim i i') hii'
  · intro i S
    rw [Subsingleton.elim S ∅]
  · rw [primalObjective_eq_welfare]
    simp [VCG.welfare]

section SecondWelfare

variable {v : ι → Finset M → ℝ} {A : ι → Finset M}

/-- **Complementary slackness.** If `A` is a feasible allocation and a dual feasible pair
`(u, p)` has objective equal to the welfare of `A`, then `p` supports `A` as a Walrasian
equilibrium and each utility `u i` equals bidder `i`'s net value
`v i (A i) - ∑ j ∈ A i, p j`. -/
theorem isWalrasian_of_dualObjective_eq (hA : Set.univ.PairwiseDisjoint A) {u : ι → ℝ}
    {p : M → ℝ} (hup : (u, p) ∈ (configurationLP v).dualFeasible)
    (heq : (configurationLP v).dualObjective (u, p) = ∑ i, v i (A i)) :
    IsWalrasian v A p ∧ ∀ i, u i = v i (A i) - ∑ j ∈ A i, p j := by
  classical
  obtain ⟨-, hp, hc⟩ := (mem_dualFeasible_iff v u p).mp hup
  rw [dualObjective_eq] at heq
  have hslack : ∀ i, 0 ≤ u i - (v i (A i) - ∑ j ∈ A i, p j) := fun i => by
    linarith [hc i (A i)]
  have hsum : ∑ i, (u i - (v i (A i) - ∑ j ∈ A i, p j)) =
      ∑ i, u i - ∑ i, v i (A i) + ∑ i, ∑ j ∈ A i, p j := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have hle := sum_bundlePrice_le_of_pairwiseDisjoint hA hp
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ univ) => hslack i
  have hslack0 : ∑ i, (u i - (v i (A i) - ∑ j ∈ A i, p j)) = 0 := by linarith
  have hprice : ∑ i, ∑ j ∈ A i, p j = ∑ j, p j := by linarith
  have hu : ∀ i, u i = v i (A i) - ∑ j ∈ A i, p j := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hslack i).mp hslack0 i (mem_univ i)
    linarith
  refine ⟨⟨hA, hp, fun i S => hu i ▸ hc i S, fun j hj => ?_⟩, hu⟩
  rw [← Finset.sum_biUnion (by simpa using hA),
    ← Finset.sum_sdiff (subset_univ (univ.biUnion A))] at hprice
  have hzero : ∑ k ∈ univ \ univ.biUnion A, p k = 0 := by linarith
  refine (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hp k).mp hzero j ?_
  simpa [Finset.mem_sdiff, Finset.mem_biUnion] using hj

/-- **Optimal dual prices support an LP-optimal allocation.** If the indicator of `A` is an
optimal solution of the configuration LP, the price part of every optimal dual solution makes
`A` Walrasian. -/
theorem IsDualOptimal.isWalrasian (hopt : IsPrimalOptimal v (allocationIndicator A))
    {u : ι → ℝ} {p : M → ℝ} (hup : IsDualOptimal v (u, p)) : IsWalrasian v A p := by
  have hA := (allocationIndicator_mem_primalFeasible_iff v A).mp hopt.1
  have heq := hopt.primalObjective_eq_of_isDualOptimal hup
  rw [primalObjective_allocationIndicator] at heq
  exact (isWalrasian_of_dualObjective_eq hA hup.1 heq.symm).1

/-- **Second welfare theorem.** For arbitrary real valuations, if the indicator of an allocation
`A` is an optimal solution of the full configuration LP, then `A` is feasible and some
nonnegative prices support it as a Walrasian equilibrium. The prices are obtained from strong
duality, not assumed. See Blumrosen and Nisan (2007), §11.3.2, Theorem 11.15. -/
theorem exists_isWalrasian_of_isPrimalOptimal_allocationIndicator
    (hopt : IsPrimalOptimal v (allocationIndicator A)) : ∃ p, IsWalrasian v A p := by
  obtain ⟨-, ⟨u, p⟩, -, hup, -⟩ := exists_isPrimalOptimal_isDualOptimal v
  exact ⟨p, hup.isWalrasian hopt⟩

end SecondWelfare

section Integral

omit [Fintype ι] [Fintype M] [DecidableEq M] in
/-- **Integral fractional allocation.** Every weight is zero or one. -/
def IsIntegral (x : ι → Finset M → ℝ) : Prop :=
  ∀ i S, x i S = 0 ∨ x i S = 1

omit [Fintype ι] [Fintype M] in
theorem isIntegral_allocationIndicator (A : ι → Finset M) :
    IsIntegral (allocationIndicator A) := fun i S => by
  rw [allocationIndicator_apply]
  split <;> simp

omit [Fintype ι] [Fintype M] [DecidableEq M] in
/-- **Allocation of an integral solution.** Bidder `i` receives a bundle of weight one if
there is one, and the empty bundle otherwise. For a feasible integral solution the bundle of
weight one is unique (`allocationOf_eq_of_eq_one`). -/
noncomputable def allocationOf (x : ι → Finset M → ℝ) (i : ι) : Finset M :=
  haveI := Classical.propDecidable (∃ S, x i S = 1)
  if h : ∃ S, x i S = 1 then h.choose else ∅

variable {v : ι → Finset M → ℝ} {x : ι → Finset M → ℝ}

/-- **Rows of a feasible integral solution.** A bidder with a bundle `S` of weight one puts
weight zero on every other bundle. -/
theorem eq_ite_of_eq_one (hx : x ∈ (configurationLP v).primalFeasible) (hint : IsIntegral x)
    {i : ι} {S : Finset M} (hS : x i S = 1) (T : Finset M) :
    x i T = if T = S then 1 else 0 := by
  obtain ⟨hnn, hrow, -⟩ := (mem_primalFeasible_iff v x).mp hx
  split_ifs with hT
  · rw [hT, hS]
  · rcases hint i T with h | h
    · exact h
    · have hpair : ∑ U ∈ ({S, T} : Finset (Finset M)), x i U ≤ ∑ U, x i U :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => hnn i U
      rw [Finset.sum_pair (Ne.symm hT), hS, h] at hpair
      linarith [hrow i]

omit [Fintype ι] [Fintype M] [DecidableEq M] in
theorem allocationOf_eq_empty {i : ι} (hi : ¬ ∃ S, x i S = 1) : allocationOf x i = ∅ := by
  unfold allocationOf
  simp only [hi, ↓reduceDIte]

omit [Fintype ι] [Fintype M] [DecidableEq M] in
/-- A bidder with some bundle of weight one receives a bundle of weight one. -/
theorem allocationOf_eq_one {i : ι} (hi : ∃ S, x i S = 1) : x i (allocationOf x i) = 1 := by
  unfold allocationOf
  simp only [hi, ↓reduceDIte]
  exact hi.choose_spec

/-- **The weight-one bundle is the allocated one.** -/
theorem allocationOf_eq_of_eq_one (hx : x ∈ (configurationLP v).primalFeasible)
    (hint : IsIntegral x) {i : ι} {S : Finset M} (hS : x i S = 1) : allocationOf x i = S := by
  have h := eq_ite_of_eq_one hx hint hS (allocationOf x i)
  rw [allocationOf_eq_one ⟨S, hS⟩] at h
  by_contra hne
  simp only [hne, ↓reduceIte] at h
  exact one_ne_zero h

/-- **Rows are indicators or zero.** In a feasible integral solution, bidder `i`'s row is the
indicator of `allocationOf x i` if it has a bundle of weight one, and zero otherwise. -/
theorem eq_allocationIndicator_or_eq_zero (hx : x ∈ (configurationLP v).primalFeasible)
    (hint : IsIntegral x) (i : ι) :
    ((∃ S, x i S = 1) ∧ ∀ T, x i T = allocationIndicator (allocationOf x) i T) ∨
      ((¬ ∃ S, x i S = 1) ∧ ∀ T, x i T = 0) := by
  by_cases hi : ∃ S, x i S = 1
  · refine Or.inl ⟨hi, fun T => ?_⟩
    rw [allocationIndicator_apply]
    exact eq_ite_of_eq_one hx hint (allocationOf_eq_one hi) T
  · refine Or.inr ⟨hi, fun T => ?_⟩
    rcases hint i T with h | h
    · exact h
    · exact absurd ⟨T, h⟩ hi

/-- **The allocation of a feasible solution is feasible.** Bundles of weight one held by distinct
bidders are disjoint, so `allocationOf x` is a feasible allocation for every primal feasible `x`;
integrality is not needed here. -/
theorem pairwiseDisjoint_allocationOf (hx : x ∈ (configurationLP v).primalFeasible) :
    Set.univ.PairwiseDisjoint (allocationOf x) := by
  classical
  obtain ⟨hnn, -, hitem⟩ := (mem_primalFeasible_iff v x).mp hx
  have hone : ∀ {i j}, j ∈ allocationOf x i → x i (allocationOf x i) = 1 := by
    intro i j hj
    by_cases hi : ∃ S, x i S = 1
    · exact allocationOf_eq_one hi
    · rw [allocationOf_eq_empty hi] at hj
      simp at hj
  have hcol : ∀ {i j}, j ∈ allocationOf x i →
      1 ≤ ∑ S ∈ univ.filter (j ∈ ·), x i S := by
    intro i j hj
    rw [← hone hj]
    exact Finset.single_le_sum (fun S _ => hnn i S) (by simpa using hj)
  intro i _ i' _ hii'
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj hj'
  have hpair : ∑ k ∈ ({i, i'} : Finset ι), ∑ S ∈ univ.filter (j ∈ ·), x k S ≤
      ∑ k, ∑ S ∈ univ.filter (j ∈ ·), x k S :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun k _ _ => Finset.sum_nonneg fun S _ => hnn k S
  rw [Finset.sum_pair hii'] at hpair
  linarith [hcol hj, hcol hj', hitem j]

/-- **Row objective of a feasible integral solution.** A bidder with a bundle of weight one
contributes the value of its allocated bundle; a bidder without one contributes zero. -/
theorem sum_mul_eq_ite (hx : x ∈ (configurationLP v).primalFeasible) (hint : IsIntegral x)
    (i : ι) :
    ∑ S, x i S * v i S = if ∃ S, x i S = 1 then v i (allocationOf x i) else 0 := by
  rcases eq_allocationIndicator_or_eq_zero hx hint i with ⟨hi, hrow⟩ | ⟨hi, hrow⟩
  · simp only [hi, ↓reduceIte]
    simp [hrow, allocationIndicator_apply]
  · simp only [hi, ↓reduceIte]
    simp [hrow]

/-- **Integral solutions are dominated by their allocations.** If every empty-bundle value is
nonnegative, the objective of a feasible integral solution is at most the welfare of
`allocationOf x`, which gives the empty bundle to bidders with no bundle of weight one. -/
theorem primalObjective_le_welfare_allocationOf (hx : x ∈ (configurationLP v).primalFeasible)
    (hint : IsIntegral x) (h0 : ∀ i, 0 ≤ v i ∅) :
    (configurationLP v).primalObjective x ≤ ∑ i, v i (allocationOf x i) := by
  rw [primalObjective_eq_welfare]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [sum_mul_eq_ite hx hint i]
  split_ifs with hi
  · exact le_rfl
  · rw [allocationOf_eq_empty hi]
    exact h0 i

/-- **Normalized integral solutions are allocations.** If every empty-bundle value is zero, the
objective of a feasible integral solution equals the welfare of `allocationOf x`. -/
theorem primalObjective_eq_welfare_allocationOf (hx : x ∈ (configurationLP v).primalFeasible)
    (hint : IsIntegral x) (h0 : ∀ i, v i ∅ = 0) :
    (configurationLP v).primalObjective x = ∑ i, v i (allocationOf x i) := by
  rw [primalObjective_eq_welfare]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [sum_mul_eq_ite hx hint i]
  split_ifs with hi
  · rfl
  · rw [allocationOf_eq_empty hi, h0 i]

/-- **The allocation of an integral optimum is LP optimal.** If every empty-bundle value is
nonnegative and `x` is an integral optimal solution, the indicator of `allocationOf x` is also
optimal. -/
theorem IsPrimalOptimal.allocationIndicator_allocationOf (hopt : IsPrimalOptimal v x)
    (hint : IsIntegral x) (h0 : ∀ i, 0 ≤ v i ∅) :
    IsPrimalOptimal v (allocationIndicator (allocationOf x)) := by
  refine ⟨(allocationIndicator_mem_primalFeasible_iff v _).mpr
    (pairwiseDisjoint_allocationOf hopt.1), fun y hy => ?_⟩
  rw [primalObjective_allocationIndicator]
  exact (hopt.2 y hy).trans (primalObjective_le_welfare_allocationOf hopt.1 hint h0)

end Integral

/-- **Walrasian equilibria exist exactly when the LP has an integral optimum.** If every
empty-bundle value is nonnegative, some allocation and nonnegative prices form a Walrasian
equilibrium if and only if the configuration LP has an optimal solution with all weights in
`{0, 1}`. See Blumrosen and Nisan (2007), §11.3.2, Corollary 11.16. -/
theorem exists_isWalrasian_iff_exists_isIntegral_isPrimalOptimal {v : ι → Finset M → ℝ}
    (h0 : ∀ i, 0 ≤ v i ∅) :
    (∃ A p, IsWalrasian v A p) ↔ ∃ x, IsPrimalOptimal v x ∧ IsIntegral x := by
  constructor
  · rintro ⟨A, p, h⟩
    exact ⟨allocationIndicator A, h.isPrimalOptimal_allocationIndicator h0,
      isIntegral_allocationIndicator A⟩
  · rintro ⟨x, hopt, hint⟩
    obtain ⟨p, hp⟩ := exists_isWalrasian_of_isPrimalOptimal_allocationIndicator
      (hopt.allocationIndicator_allocationOf hint h0)
    exact ⟨allocationOf x, p, hp⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
