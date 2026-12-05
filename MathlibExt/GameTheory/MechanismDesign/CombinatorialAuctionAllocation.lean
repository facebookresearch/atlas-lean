/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Feasible allocations and winner determination in combinatorial auctions

Finitely many bidders `ι` bid on a finite set `M` of indivisible items, one copy of each. A
*feasible allocation* gives each bidder a bundle `A.bundle i : Finset M`; distinct bidders get
disjoint bundles, items may stay unallocated and bidders may get the empty bundle. Each bidder
reports a valuation `b i : Finset M → ℝ` of its own bundle; no monotonicity or normalization is
assumed.

*Winner determination* (Blumrosen and Nisan 2007, Definition 11.2) asks for a feasible
allocation maximizing the reported welfare `∑ i, b i (A.bundle i)`. There are finitely many
feasible allocations and the empty allocation is one of them, so an optimum exists; `allocate b`
is one, chosen among the actual feasible allocations, with no selector assumed.

The bundle reports become valuations `outcomeValuation b` of the alternatives `Allocation ι M`,
whose `VCG.welfare` is the reported welfare (`welfare_outcomeValuation`); this is the interface
to the general VCG mechanism.

## Main definitions and results

* `Allocation`, `Allocation.empty`, `Allocation.clear`, `Allocation.restrict`,
  `Allocation.extend`: feasible allocations, the empty allocation, removing one bidder's bundle,
  and moving between the auction and the auction among the other bidders.
* `IsOptimal`, `exists_isOptimal`, `allocate`, `allocate_isOptimal`, `maxWelfare`: optimal
  allocations exist, `allocate b` is one and attains `maxWelfare b`.

## References

* L. Blumrosen and N. Nisan, "Combinatorial auctions", Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, Definitions 11.1 and 11.2.
* T. Roughgarden, CS364A: Algorithmic Game Theory, Stanford University, Fall 2013, Lecture 7,
  §2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-- **Feasible allocation.** Bidder `i` receives the bundle `bundle i`, and distinct bidders
receive disjoint bundles. Items in no bundle stay unallocated, and bidders may receive the empty
bundle (Blumrosen and Nisan 2007, Definition 11.2). -/
structure Allocation (ι M : Type*) where
  /-- **Bundle.** The items allocated to each bidder. -/
  bundle : ι → Finset M
  /-- **Disjointness.** No item is allocated to two distinct bidders. -/
  disjoint : Set.univ.PairwiseDisjoint bundle

namespace Allocation

/-- **Allocations are determined by their bundles.** -/
@[ext]
theorem ext {ι M : Type*} {A B : Allocation ι M} (h : A.bundle = B.bundle) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- **Distinct bidders get disjoint bundles.** -/
theorem disjoint_bundle {ι M : Type*} (A : Allocation ι M) {i j : ι} (h : i ≠ j) :
    Disjoint (A.bundle i) (A.bundle j) :=
  A.disjoint (Set.mem_univ i) (Set.mem_univ j) h

/-- **An item has at most one owner.** -/
theorem notMem_of_mem {ι M : Type*} (A : Allocation ι M) {i j : ι} (h : i ≠ j) {x : M}
    (hx : x ∈ A.bundle i) : x ∉ A.bundle j :=
  Finset.disjoint_left.1 (A.disjoint_bundle h) hx

/-- **The empty allocation.** Every bidder receives the empty bundle. -/
def empty {ι M : Type*} : Allocation ι M where
  bundle _ := ∅
  disjoint := by
    intro _ _ _ _ _
    exact Finset.disjoint_empty_left _

@[simp]
theorem empty_bundle {ι M : Type*} (i : ι) : (empty : Allocation ι M).bundle i = ∅ :=
  rfl

instance {ι M : Type*} : Inhabited (Allocation ι M) :=
  ⟨empty⟩

/-- **Finitely many feasible allocations.** -/
noncomputable instance {ι M : Type*} [Fintype ι] [Fintype M] : Fintype (Allocation ι M) := by
  classical
  exact Fintype.ofEquiv {A : ι → Finset M // Set.univ.PairwiseDisjoint A}
    { toFun := fun A => ⟨A.1, A.2⟩
      invFun := fun A => ⟨A.bundle, A.disjoint⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Removing a bidder's bundle.** Bidder `i` receives the empty bundle and every other bidder
keeps its bundle. -/
def clear {ι M : Type*} [DecidableEq ι] (A : Allocation ι M) (i : ι) : Allocation ι M where
  bundle := Function.update A.bundle i ∅
  disjoint := by
    intro j _ k _ hjk
    simp only [Function.onFun]
    by_cases hj : j = i
    · subst hj
      simp
    · by_cases hk : k = i
      · subst hk
        simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact A.disjoint_bundle hjk

@[simp]
theorem clear_bundle_self {ι M : Type*} [DecidableEq ι] (A : Allocation ι M) (i : ι) :
    (A.clear i).bundle i = ∅ := by
  simp [clear]

/-- **Removing a bidder keeps the others' bundles.** -/
@[simp]
theorem clear_bundle_of_ne {ι M : Type*} [DecidableEq ι] (A : Allocation ι M) {i j : ι}
    (h : j ≠ i) : (A.clear i).bundle j = A.bundle j := by
  simp [clear, Function.update_of_ne h]

/-- **Restriction to the other bidders.** The allocation among the bidders other than `i` that
gives each of them its bundle in `A`. -/
def restrict {ι M : Type*} (A : Allocation ι M) (i : ι) : Allocation {j // j ≠ i} M where
  bundle j := A.bundle j
  disjoint := by
    intro j _ k _ hjk
    exact A.disjoint_bundle fun h => hjk (Subtype.ext h)

/-- **Extension by an absent bidder.** The allocation that gives bidder `i` the empty bundle and
every other bidder its bundle in `C`. -/
def extend {ι M : Type*} [DecidableEq ι] (i : ι) (C : Allocation {j // j ≠ i} M) :
    Allocation ι M where
  bundle j := if h : j = i then ∅ else C.bundle ⟨j, h⟩
  disjoint := by
    intro j _ k _ hjk
    simp only [Function.onFun]
    by_cases hj : j = i
    · simp [hj]
    · by_cases hk : k = i
      · simp [hk]
      · simp only [hj, hk, dite_false]
        exact C.disjoint_bundle fun h => hjk (congrArg Subtype.val h)

/-- The absent bidder receives the empty bundle when an allocation is extended. -/
@[simp]
theorem extend_bundle_self {ι M : Type*} [DecidableEq ι] (i : ι) (C : Allocation {j // j ≠ i} M) :
    (extend i C).bundle i = ∅ := by
  simp [extend]

/-- Extending an allocation leaves every bidder other than the absent bidder with its bundle. -/
theorem extend_bundle_of_ne {ι M : Type*} [DecidableEq ι] (i : ι) (C : Allocation {j // j ≠ i} M)
    {j : ι} (h : j ≠ i) : (extend i C).bundle j = C.bundle ⟨j, h⟩ := by
  simp [extend, h]

section Owners

variable {ι M : Type*}

/-- The owner of a good in a feasible allocation, or `none` if the good is unsold. -/
noncomputable def owner (A : Allocation ι M) (j : M) : Option ι := by
  classical
  exact if h : ∃ i, j ∈ A.bundle i then some h.choose else none

/-- Bidder `i` owns a good exactly when it belongs to `i`'s bundle. -/
theorem owner_eq_some_iff (A : Allocation ι M) (j : M) (i : ι) :
    A.owner j = some i ↔ j ∈ A.bundle i := by
  classical
  unfold owner
  constructor
  · intro h
    split_ifs at h with hex
    rw [← Option.some_injective _ h]
    exact hex.choose_spec
  · intro hj
    have hex : ∃ i, j ∈ A.bundle i := ⟨i, hj⟩
    split_ifs
    congr 1
    by_contra hne
    exact A.notMem_of_mem hne hex.choose_spec hj

/-- Give each bidder the goods labeled by that bidder; goods labeled `none` remain unsold. -/
def ofOwner [Fintype M] [DecidableEq ι] (f : M → Option ι) : Allocation ι M :=
  ⟨fun i => univ.filter fun j => f j = some i, by
    intro i _ k _ hik
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hi hk
    simp only [Finset.mem_filter] at hi hk
    exact hik (Option.some_injective _ (hi.2.symm.trans hk.2))⟩

theorem mem_ofOwner [Fintype M] [DecidableEq ι] (f : M → Option ι) (i : ι) (j : M) :
    j ∈ (ofOwner f).bundle i ↔ f j = some i := by
  simp [ofOwner]

/-- With finitely many goods, feasible allocations correspond to partial assignments of goods
to bidders. Goods may remain unsold, and bidders may receive the empty bundle. -/
noncomputable def equivOwner [Fintype M] : Allocation ι M ≃ (M → Option ι) := by
  classical
  exact
    { toFun := owner
      invFun := ofOwner
      left_inv := fun A => by
        ext i j
        rw [mem_ofOwner, owner_eq_some_iff]
      right_inv := fun f => by
        funext j
        show (ofOwner f).owner j = f j
        cases hf : (ofOwner f).owner j with
        | none =>
          cases hfj : f j with
          | none => rfl
          | some i =>
            have h := (owner_eq_some_iff (ofOwner f) j i).2 ((mem_ofOwner f i j).2 hfj)
            rw [hf] at h
            cases h
        | some i =>
          exact ((mem_ofOwner f i j).1 ((owner_eq_some_iff (ofOwner f) j i).1 hf)).symm }

end Owners

end Allocation

/-- For `n` bidders and `m` distinct goods there are `(n + 1) ^ m` feasible allocations:
each good is assigned to one bidder or left unsold. -/
theorem card_allocation (ι M : Type*) [Fintype ι] [Fintype M] :
    Fintype.card (Allocation ι M) = (Fintype.card ι + 1) ^ Fintype.card M := by
  classical
  rw [Fintype.card_congr Allocation.equivOwner, Fintype.card_fun, Fintype.card_option]

/-! ### Winner determination -/

/-- **Bundle reports as valuations of allocations.** Bidder `i` values the allocation `A` at its
reported value `b i (A.bundle i)` of its own bundle. -/
def outcomeValuation {ι M : Type*} (b : ι → Finset M → ℝ) : ι → Allocation ι M → ℝ :=
  fun i A => b i (A.bundle i)

/-- **Welfare of an allocation.** The VCG welfare of an allocation is the sum of the bidders'
reported values of their own bundles. -/
theorem welfare_outcomeValuation {ι M : Type*} [Fintype ι] (b : ι → Finset M → ℝ)
    (A : Allocation ι M) : VCG.welfare (outcomeValuation b) A = ∑ i, b i (A.bundle i) :=
  rfl

/-- **Optimal allocation.** The feasible allocation `A` maximizes the reported welfare among all
feasible allocations (Blumrosen and Nisan 2007, Definition 11.2). -/
def IsOptimal {ι M : Type*} [Fintype ι] (b : ι → Finset M → ℝ) (A : Allocation ι M) : Prop :=
  ∀ B : Allocation ι M, ∑ i, b i (B.bundle i) ≤ ∑ i, b i (A.bundle i)

/-- **Welfare maximizer over a finite set of alternatives.** An alternative of largest welfare,
chosen among the finitely many alternatives. -/
noncomputable def outcomeArgmax {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (v : ι → A → ℝ) : A :=
  Classical.choose (exists_max_image univ (VCG.welfare v) univ_nonempty)

/-- **The welfare maximizer maximizes the welfare.** -/
theorem welfare_le_outcomeArgmax {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (v : ι → A → ℝ) (a : A) : VCG.welfare v a ≤ VCG.welfare v (outcomeArgmax v) :=
  (Classical.choose_spec (exists_max_image univ (VCG.welfare v) univ_nonempty)).2 a (mem_univ a)

/-- **Winner determination.** A feasible allocation that maximizes the reported welfare. -/
noncomputable def allocate {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ) :
    Allocation ι M :=
  outcomeArgmax (outcomeValuation b)

/-- **The chosen allocation is optimal.** -/
theorem allocate_isOptimal {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ) :
    IsOptimal b (allocate b) :=
  welfare_le_outcomeArgmax (outcomeValuation b)

/-- **Winner determination has a solution.** Every finite auction has an optimal feasible
allocation, with no monotonicity or normalization of the reports. -/
theorem exists_isOptimal {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ) :
    ∃ A : Allocation ι M, IsOptimal b A :=
  ⟨allocate b, allocate_isOptimal b⟩

/-- **The optimal welfare.** The largest reported welfare of a feasible allocation. -/
noncomputable def maxWelfare {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun A : Allocation ι M => ∑ i, b i (A.bundle i)

/-- **Every feasible allocation has at most the optimal welfare.** -/
theorem welfare_le_maxWelfare {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ)
    (A : Allocation ι M) : ∑ i, b i (A.bundle i) ≤ maxWelfare b :=
  le_sup' (fun A : Allocation ι M => ∑ i, b i (A.bundle i)) (mem_univ A)

/-- **An optimal allocation attains the optimal welfare.** -/
theorem IsOptimal.welfare_eq_maxWelfare {ι M : Type*} [Fintype ι] [Fintype M]
    {b : ι → Finset M → ℝ} {A : Allocation ι M} (hA : IsOptimal b A) :
    ∑ i, b i (A.bundle i) = maxWelfare b :=
  le_antisymm (welfare_le_maxWelfare b A) (sup'_le _ _ fun B _ => hA B)

/-- **The chosen allocation attains the optimal welfare.** -/
theorem welfare_allocate {ι M : Type*} [Fintype ι] [Fintype M] (b : ι → Finset M → ℝ) :
    ∑ i, b i ((allocate b).bundle i) = maxWelfare b :=
  (allocate_isOptimal b).welfare_eq_maxWelfare

/-- **A unique optimum is the chosen allocation.** If every feasible allocation with at least
the welfare of `A` equals `A`, then winner determination chooses `A`. -/
theorem allocate_eq_of_unique {ι M : Type*} [Fintype ι] [Fintype M] {b : ι → Finset M → ℝ}
    {A : Allocation ι M}
    (h : ∀ B : Allocation ι M, ∑ i, b i (A.bundle i) ≤ ∑ i, b i (B.bundle i) → B = A) :
    allocate b = A :=
  h _ (allocate_isOptimal b A)

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
