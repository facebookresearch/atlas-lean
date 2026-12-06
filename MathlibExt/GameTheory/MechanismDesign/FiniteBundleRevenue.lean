/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
public import MathlibExt.GameTheory.MechanismDesign.FiniteMenuChoice
public import MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Finite one-buyer revenue benchmarks for bundle valuations

A deterministic separate sale is a menu of all subsets at the sums of their item prices.
For general monotone valuations this is not separate acceptance of each good. A pure bundle
sale offers only the grand bundle and the outside option. The optimal benchmark permits all
DSIC, individually rational lotteries over whole allocations with signed expected payments.

* S. Hart and N. Nisan, *Approximate Revenue Maximization with Multiple Items*,
  [arXiv:1204.1846v2](https://arxiv.org/abs/1204.1846v2), §§1–2 and footnote 3, for the
  additive one-buyer benchmarks and seller-favored ties. The subset-price menu here extends
  the additive separate-sale benchmark to normalized monotone bundle valuations.
* S. Hart and N. Nisan, *Selling Multiple Correlated Goods: Revenue Maximization and Menu-Size
  Complexity*, JET 183 (2019), §3.2, for lottery menus evaluated by expected quasilinear utility.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteBundleRevenue

open Finset Convexity FiniteMonopolyRevenue

/-- The sum of the item prices in a bundle. -/
def itemPrice {G : Type*} (p : G → ℝ) (S : Finset G) : ℝ := ∑ g ∈ S, p g

/-- A bundle realized with certainty for the sole buyer. -/
def bundleLottery {G : Type*} [DecidableEq G] (S : Finset G) : AllocationLottery G Unit :=
  .single (fun g ↦ if g ∈ S then some () else none)

/-- The point mass for a bundle has exactly that bundle's value. -/
@[simp] theorem expectedValue_bundleLottery {G : Type*} [Fintype G] [DecidableEq G]
    (v : BundleValuation G) (S : Finset G) :
    (bundleLottery S).expectedValue () v = v.value S := by
  rw [bundleLottery, AllocationLottery.expectedValue_single]
  congr 1
  ext g
  simp [mem_allocationBundle]

/-- Bundle selected from all subsets, ranked by surplus, total payment, then a fixed
numbering of bundles independent of the price vector and reported valuation. -/
def itemChoice {G : Type*} [Fintype G]
    (p : G → ℝ) (v : BundleValuation G) : Finset G :=
  let e := Fintype.equivFin (Finset G)
  e.symm (FiniteMenu.select univ ⟨e ∅, mem_univ _⟩
    (fun j ↦ v.value (e.symm j) - itemPrice p (e.symm j)) (fun j ↦ itemPrice p (e.symm j)))

/-- The chosen bundle has at least as much utility as every subset. -/
theorem itemChoice_utility {G : Type*} [Fintype G]
    (p : G → ℝ) (v : BundleValuation G) (S : Finset G) :
    v.value S - itemPrice p S ≤ v.value (itemChoice p v) - itemPrice p (itemChoice p v) := by
  let e := Fintype.equivFin (Finset G)
  simpa [itemChoice, e] using FiniteMenu.utility_le_select univ ⟨e ∅, mem_univ _⟩
    (fun j ↦ v.value (e.symm j) - itemPrice p (e.symm j)) (fun j ↦ itemPrice p (e.symm j))
    (e := e S) (mem_univ _)

/-- Among surplus maximizers, the chosen bundle has highest total payment. -/
theorem itemChoice_payment {G : Type*} [Fintype G]
    (p : G → ℝ) (v : BundleValuation G) (S : Finset G)
    (h : v.value S - itemPrice p S = v.value (itemChoice p v) - itemPrice p (itemChoice p v)) :
    itemPrice p S ≤ itemPrice p (itemChoice p v) := by
  let e := Fintype.equivFin (Finset G)
  simpa [itemChoice, e] using FiniteMenu.payment_le_select_of_utility_eq univ ⟨e ∅, mem_univ _⟩
    (fun j ↦ v.value (e.symm j) - itemPrice p (e.symm j)) (fun j ↦ itemPrice p (e.symm j))
    (e := e S) (mem_univ _) (by simpa [itemChoice, e] using h)

/-- For nonnegative item values and prices, the selected bundle's payment equals the sum of
prices of the goods whose value is at least their price. This does not assert equality of bundles:
including or omitting a free, zero-valued good leaves both utility and payment unchanged. -/
theorem itemPrice_itemChoice_ofAdditive {G : Type*} [Fintype G]
    (p w : G → ℝ) (hp : ∀ g, 0 ≤ p g)
    (hw : ∀ g, 0 ≤ w g) :
    itemPrice p (itemChoice p (BundleValuation.ofAdditive w hw)) =
      ∑ g, postedPayment (p g) (w g) := by
  classical
  let v := BundleValuation.ofAdditive w hw
  let S := itemChoice p v
  let A := univ.filter fun g ↦ p g ≤ w g
  let d (g : G) := w g - p g
  have hsum (B : Finset G) : v.value B - itemPrice p B = ∑ g ∈ B, d g :=
    (Finset.sum_sub_distrib (s := B) w p).symm
  have hS : S ⊆ A := by
    intro g hg
    by_contra h
    have hneg : d g < 0 := sub_neg.mpr (lt_of_not_ge (fun hle ↦
      h (mem_filter.mpr ⟨mem_univ g, hle⟩)))
    have hbest := itemChoice_utility p v (S.erase g)
    change v.value (S.erase g) - itemPrice p (S.erase g) ≤ v.value S - itemPrice p S at hbest
    rw [hsum, hsum, ← sum_erase_add _ _ hg] at hbest
    linarith
  have hmax : v.value A - itemPrice p A = v.value S - itemPrice p S := by
    refine le_antisymm (itemChoice_utility p v A) ?_
    rw [hsum, hsum]
    exact sum_le_sum_of_subset_of_nonneg hS fun g hg _ ↦ sub_nonneg.mpr (mem_filter.mp hg).2
  calc
    itemPrice p S = itemPrice p A :=
      le_antisymm (sum_le_sum_of_subset_of_nonneg hS fun g _ _ ↦ hp g)
        (itemChoice_payment p v A hmax)
    _ = _ := by simp [A, itemPrice, sum_filter, postedPayment]

/-- The feasible deterministic outcomes in the one-buyer revenue program evaluate by
looking up the bundle that the allocation assigns to the buyer. -/
def outcomeValue {G T : Type*} [Fintype G]
    (v : T → BundleValuation G) (_ : Unit) (t : T) (a : G → Option Unit) : ℝ :=
  (v t).value (allocationBundle a ())

private theorem programValue_eq {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (t : T) (L : AllocationLottery G Unit) :
    FiniteRevenueProgram.expectedValue (outcomeValue v) () t L = L.expectedValue () (v t) := by
  rw [AllocationLottery.expectedValue_eq_sum, FiniteRevenueProgram.expectedValue]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The direct mechanism giving the buyer their chosen subset at the corresponding sum of
item prices. -/
def itemMechanism {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (p : G → ℝ) :
    FiniteRevenueProgram.Mechanism (fun _ : Unit ↦ T) (G → Option Unit) :=
  fun b ↦ (bundleLottery (itemChoice p (v (b ()))), fun _ ↦ itemPrice p (itemChoice p (v (b ()))))

/-- Item pricing is feasible in the unrestricted lottery program: joint feasibility, DSIC,
and profilewise IR, including on zero-probability reports. -/
theorem itemMechanism_feasible {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (p : G → ℝ) :
    FiniteRevenueProgram.ExPostFeasible (outcomeValue v)
      (FiniteRevenueProgram.ofMechanism (itemMechanism v p)) := by
  rw [FiniteRevenueProgram.exPostFeasible_ofMechanism_iff]
  constructor
  · intro i b r
    cases i
    simpa [FiniteRevenueProgram.utility, Taxation.quasilinearUtility, itemMechanism,
      programValue_eq] using itemChoice_utility p (v (b ())) (itemChoice p (v r))
  · intro i b
    cases i
    simpa [FiniteRevenueProgram.utility, Taxation.quasilinearUtility, itemMechanism,
      programValue_eq, itemPrice, (v (b ())).value_empty] using itemChoice_utility p (v (b ())) ∅

/-- If the reported grand-bundle value is at least the posted price, allocate the grand bundle
and charge that price. Otherwise allocate nothing and charge zero. At price and value zero,
allocating the grand bundle implements a fixed residual tie rule. -/
def bundleMechanism {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (p : ℝ) :
    FiniteRevenueProgram.Mechanism (fun _ : Unit ↦ T) (G → Option Unit) :=
  fun b ↦ (bundleLottery (if p ≤ (v (b ())).value univ then univ else ∅),
    fun _ ↦ postedPayment p ((v (b ())).value univ))

private theorem bundleMechanism_utility {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (p : ℝ) (t : T)
    (b : Unit → T) :
    FiniteRevenueProgram.utility (outcomeValue v) () t (bundleMechanism v p b) =
      (v t).value univ * postedAllocation p ((v (b ())).value univ) -
        postedPayment p ((v (b ())).value univ) := by
  by_cases h : p ≤ (v (b ())).value univ <;>
    simp [FiniteRevenueProgram.utility, Taxation.quasilinearUtility, bundleMechanism,
      programValue_eq, postedAllocation, h, (v t).value_empty]

/-- A pure grand-bundle price is feasible in the same unrestricted lottery program. -/
theorem bundleMechanism_feasible {G T : Type*} [Fintype G] [DecidableEq G]
    (v : T → BundleValuation G) (p : ℝ) :
    FiniteRevenueProgram.ExPostFeasible (outcomeValue v)
      (FiniteRevenueProgram.ofMechanism (bundleMechanism v p)) := by
  rw [FiniteRevenueProgram.exPostFeasible_ofMechanism_iff]
  constructor
  · intro i b r
    cases i
    simpa [bundleMechanism_utility] using postedPrice_incentiveCompatible p
      ((v (b ())).value univ) ((v r).value univ)
  · intro i b
    cases i
    rw [bundleMechanism_utility]
    exact postedPrice_individuallyRational _ _

/-- Ex-post feasible lottery-program revenues under the finite prior on types. -/
def feasibleRevenues {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : Set ℝ :=
  {r | ∃ x, FiniteRevenueProgram.ExPostFeasible (outcomeValue v) x ∧
    FiniteRevenueProgram.revenueRow (fun b ↦ μ.weights (b ())) x = r}

/-- The feasible revenue set includes exactly the revenues of all DSIC and profilewise IR
mechanisms on feasible joint lotteries. No nonnegativity restriction is placed on transfers. -/
theorem mem_feasibleRevenues_iff {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) (r : ℝ) :
    r ∈ feasibleRevenues v μ ↔
      ∃ m : FiniteRevenueProgram.Mechanism (fun _ : Unit ↦ T) (G → Option Unit),
        IsDominantStrategyIncentiveCompatible (FiniteRevenueProgram.utility (outcomeValue v)) m ∧
        FiniteRevenueProgram.IsExPostIR (outcomeValue v) m ∧
        FiniteRevenueProgram.expectedRevenue (fun b ↦ μ.weights (b ())) m = r :=
  FiniteRevenueProgram.exists_exPostFeasible_revenue_iff (outcomeValue v) _ r

/-- SREV: supremal revenue of nonnegative item prices with seller-favored subset choice. -/
def srev {G T : Type*} [Fintype G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : ℝ :=
  sSup {r | ∃ p : G → ℝ, (∀ g, 0 ≤ p g) ∧
    expectedPayment μ.weights (fun t ↦ itemPrice p (itemChoice p (v t))) = r}

/-- BREV: supremal revenue of a single nonnegative posted price for the grand bundle. -/
def brev {G T : Type*} [Fintype G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : ℝ :=
  sSup {r | ∃ p : ℝ, 0 ≤ p ∧ postedRevenue (fun t ↦ (v t).value univ) μ.weights p = r}

/-- OPT: supremal revenue of all DSIC, profilewise IR direct mechanisms with feasible
lotteries, represented by their equivalent finite revenue program. -/
def opt {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : ℝ := sSup (feasibleRevenues v μ)

private def typeEquiv {T : Type*} : (Unit → T) ≃ T where
  toFun b := b ()
  invFun t := fun _ ↦ t
  left_inv b := show (fun _ : Unit ↦ b ()) = b from funext fun ⟨⟩ ↦ rfl
  right_inv t := show (fun _ : Unit ↦ t) () = t from rfl

private theorem programRevenue_eq {G T : Type*} [Fintype T]
    (μ : StdSimplex ℝ T)
    (m : FiniteRevenueProgram.Mechanism (fun _ : Unit ↦ T) (G → Option Unit)) :
    FiniteRevenueProgram.expectedRevenue (fun b ↦ μ.weights (b ())) m =
      expectedPayment μ.weights (fun t ↦ (m (fun _ ↦ t)).2 ()) := by
  simp only [FiniteRevenueProgram.expectedRevenue, expectedPayment, Fintype.sum_unique]
  exact (typeEquiv (T := T)).sum_comp (fun t ↦ μ.weights t * (m (fun _ ↦ t)).2 ())

/-- Every item-price revenue belongs to the unrestricted feasible revenue set. -/
theorem itemRevenue_mem {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) (p : G → ℝ) :
    expectedPayment μ.weights (fun t ↦ itemPrice p (itemChoice p (v t))) ∈
      feasibleRevenues v μ := by
  refine ⟨FiniteRevenueProgram.ofMechanism (itemMechanism v p), itemMechanism_feasible v p, ?_⟩
  rw [FiniteRevenueProgram.revenueRow_ofMechanism, programRevenue_eq]
  rfl

/-- Every pure bundle-price revenue belongs to the unrestricted feasible revenue set. -/
theorem bundleRevenue_mem {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) (p : ℝ) :
    postedRevenue (fun t ↦ (v t).value univ) μ.weights p ∈ feasibleRevenues v μ := by
  refine ⟨FiniteRevenueProgram.ofMechanism (bundleMechanism v p), bundleMechanism_feasible v p, ?_⟩
  rw [FiniteRevenueProgram.revenueRow_ofMechanism, programRevenue_eq]
  exact expectedPayment_postedPayment _ _ _

private theorem le_expectedGrandValue_of_mem {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T)
    {r : ℝ} (hr : r ∈ feasibleRevenues v μ) :
    r ≤ expectedPayment μ.weights (fun t ↦ (v t).value univ) := by
  obtain ⟨m, _, hIR, rfl⟩ := (mem_feasibleRevenues_iff v μ r).mp hr
  rw [programRevenue_eq]
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (μ.weights_nonneg t)
  let b : Unit → T := fun _ ↦ t
  have hp : (m b).2 () ≤ FiniteRevenueProgram.expectedValue (outcomeValue v) () t (m b).1 :=
    sub_nonneg.mp (hIR () b)
  refine hp.trans ?_
  rw [FiniteRevenueProgram.expectedValue]
  calc
    _ ≤ ∑ a, (v t).value univ * (m b).1.weights a := by
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_right ((v t).monotone (subset_univ _)) ((m b).1.weights_nonneg a)
    _ = _ := by rw [← mul_sum, StdSimplex.total_of_fintype, mul_one]

/-- Attainable lottery revenues are bounded above, so the real supremum is finite. -/
theorem feasibleRevenues_bddAbove {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) :
    BddAbove (feasibleRevenues v μ) :=
  ⟨_, fun _ h ↦ le_expectedGrandValue_of_mem v μ h⟩

/-- Profilewise participation bounds OPT by the prior mean of the grand-bundle value. -/
theorem opt_le_expectedGrandValue {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) :
    opt v μ ≤ expectedPayment μ.weights (fun t ↦ (v t).value univ) :=
  csSup_le ⟨_, bundleRevenue_mem v μ 0⟩ (fun _ h ↦ le_expectedGrandValue_of_mem v μ h)

/-- The supremal revenue from separate sales is at most the unrestricted optimum. -/
theorem srev_le_opt {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : srev v μ ≤ opt v μ := by
  unfold srev
  refine csSup_le ?_ ?_
  · exact ⟨_, fun _ ↦ 0, fun _ ↦ le_rfl, rfl⟩
  rintro _ ⟨p, _, rfl⟩
  exact le_csSup (feasibleRevenues_bddAbove v μ) (itemRevenue_mem v μ p)

/-- The supremal revenue from grand-bundle sales is at most the unrestricted optimum. -/
theorem brev_le_opt {G T : Type*} [Fintype G] [DecidableEq G] [Fintype T]
    (v : T → BundleValuation G) (μ : StdSimplex ℝ T) : brev v μ ≤ opt v μ := by
  unfold brev
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, le_rfl, rfl⟩
  rintro _ ⟨p, _, rfl⟩
  exact le_csSup (feasibleRevenues_bddAbove v μ) (bundleRevenue_mem v μ p)

/-- On a finite prior of additive types, SREV coincides with the supremum of the expected
sum of the individual posted payments. Independence of item values is not required. -/
theorem srev_ofAdditive {G T : Type*} [Fintype G] [Fintype T]
    (w : T → G → ℝ) (hw : ∀ t g, 0 ≤ w t g) (μ : StdSimplex ℝ T) :
    srev (fun t ↦ BundleValuation.ofAdditive (w t) (hw t)) μ =
      sSup {r | ∃ p : G → ℝ, (∀ g, 0 ≤ p g) ∧
        expectedPayment μ.weights (fun t ↦ ∑ g, postedPayment (p g) (w t g)) = r} := by
  unfold srev
  congr 1
  ext r
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  simp [itemPrice_itemChoice_ofAdditive, hp]

end MathlibExt.GameTheory.MechanismDesign.FiniteBundleRevenue
