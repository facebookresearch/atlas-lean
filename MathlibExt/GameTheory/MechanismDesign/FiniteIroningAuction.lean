/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteIroning
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Optimal auctions for finite priors by ironing

Bidders have independent values, each drawn from a `FiniteValuePrior`. This file connects the
single-buyer ironing results of `FiniteIroning` to the canonical incentive notions of
`RevelationPrinciple` and builds the optimal auction.

* A single buyer's finite incentive compatibility is dominant-strategy incentive compatibility
  of the corresponding one-agent direct mechanism.
* A monotone allocation with the adjacent downward constraints binding is incentive compatible.
* On a maximal pooled block every ironed value is the slope of the revenue curve's chord across
  the block.
* For several bidders and a Bayesian incentive-compatible direct mechanism under the product
  prior, expected revenue is at most the expected ironed virtual surplus minus the interim
  utilities of the lowest types, with equality when each bidder's adjacent downward constraints
  bind and its interim allocation pools.
* The ironed auction awards the item to the bidder with the highest positive ironed virtual
  value, breaking ties toward the lowest bidder index, and charges Myerson payments. It is
  dominant-strategy incentive compatible and individually rational, each bidder gets utility
  zero at its lowest value index, and its expected revenue is at least that of every Bayesian
  incentive-compatible mechanism with feasible allocations and interim-individually-rational
  lowest types.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6, in the
  discrete form: `revenue_le_ironed` and `revenue_eq_ironed` correspond to the integration by
  parts (6.9) with the ironing inequality (6.12) and the pooling equality (6.13), and
  `revenue_le_revenue_ironedAuction` to the Theorem of §6 (p. 69) with its pointwise
  maximization (6.11). Myerson splits ties uniformly; the ironed auction here breaks them toward
  the lowest bidder index.
* J. D. Hartline, *Mechanism Design and Approximation*, Chapter 3: the ironed revenue curve and
  its slopes, the ironed virtual values (Definition 3.3.8, p. 80).
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Finset

namespace FiniteValuePrior

variable {n : ℕ} (P : FiniteValuePrior n)

/-! ### Monotone allocations with binding downward constraints -/

/-- **Binding downward constraints give incentive compatibility.** If the allocation is
nondecreasing and each type's utility exceeds the next lower type's by exactly the value gap
times that type's allocation, the mechanism is incentive compatible. -/
theorem isIncentiveCompatible_of_monotone_of_binding {x p : Fin (n + 1) → ℝ} (hx : Monotone x)
    (hbind : ∀ i : Fin n, P.value i.succ * x i.succ - p i.succ =
      P.value i.castSucc * x i.castSucc - p i.castSucc +
        (P.value i.succ - P.value i.castSucc) * x i.castSucc) :
    P.IsIncentiveCompatible x p := by
  let e : ℕ → Fin (n + 1) := fun k ↦ ⟨min k n, by omega⟩
  let V : ℕ → ℝ := fun k ↦ P.value (e k)
  let X : ℕ → ℝ := fun k ↦ x (e k)
  let U : ℕ → ℝ := fun k ↦ P.value (e k) * x (e k) - p (e k)
  have he : ∀ k (hk : k ≤ n), e k = ⟨k, by omega⟩ := fun k hk ↦ Fin.ext (by simp [e, hk])
  have hVm : ∀ a b, a ≤ b → V a ≤ V b := fun a b hab ↦
    P.strictMono_value.monotone (Fin.mk_le_mk.mpr (by omega))
  have hXm : ∀ a b, a ≤ b → X a ≤ X b := fun a b hab ↦ hx (Fin.mk_le_mk.mpr (by omega))
  have hstep : ∀ k, k < n → U (k + 1) = U k + (V (k + 1) - V k) * X k := by
    intro k hk
    have h := hbind ⟨k, hk⟩
    have e1 : e (k + 1) = (⟨k, hk⟩ : Fin n).succ := by rw [he _ hk]; rfl
    have e0 : e k = (⟨k, hk⟩ : Fin n).castSucc := by rw [he _ hk.le]; rfl
    simp only [U, V, X, e1, e0]
    linarith
  have key : ∀ a b, a ≤ b → b ≤ n →
      (V b - V a) * X a ≤ U b - U a ∧ U b - U a ≤ (V b - V a) * X b := by
    intro a b hab hbn
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [hstep b (by omega)]
      have h1 := hXm a b hab
      have h2 := hXm b (b + 1) (by omega)
      have h3 := hVm b (b + 1) (by omega)
      have h4 := hVm a b hab
      constructor <;> nlinarith
  intro i j
  have hi : e i.val = i := Fin.ext (by simp [e, Nat.le_of_lt_succ i.isLt])
  have hj : e j.val = j := Fin.ext (by simp [e, Nat.le_of_lt_succ j.isLt])
  rcases le_total j.val i.val with hji | hij
  · have := (key j.val i.val hji (Nat.le_of_lt_succ i.isLt)).1
    simp only [U, V, X, hi, hj] at this
    linarith
  · have := (key i.val j.val hij (Nat.le_of_lt_succ j.isLt)).2
    simp only [U, V, X, hi, hj] at this
    linarith

/-! ### Canonical incentive notions for one buyer -/

/-- The one-agent direct mechanism of an allocation and payment rule: the outcome of a reported
listed value is its allocation and payment. -/
def directMechanism (x p : Fin (n + 1) → ℝ) (θ : Unit → Fin (n + 1)) : ℝ × ℝ :=
  (x (θ ()), p (θ ()))

/-- Quasilinear utility of a buyer with listed-value index `θ` from an allocation and payment. -/
def buyerUtility (_ : Unit) (θ : Fin (n + 1)) (o : ℝ × ℝ) : ℝ := P.value θ * o.1 - o.2

/-- **Bridge to dominant-strategy incentive compatibility.** Finite incentive compatibility is
`IsDominantStrategyIncentiveCompatible` for the one-agent direct mechanism. -/
theorem isIncentiveCompatible_iff_isDominantStrategyIncentiveCompatible
    (x p : Fin (n + 1) → ℝ) :
    P.IsIncentiveCompatible x p ↔
      MechanismDesign.IsDominantStrategyIncentiveCompatible (Θ := fun _ : Unit ↦ Fin (n + 1))
        P.buyerUtility (directMechanism x p) := by
  constructor
  · intro h i θ θi'
    simpa [buyerUtility, directMechanism] using h (θ ()) θi'
  · intro h i j
    have := h () (fun _ ↦ i) j
    simpa [buyerUtility, directMechanism] using this

/-! ### Pooled blocks -/

/-- **Pooled block average.** Let `s ≤ t` be value indices such that the least concave majorant
touches the revenue curve at the knots `s` and `t + 1` and lies strictly above it at every knot
strictly between. Then the ironed value of every listed value in the block `s, …, t` is the
slope of the revenue curve's chord across the block. -/
theorem ironedSlope_eq_of_block {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n)
    (hs : P.ironingMajorant (P.tailQuantile ⟨s, by omega⟩) = P.revenueKnot ⟨s, by omega⟩)
    (ht : P.ironingMajorant (P.tailQuantile ⟨t + 1, by omega⟩) =
      P.revenueKnot ⟨t + 1, by omega⟩)
    (hgap : ∀ k (hk : s < k ∧ k ≤ t), P.revenueKnot ⟨k, by omega⟩ <
      P.ironingMajorant (P.tailQuantile ⟨k, by omega⟩))
    (i : ℕ) (hi : s ≤ i ∧ i ≤ t) :
    P.ironedSlope ⟨i, by omega⟩ =
      (P.revenueKnot ⟨s, by omega⟩ - P.revenueKnot ⟨t + 1, by omega⟩) /
        (P.tailQuantile ⟨s, by omega⟩ - P.tailQuantile ⟨t + 1, by omega⟩) := by
  let q : ℕ → ℝ := fun k ↦ P.tailQuantile ⟨min k (n + 1), by omega⟩
  let M : ℕ → ℝ := fun k ↦ P.ironingMajorant (q k)
  let b : ℕ → ℝ := fun k ↦ P.ironedSlope ⟨min k n, by omega⟩
  have hq : ∀ k (hk : k ≤ n + 1), q k = P.tailQuantile ⟨k, by omega⟩ := fun k hk ↦
    congrArg P.tailQuantile (Fin.ext (by simp [hk]))
  have hb : ∀ k (hk : k ≤ n), b k = P.ironedSlope ⟨k, by omega⟩ := fun k hk ↦
    congrArg P.ironedSlope (Fin.ext (by simp [hk]))
  -- one step of the block
  have hstep : ∀ k (hk : k ≤ n), b k * (q k - q (k + 1)) = M k - M (k + 1) := by
    intro k hk
    have hcs : (⟨k, by omega⟩ : Fin (n + 1)).castSucc = ⟨k, by omega⟩ := rfl
    have hsu : (⟨k, by omega⟩ : Fin (n + 1)).succ = ⟨k + 1, by omega⟩ := rfl
    have hm := P.tailQuantile_sub_tailQuantile_succ ⟨k, by omega⟩
    rw [hcs, hsu] at hm
    simp only [M, hb k hk, hq k (by omega), hq (k + 1) (by omega), ironedSlope, hcs, hsu, hm]
    field_simp [(P.mass_pos ⟨k, by omega⟩).ne']
  -- constancy along the block
  have hconst : ∀ k, s ≤ k → k < t → b k = b (k + 1) := by
    intro k hsk hkt
    have h := P.ironedSlope_eq_of_gap ⟨k, by omega⟩ (by
      have := hgap (k + 1) ⟨by omega, by omega⟩
      exact this)
    rw [hb k (by omega), hb (k + 1) (by omega)]
    exact h
  have hall : ∀ k, s ≤ k → k ≤ t → b k = b s := by
    intro k hsk hkt
    induction k, hsk using Nat.le_induction with
    | base => rfl
    | succ k hsk ih => rw [← hconst k hsk (by omega), ih (by omega)]
  -- accumulate
  have hacc : ∀ k, s ≤ k → k ≤ t → b s * (q s - q (k + 1)) = M s - M (k + 1) := by
    intro k hsk hkt
    induction k, hsk using Nat.le_induction with
    | base => exact hstep s (by omega)
    | succ k hsk ih =>
      have h1 := ih (by omega)
      have h2 := hstep (k + 1) (by omega)
      rw [hall (k + 1) (by omega) hkt] at h2
      linarith
  have key := hacc t hst le_rfl
  have hqlt : q (t + 1) < q s := by
    rw [hq s (by omega), hq (t + 1) (by omega)]
    exact P.tailQuantile_strictAnti (Fin.mk_lt_mk.mpr (by omega))
  rw [← hb i (by omega), hall i hi.1 hi.2, ← hq s (by omega), ← hq (t + 1) (by omega)]
  have hMs : M s = P.revenueKnot ⟨s, by omega⟩ := by
    simp only [M, hq s (by omega)]; exact hs
  have hMt : M (t + 1) = P.revenueKnot ⟨t + 1, by omega⟩ := by
    simp only [M, hq (t + 1) (by omega)]; exact ht
  rw [← hMs, ← hMt, eq_div_iff (sub_pos.mpr hqlt).ne']
  exact key

end FiniteValuePrior

/-! ### Several bidders with independent finite priors -/

section Bidders

variable {N : ℕ} {n : Fin N → ℕ} (P : ∀ i, FiniteValuePrior (n i))

/-- The product prior on profiles of listed-value indices. -/
noncomputable def productMass (θ : ∀ i, Fin (n i + 1)) : ℝ := ∏ i, (P i).mass (θ i)

/-- The product of the masses of the bidders other than `i`. -/
noncomputable def othersMass (i : Fin N) (θ : ∀ j, Fin (n j + 1)) : ℝ :=
  ∏ j ∈ univ.erase i, (P j).mass (θ j)

/-- The product prior is one bidder's mass times the others'. -/
theorem productMass_eq (i : Fin N) (θ : ∀ j, Fin (n j + 1)) :
    productMass P θ = (P i).mass (θ i) * othersMass P i θ :=
  (Finset.mul_prod_erase univ (fun j ↦ (P j).mass (θ j)) (mem_univ i)).symm

/-- The others' mass does not depend on bidder `i`'s own index. -/
theorem othersMass_update (i : Fin N) (θ : ∀ j, Fin (n j + 1)) (k : Fin (n i + 1)) :
    othersMass P i (Function.update θ i k) = othersMass P i θ :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product prior is nonnegative. -/
theorem productMass_nonneg (θ : ∀ j, Fin (n j + 1)) : 0 ≤ productMass P θ :=
  Finset.prod_nonneg fun j _ ↦ ((P j).mass_pos _).le

/-- The product prior has total mass one. -/
theorem sum_productMass : ∑ θ, productMass P θ = 1 := by
  have h := Finset.prod_univ_sum (fun i ↦ (univ : Finset (Fin (n i + 1)))) fun i k ↦ (P i).mass k
  rw [Fintype.piFinset_univ] at h
  unfold productMass
  rw [← h]
  simp [(P _).sum_mass]

/-- Changing bidder `i`'s index from `k` to `k'` matches the two fibers of profiles. -/
private theorem sum_filter_update (i : Fin N) (k k' : Fin (n i + 1))
    (h : (∀ j, Fin (n j + 1)) → ℝ) :
    ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k),
        othersMass P i θ * h (Function.update θ i k') =
      ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k'), othersMass P i θ * h θ := by
  refine Finset.sum_nbij' (fun θ ↦ Function.update θ i k') (fun θ ↦ Function.update θ i k)
    ?_ ?_ ?_ ?_ ?_
  · intro θ _
    simp
  · intro θ _
    simp
  · intro θ hθ
    rw [mem_filter] at hθ
    rw [Function.update_idem, ← hθ.2, Function.update_eq_self]
  · intro θ hθ
    rw [mem_filter] at hθ
    rw [Function.update_idem, ← hθ.2, Function.update_eq_self]
  · intro θ _
    rw [othersMass_update]

/-- Bidder `i`'s interim allocation at its own index `k`: the expected allocation over the
others' indices. -/
noncomputable def finiteInterimAlloc (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) (k : Fin (n i + 1)) : ℝ :=
  ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k), othersMass P i θ * (f θ).1 i

/-- Bidder `i`'s interim payment at its own index `k`. -/
noncomputable def finiteInterimPayment (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) (k : Fin (n i + 1)) : ℝ :=
  ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k), othersMass P i θ * (f θ).2 i

/-- Quasilinear private-value utility of bidder `i` with listed-value index `θi` from an
allocation and payment vector. -/
def bidderUtility (i : Fin N) (θi : Fin (n i + 1)) (o : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  (P i).value θi * o.1 i - o.2 i

/-- The interim utility of `RevelationPrinciple` for bidder `i` of index `k` reporting `k'` is
its mass times its expected utility from the interim allocation and payment of `k'`. -/
theorem interimUtility_update (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) (k k' : Fin (n i + 1)) :
    MechanismDesign.interimUtility (productMass P) (fun i θ ↦ bidderUtility P i (θ i)) i k
        (fun θ ↦ f (Function.update θ i k')) =
      (P i).mass k * ((P i).value k * finiteInterimAlloc P f i k' -
        finiteInterimPayment P f i k') := by
  unfold MechanismDesign.interimUtility
  have e : ∀ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k),
      productMass P θ * bidderUtility P i (θ i) (f (Function.update θ i k')) =
        (P i).mass k * ((P i).value k * (othersMass P i θ * (f (Function.update θ i k')).1 i) -
          othersMass P i θ * (f (Function.update θ i k')).2 i) := by
    intro θ hθ
    rw [mem_filter] at hθ
    rw [productMass_eq P i θ, hθ.2]
    unfold bidderUtility
    ring
  have h1 := sum_filter_update P i k k' (fun θ ↦ (f θ).1 i)
  have h2 := sum_filter_update P i k k' (fun θ ↦ (f θ).2 i)
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  rfl

/-- The truthful interim utility of bidder `i` at its own index `k` under the product prior,
unnormalized: the mass of `k` times the difference between `k`'s value times its interim
allocation and its interim payment, `mₖ (vₖ Qᵢ(k) - Tᵢ(k))`. -/
theorem interimUtility_eq (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    (i : Fin N) (k : Fin (n i + 1)) :
    MechanismDesign.interimUtility (productMass P) (fun i θ ↦ bidderUtility P i (θ i)) i k f =
      (P i).mass k * ((P i).value k * finiteInterimAlloc P f i k -
        finiteInterimPayment P f i k) := by
  rw [← interimUtility_update P f i k k]
  unfold MechanismDesign.interimUtility
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [mem_filter] at hθ
  rw [← hθ.2]
  simp only [Function.update_eq_self]

/-- **Bridge from Bayesian incentive compatibility.** Under the product prior, a Bayesian
incentive-compatible direct mechanism (`IsBayesIncentiveCompatible`) gives every bidder an
incentive-compatible interim allocation and payment rule. -/
theorem isIncentiveCompatible_of_isBayesIncentiveCompatible
    (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ)) {hp : ∀ θ, 0 ≤ productMass P θ}
    {hp1 : ∑ θ, productMass P θ = 1}
    (hf : MechanismDesign.IsBayesIncentiveCompatible (productMass P) hp hp1
      (fun i θ ↦ bidderUtility P i (θ i)) f) (i : Fin N) :
    (P i).IsIncentiveCompatible (finiteInterimAlloc P f i) (finiteInterimPayment P f i) := by
  intro k k'
  have h := hf i k k'
  rw [interimUtility_update, interimUtility_eq] at h
  exact le_of_mul_le_mul_left h ((P i).mass_pos k)

/-- Expected total of a profile-indexed quantity, by bidder and own index. -/
private theorem sum_productMass_mul_sum (y : (∀ j, Fin (n j + 1)) → Fin N → ℝ) :
    ∑ θ, productMass P θ * ∑ i, y θ i = ∑ i, ∑ k, (P i).mass k *
      ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k), othersMass P i θ * y θ i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise univ (fun θ : ∀ j, Fin (n j + 1) ↦ θ i)
    (fun θ ↦ productMass P θ * y θ i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [mem_filter] at hθ
  rw [productMass_eq P i θ, hθ.2]
  ring

/-- Expected revenue is the sum over bidders of mass-weighted interim payments. -/
theorem sum_productMass_mul_payment (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ)) :
    ∑ θ, productMass P θ * ∑ i, (f θ).2 i =
      ∑ i, ∑ k, (P i).mass k * finiteInterimPayment P f i k :=
  sum_productMass_mul_sum P fun θ i ↦ (f θ).2 i

/-- **Expected score-weighted allocation.** For scores `g i k`, the expected sum over bidders of
score times allocation equals the sum over bidders `i` and own indices `k` of the mass of `k` times
`g i k` times bidder `i`'s interim allocation at `k`. -/
theorem sum_productMass_mul_score (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    (g : ∀ i, Fin (n i + 1) → ℝ) :
    ∑ θ, productMass P θ * ∑ i, g i (θ i) * (f θ).1 i =
      ∑ i, ∑ k, (P i).mass k * g i k * finiteInterimAlloc P f i k := by
  rw [sum_productMass_mul_sum P fun θ i ↦ g i (θ i) * (f θ).1 i]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  unfold finiteInterimAlloc
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [mem_filter] at hθ
  simp only [hθ.2]
  ring

/-- **Multi-bidder ironed revenue bound.** Under independent finite priors, a Bayesian
incentive-compatible direct mechanism earns at most the expected ironed virtual surplus minus
the interim utilities of the lowest types. -/
theorem revenue_le_ironed (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    {hp : ∀ θ, 0 ≤ productMass P θ} {hp1 : ∑ θ, productMass P θ = 1}
    (hf : MechanismDesign.IsBayesIncentiveCompatible (productMass P) hp hp1
      (fun i θ ↦ bidderUtility P i (θ i)) f)
    {bar : ∀ i, Fin (n i + 1) → ℝ} (hbar : ∀ i, (P i).AreIronedVirtualValues (bar i)) :
    ∑ θ, productMass P θ * ∑ i, (f θ).2 i ≤
      ∑ θ, productMass P θ * ∑ i, bar i (θ i) * (f θ).1 i -
        ∑ i, ((P i).value 0 * finiteInterimAlloc P f i 0 - finiteInterimPayment P f i 0) := by
  rw [sum_productMass_mul_payment, sum_productMass_mul_score, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (isIncentiveCompatible_of_isBayesIncentiveCompatible P f hf i).sum_mass_mul_payment_le_ironed
      (hbar i)

/-- **Equality case.** If every bidder's adjacent downward interim constraints bind and its
interim allocation is constant across every knot where the least concave majorant lies strictly
above its revenue curve, expected revenue equals the expected ironed virtual surplus minus the
interim utilities of the lowest types. -/
theorem revenue_eq_ironed (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ))
    {bar : ∀ i, Fin (n i + 1) → ℝ} (hbar : ∀ i, (P i).AreIronedVirtualValues (bar i))
    (hbind : ∀ i (k : Fin (n i)),
      (P i).value k.succ * finiteInterimAlloc P f i k.succ - finiteInterimPayment P f i k.succ =
        (P i).value k.castSucc * finiteInterimAlloc P f i k.castSucc -
          finiteInterimPayment P f i k.castSucc +
          ((P i).value k.succ - (P i).value k.castSucc) * finiteInterimAlloc P f i k.castSucc)
    (hpool : ∀ i (k : Fin (n i)), (P i).revenueKnot k.succ.castSucc <
      (P i).ironingMajorant ((P i).tailQuantile k.succ.castSucc) →
        finiteInterimAlloc P f i k.castSucc = finiteInterimAlloc P f i k.succ) :
    ∑ θ, productMass P θ * ∑ i, (f θ).2 i =
      ∑ θ, productMass P θ * ∑ i, bar i (θ i) * (f θ).1 i -
        ∑ i, ((P i).value 0 * finiteInterimAlloc P f i 0 - finiteInterimPayment P f i 0) := by
  rw [sum_productMass_mul_payment, sum_productMass_mul_score, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    FiniteValuePrior.sum_mass_mul_payment_eq_ironed (hbar i) (hbind i) (hpool i)

end Bidders

/-! ### The ironed auction -/

section Auction

open SingleItemOptimalAuction

variable {N : ℕ} {n : Fin N → ℕ} (P : ∀ i, FiniteValuePrior (n i))
  (bar : ∀ i, Fin (n i + 1) → ℝ)

/-- The allocation of the score auction at a profile of listed-value indices: the score winner
(`SingleItemOptimalAuction.scoreWinAlloc`) of the scores `j ↦ bar j (θ j)`. The highest positive
score wins, ties go to the lowest bidder index, and the item is withheld when no score is
positive. -/
noncomputable def finiteScoreAlloc (θ : ∀ j, Fin (n j + 1)) (i : Fin N) : ℝ :=
  scoreWinAlloc (fun j ↦ bar j (θ j)) i

variable {bar}

/-- The score auction's allocations are nonnegative. -/
theorem finiteScoreAlloc_nonneg (θ : ∀ j, Fin (n j + 1)) (i : Fin N) :
    0 ≤ finiteScoreAlloc bar θ i :=
  (scoreWinAlloc_mem_Icc _ _).1

/-- **Feasibility.** The score auction allocates at most one item. -/
theorem finiteScoreAlloc_mem_feasibleSet (θ : ∀ j, Fin (n j + 1)) :
    finiteScoreAlloc bar θ ∈ feasibleSet (Fin N) :=
  scoreWinAlloc_mem_feasibleSet _

/-- Changing bidder `i`'s own index changes only its own score. -/
private theorem scores_update_index (θ : ∀ j, Fin (n j + 1)) (i : Fin N) (k : Fin (n i + 1)) :
    (fun j ↦ bar j (Function.update θ i k j)) =
      Function.update (fun j ↦ bar j (θ j)) i (bar i k) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

/-- **Monotonicity.** With nondecreasing scores, each bidder's allocation is nondecreasing in its
own index. -/
theorem monotone_finiteScoreAlloc_update (hmono : ∀ i, Monotone (bar i))
    (θ : ∀ j, Fin (n j + 1)) (i : Fin N) :
    Monotone fun k ↦ finiteScoreAlloc bar (Function.update θ i k) i := by
  intro k k' hkk
  simp only [finiteScoreAlloc]
  rw [scores_update_index, scores_update_index]
  exact scoreWinAlloc_update_mono _ i (hmono i hkk)

/-- **Pooling.** Two own indices with the same score get the same allocation. -/
theorem finiteScoreAlloc_update_eq_of_eq {θ : ∀ j, Fin (n j + 1)} {i : Fin N}
    {k k' : Fin (n i + 1)} (h : bar i k = bar i k') :
    finiteScoreAlloc bar (Function.update θ i k) i =
      finiteScoreAlloc bar (Function.update θ i k') i := by
  simp only [finiteScoreAlloc]
  rw [scores_update_index, scores_update_index, h]

variable (bar)

/-- Myerson payments of the score auction: bidder `i` pays its reported value times its own
allocation, minus the information rents `∑_{l < θᵢ} (v_{l+1} - v_l) xᵢ(l, θ₋ᵢ)` over its lower
value indices. Every bidder is charged, winner or not. With nondecreasing scores a bidder that does
not win pays zero; for nonmonotone scores a bidder that does not win can be paid, even on a
profile with no winner. -/
noncomputable def finiteScorePayment (θ : ∀ j, Fin (n j + 1)) (i : Fin N) : ℝ :=
  (P i).value (θ i) * finiteScoreAlloc bar θ i -
    ∑ l ∈ univ.filter (fun l : Fin (n i) ↦ l.castSucc < θ i),
      ((P i).value l.succ - (P i).value l.castSucc) *
        finiteScoreAlloc bar (Function.update θ i l.castSucc) i

/-- The score auction as a direct mechanism. -/
noncomputable def finiteScoreMechanism (θ : ∀ j, Fin (n j + 1)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (finiteScoreAlloc bar θ, finiteScorePayment P bar θ)

variable {P bar}

/-- A bidder's truthful utility in the score auction is its information rent. -/
theorem bidderUtility_finiteScoreMechanism (θ : ∀ j, Fin (n j + 1)) (i : Fin N) :
    bidderUtility P i (θ i) (finiteScoreMechanism P bar θ) =
      ∑ l ∈ univ.filter (fun l : Fin (n i) ↦ l.castSucc < θ i),
        ((P i).value l.succ - (P i).value l.castSucc) *
          finiteScoreAlloc bar (Function.update θ i l.castSucc) i := by
  simp only [bidderUtility, finiteScoreMechanism, finiteScorePayment]
  ring

/-- Adjacent information rents differ by the value gap times the lower index's allocation. -/
theorem bidderUtility_finiteScoreMechanism_succ (θ : ∀ j, Fin (n j + 1)) (i : Fin N)
    (m : Fin (n i)) :
    bidderUtility P i m.succ (finiteScoreMechanism P bar (Function.update θ i m.succ)) =
      bidderUtility P i m.castSucc (finiteScoreMechanism P bar (Function.update θ i m.castSucc)) +
        ((P i).value m.succ - (P i).value m.castSucc) *
          finiteScoreAlloc bar (Function.update θ i m.castSucc) i := by
  have e1 := bidderUtility_finiteScoreMechanism (P := P) (bar := bar) (Function.update θ i m.succ) i
  have e0 := bidderUtility_finiteScoreMechanism (P := P) (bar := bar)
    (Function.update θ i m.castSucc) i
  simp only [Function.update_self, Function.update_idem] at e1 e0
  rw [e1, e0]
  have hset : univ.filter (fun l : Fin (n i) ↦ l.castSucc < m.succ) =
      insert m (univ.filter (fun l : Fin (n i) ↦ l.castSucc < m.castSucc)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hnot : m ∉ univ.filter (fun l : Fin (n i) ↦ l.castSucc < m.castSucc) := by simp
  rw [hset, Finset.sum_insert hnot]
  ring

/-- **The score auction is dominant-strategy incentive compatible** for nondecreasing scores. -/
theorem finiteScoreMechanism_isDominantStrategyIncentiveCompatible (hmono : ∀ i, Monotone (bar i)) :
    MechanismDesign.IsDominantStrategyIncentiveCompatible (Θ := fun j ↦ Fin (n j + 1))
      (bidderUtility P) (finiteScoreMechanism P bar) := by
  intro i θ θi'
  have hIC := (P i).isIncentiveCompatible_of_monotone_of_binding
    (x := fun k ↦ finiteScoreAlloc bar (Function.update θ i k) i)
    (p := fun k ↦ finiteScorePayment P bar (Function.update θ i k) i)
    (monotone_finiteScoreAlloc_update hmono θ i) (fun m ↦ by
      have := bidderUtility_finiteScoreMechanism_succ (P := P) (bar := bar) θ i m
      simp only [bidderUtility, finiteScoreMechanism] at this
      linarith) (θ i) θi'
  simp only [Function.update_eq_self] at hIC
  simpa [bidderUtility, finiteScoreMechanism] using hIC

/-- **Individual rationality.** Every bidder gets a nonnegative utility in the score auction. -/
theorem bidderUtility_finiteScoreMechanism_nonneg (θ : ∀ j, Fin (n j + 1)) (i : Fin N) :
    0 ≤ bidderUtility P i (θ i) (finiteScoreMechanism P bar θ) := by
  rw [bidderUtility_finiteScoreMechanism]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg
    (sub_nonneg.mpr ((P i).strictMono_value (Fin.castSucc_lt_succ (i := l))).le)
    (finiteScoreAlloc_nonneg _ _)

/-- **Zero utility at the lowest value index.** A bidder whose own value index is `0` gets
utility zero. -/
theorem bidderUtility_finiteScoreMechanism_zero (θ : ∀ j, Fin (n j + 1)) (i : Fin N)
    (h0 : θ i = 0) : bidderUtility P i (θ i) (finiteScoreMechanism P bar θ) = 0 := by
  rw [bidderUtility_finiteScoreMechanism, h0]
  exact Finset.sum_eq_zero fun l hl ↦ absurd (mem_filter.mp hl).2 (Fin.not_lt_zero _)

/-- The score auction's interim utilities at adjacent value indices of a bidder differ by the
value gap times the lower interim allocation. -/
theorem finiteScoreMechanism_interim_binding (i : Fin N) (m : Fin (n i)) :
    (P i).value m.succ * finiteInterimAlloc P (finiteScoreMechanism P bar) i m.succ -
        finiteInterimPayment P (finiteScoreMechanism P bar) i m.succ =
      (P i).value m.castSucc * finiteInterimAlloc P (finiteScoreMechanism P bar) i m.castSucc -
          finiteInterimPayment P (finiteScoreMechanism P bar) i m.castSucc +
        ((P i).value m.succ - (P i).value m.castSucc) *
          finiteInterimAlloc P (finiteScoreMechanism P bar) i m.castSucc := by
  have hU : ∀ k : Fin (n i + 1),
      (P i).value k * finiteInterimAlloc P (finiteScoreMechanism P bar) i k -
        finiteInterimPayment P (finiteScoreMechanism P bar) i k =
      ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = k), othersMass P i θ *
        bidderUtility P i (θ i) (finiteScoreMechanism P bar θ) := by
    intro k
    unfold finiteInterimAlloc finiteInterimPayment
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    rw [mem_filter] at hθ
    simp only [bidderUtility, hθ.2]
    ring
  rw [hU, hU, ← sum_filter_update P i m.castSucc m.succ, finiteInterimAlloc, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [mem_filter] at hθ
  have h := bidderUtility_finiteScoreMechanism_succ (P := P) (bar := bar) θ i m
  rw [← hθ.2, Function.update_eq_self] at h
  simp only [Function.update_self] at h ⊢
  rw [h, hθ.2]
  simp only [finiteScoreMechanism]
  ring

/-- Any two value indices of a bidder with equal scores, adjacent or not, have equal interim
allocations. -/
theorem finiteInterimAlloc_finiteScoreMechanism_eq (i : Fin N) {k k' : Fin (n i + 1)}
    (h : bar i k = bar i k') :
    finiteInterimAlloc P (finiteScoreMechanism P bar) i k =
      finiteInterimAlloc P (finiteScoreMechanism P bar) i k' := by
  have e : ∀ k₀ : Fin (n i + 1), finiteInterimAlloc P (finiteScoreMechanism P bar) i k₀ =
      ∑ θ ∈ univ.filter (fun θ : ∀ j, Fin (n j + 1) ↦ θ i = 0),
        othersMass P i θ * finiteScoreAlloc bar (Function.update θ i k₀) i := by
    intro k₀
    unfold finiteInterimAlloc
    rw [← sum_filter_update P i 0 k₀ (fun θ ↦ (finiteScoreMechanism P bar θ).1 i)]
    rfl
  rw [e, e]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [finiteScoreAlloc_update_eq_of_eq h]

end Auction

/-! ### Optimality of the ironed auction -/

section Optimal

open SingleItemOptimalAuction

variable {N : ℕ} {n : Fin N → ℕ} (P : ∀ i, FiniteValuePrior (n i))

/-- The ironed auction: the score auction with the ironed virtual values as scores. -/
noncomputable def ironedAuction : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ) :=
  finiteScoreMechanism P fun i ↦ (P i).ironedSlope

/-- **The ironed auction is dominant-strategy incentive compatible.** -/
theorem ironedAuction_isDominantStrategyIncentiveCompatible :
    MechanismDesign.IsDominantStrategyIncentiveCompatible (Θ := fun j ↦ Fin (n j + 1))
      (bidderUtility P) (ironedAuction P) :=
  finiteScoreMechanism_isDominantStrategyIncentiveCompatible fun i ↦
    (P i).areIronedVirtualValues_ironedSlope.monotone

/-- **Revenue of the ironed auction.** It equals the expected ironed virtual surplus of its
allocation. -/
theorem revenue_ironedAuction :
    ∑ θ, productMass P θ * ∑ i, (ironedAuction P θ).2 i =
      ∑ θ, productMass P θ * ∑ i, (P i).ironedSlope (θ i) * (ironedAuction P θ).1 i := by
  rw [revenue_eq_ironed P (ironedAuction P) (fun i ↦ (P i).areIronedVirtualValues_ironedSlope)
    (fun i m ↦ finiteScoreMechanism_interim_binding i m)
    (fun i m hgap ↦ finiteInterimAlloc_finiteScoreMechanism_eq i
      ((P i).ironedSlope_eq_of_gap m hgap))]
  have h0 : ∀ i, (P i).value 0 * finiteInterimAlloc P (ironedAuction P) i 0 -
      finiteInterimPayment P (ironedAuction P) i 0 = 0 := by
    intro i
    unfold finiteInterimAlloc finiteInterimPayment
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    rw [mem_filter] at hθ
    have := bidderUtility_finiteScoreMechanism_zero (P := P) (bar := fun i ↦ (P i).ironedSlope) θ i
      hθ.2
    rw [hθ.2] at this
    simp only [bidderUtility, ironedAuction] at this ⊢
    linear_combination othersMass P i θ * this
  simp [h0]

/-- **Optimality of the ironed auction** (Myerson 1981, §6, finite independent priors). Every
Bayesian incentive-compatible direct mechanism whose allocations are nonnegative and sum to at
most one, and whose lowest types have nonnegative interim utility, earns at most the expected
revenue of the ironed auction. -/
theorem revenue_le_revenue_ironedAuction
    (f : (∀ j, Fin (n j + 1)) → (Fin N → ℝ) × (Fin N → ℝ)) {hp : ∀ θ, 0 ≤ productMass P θ}
    {hp1 : ∑ θ, productMass P θ = 1}
    (hf : MechanismDesign.IsBayesIncentiveCompatible (productMass P) hp hp1
      (fun i θ ↦ bidderUtility P i (θ i)) f)
    (hfeas0 : ∀ θ i, 0 ≤ (f θ).1 i) (hfeas1 : ∀ θ, ∑ i, (f θ).1 i ≤ 1)
    (hIR : ∀ i, 0 ≤ MechanismDesign.interimUtility (productMass P)
      (fun i θ ↦ bidderUtility P i (θ i)) i 0 f) :
    ∑ θ, productMass P θ * ∑ i, (f θ).2 i ≤
      ∑ θ, productMass P θ * ∑ i, (ironedAuction P θ).2 i := by
  have hbound := revenue_le_ironed P f hf (fun i ↦ (P i).areIronedVirtualValues_ironedSlope)
  have hU : 0 ≤ ∑ i, ((P i).value 0 * finiteInterimAlloc P f i 0 -
      finiteInterimPayment P f i 0) := Finset.sum_nonneg fun i _ ↦ by
    have := hIR i
    rw [interimUtility_eq] at this
    exact nonneg_of_mul_nonneg_right this ((P i).mass_pos 0)
  have hpt : ∑ θ, productMass P θ * ∑ i, (P i).ironedSlope (θ i) * (f θ).1 i ≤
      ∑ θ, productMass P θ * ∑ i, (P i).ironedSlope (θ i) * (ironedAuction P θ).1 i :=
    Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
      (sum_mul_le_sum_mul_scoreWinAlloc (fun j ↦ (P j).ironedSlope (θ j)) (f θ).1
        ⟨hfeas0 θ, hfeas1 θ⟩) (productMass_nonneg P θ)
  rw [revenue_ironedAuction]
  linarith

end Optimal

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
