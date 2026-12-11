/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PolyhedralInvariant
public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Personalized sequential posted prices for one item

A seller with one item fixes an order of the bidders `Fin n` and a personal price `p i` for
each bidder `i`. The item is offered to the bidders in that order; a bidder whose bid is at
least its own price accepts (ties accept), and the first bidder in the order who accepts gets
the item and pays its price. Nobody else gets anything or pays anything, and if nobody
accepts the item stays unsold. This is the sequential posted-pricing mechanism of Jin, Lu, Tang
and Xiao (§2.2), with ties accepted as there, and with all real prices allowed rather than only
nonnegative ones.

The order is a permutation `σ : Equiv.Perm (Fin n)`: `σ k` is the bidder who receives the
`k`-th offer, and bidder `i` is offered at position `σ.symm i`. Prices are indexed by bidders.
Jin et al. write the order the other way round, with their `σ` sending each buyer to its
position (they post `p_{σ⁻¹(i)}` to the `i`-th coming buyer), so their `SPM(σ, p)` is
`sequentialPostedPrice σ.symm p`; the two readings agree only for involutive orders.

The mechanism `sequentialPostedPrice σ p` is a `QuasilinearMechanism` whose feasible set is the
solid simplex `MathlibExt.Analysis.ODE.solidSimplex (Fin n)`, the nonnegative allocations of
total at most one: fractional allocations of one divisible item, or the winning probabilities of
a lottery over who gets one item. The mechanism uses only the deterministic points of that set,
a unit vector after a sale and the zero vector otherwise.

## Main results

* `SingleItemPricing.sequentialPostedPrice_isDSIC` and
  `SingleItemPricing.sequentialPostedPrice_isIndividuallyRational`: truthful bidding is a
  dominant strategy and gives nonnegative utility, for every order and all real prices.
* `SingleItemPricing.sequentialPostedPrice_isNormalized` and
  `SingleItemPricing.sequentialPostedPrice_pay_nonneg`: with nonnegative prices a bid of `0`
  pays `0` and no payment is negative. Allowing negative prices can invalidate these guarantees.
* `SingleItemPricing.sum_alloc_sequentialPostedPrice`: the item is sold exactly when some
  bidder bids at least its own price, whatever the order.
* `SingleItemPricing.sum_pay_sequentialPostedPrice_const` and
  `SingleItemPricing.sum_alloc_sequentialPostedPrice_const`: with the same price `p` for
  every bidder, for every order, the total payment is `p` if some bid is at least `p` and `0`
  otherwise, and the item is sold exactly in the first case. This is the anonymous posted
  price of Alaei, Hartline, Niazadeh, Pountourakis and Yuan (§2), equality for every bid
  profile.
* `SingleItemPricing.sequentialPostedPrice_alloc_mem`: the allocation is feasible at every
  bid profile, negative bids included.
* `SingleItemPricing.isFirstAcceptor_iff_perm`,
  `SingleItemPricing.sequentialPostedPrice_alloc_perm` and
  `SingleItemPricing.sequentialPostedPrice_pay_perm`: an arbitrary order is the identity
  order applied to the permuted bidders, with permuted prices and bids.

## References

* Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
  *SIAM Journal on Computing* 49(5) (2020), 927–958, doi:10.1137/19M126178X; §2.2 of the
  author version, arXiv:1804.00480v2 (2020): the sequential posted-pricing mechanism.
* S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, "Optimal auctions vs.
  anonymous pricing", *Games and Economic Behavior* 118 (2019), 494–510, §2: anonymous
  pricing.
-/

@[expose] public section

open Finset

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open MathlibExt.Analysis.ODE (solidSimplex)

/-- The zero allocation, the item unsold, lies in the solid simplex. -/
theorem _root_.MathlibExt.Analysis.ODE.zero_mem_solidSimplex (ι : Type*) [Fintype ι] :
    (0 : ι → ℝ) ∈ solidSimplex ι :=
  ⟨fun _ => le_rfl, by simp⟩

/-- Every unit vector, the item given to one bidder, lies in the solid simplex. -/
theorem _root_.MathlibExt.GameTheory.MechanismDesign.unitVectors_subset_solidSimplex
    (ι : Type*) [Fintype ι] [DecidableEq ι] : unitVectors ι ⊆ solidSimplex ι := by
  rintro _ ⟨i, rfl⟩
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · simp

variable {n : ℕ}

/-- **First acceptor.** Bidder `i` is the first bidder in the order `σ` to accept its price:
its bid is at least its price `p i`, and every bidder `j` offered earlier (at a position
`σ.symm j < σ.symm i`) bids strictly less than its own price `p j`. -/
def IsFirstAcceptor (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ) (i : Fin n) : Prop :=
  p i ≤ b i ∧ ∀ j, σ.symm j < σ.symm i → b j < p j

/-- There is at most one first acceptor. -/
theorem IsFirstAcceptor.unique {σ : Equiv.Perm (Fin n)} {p b : Fin n → ℝ} {i j : Fin n}
    (hi : IsFirstAcceptor σ p b i) (hj : IsFirstAcceptor σ p b j) : i = j := by
  by_contra hne
  have hpos : σ.symm i ≠ σ.symm j := fun h => hne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hpos with h | h
  · exact absurd hi.1 (not_le_of_gt (hj.2 i h))
  · exact absurd hj.1 (not_le_of_gt (hi.2 j h))

/-- A first acceptor exists exactly when some bidder bids at least its own price, whatever
the order. -/
theorem exists_isFirstAcceptor_iff (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ) :
    (∃ i, IsFirstAcceptor σ p b i) ↔ ∃ i, p i ≤ b i := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.1⟩
  · rintro ⟨i, hi⟩
    let S := univ.filter fun k : Fin n => p (σ k) ≤ b (σ k)
    have hS : S.Nonempty := ⟨σ.symm i, by simpa [S] using hi⟩
    have hmem := mem_filter.mp (S.min'_mem hS)
    refine ⟨σ (S.min' hS), hmem.2, fun j hj => ?_⟩
    rw [Equiv.symm_apply_apply] at hj
    by_contra hle
    have hjS : σ.symm j ∈ S := by simpa [S] using not_lt.mp hle
    exact absurd (S.min'_le _ hjS) (not_le_of_gt hj)

/-- A sum over the bidders of a term that only the first acceptor contributes is that
bidder's term. -/
theorem sum_ite_isFirstAcceptor {σ : Equiv.Perm (Fin n)} {p b : Fin n → ℝ} {i : Fin n}
    [DecidablePred (IsFirstAcceptor σ p b)] (hi : IsFirstAcceptor σ p b i) (c : Fin n → ℝ) :
    ∑ j, (if IsFirstAcceptor σ p b j then c j else 0) = c i := by
  rw [sum_eq_single i (fun j _ hji => ite_eq_right fun hj => absurd (hj.unique hi) hji)
    (fun h => absurd (mem_univ i) h), ite_eq_left hi]

/-- With no first acceptor, a sum over the bidders of a term that only the first acceptor
contributes is `0`. -/
theorem sum_ite_isFirstAcceptor_of_forall_not {σ : Equiv.Perm (Fin n)} {p b : Fin n → ℝ}
    [DecidablePred (IsFirstAcceptor σ p b)] (h : ∀ i, ¬ IsFirstAcceptor σ p b i)
    (c : Fin n → ℝ) : ∑ j, (if IsFirstAcceptor σ p b j then c j else 0) = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (h j)

/-- **Bidder `i`'s own bid in the first-acceptor test.** Bidder `i` is the first acceptor
at `Function.update b i z` iff `z ≥ p i` and every bidder offered before `i` bids below its
price at `b`; the earlier bidders' test does not involve the entry `b i`. -/
theorem isFirstAcceptor_update_self_iff (σ : Equiv.Perm (Fin n))
    (p b : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    IsFirstAcceptor σ p (Function.update b i z) i ↔
      p i ≤ z ∧ ∀ j, σ.symm j < σ.symm i → b j < p j := by
  unfold IsFirstAcceptor
  rw [Function.update_self]
  refine and_congr Iff.rfl (forall_congr' fun j => imp_congr_right fun hj => ?_)
  have hji : j ≠ i := fun h => (lt_irrefl _) (h ▸ hj)
  rw [Function.update_of_ne hji]

/-- **Arbitrary orders are permuted bidders.** Bidder `i` is the first acceptor in the order
`σ` iff, after renaming the bidders by positions (`b ∘ σ`, `p ∘ σ`), position `σ.symm i` is
the first acceptor in the identity order. -/
theorem isFirstAcceptor_iff_perm (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ) (i : Fin n) :
    IsFirstAcceptor σ p b i ↔ IsFirstAcceptor 1 (p ∘ σ) (b ∘ σ) (σ.symm i) := by
  unfold IsFirstAcceptor
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.Perm.one_def,
    Equiv.refl_symm, Equiv.refl_apply]
  refine and_congr Iff.rfl ⟨fun h k hk => ?_, fun h j hj => ?_⟩
  · exact h (σ k) (by rwa [Equiv.symm_apply_apply])
  · simpa using h (σ.symm j) hj

/-- **The identity order.** In the order `1`, bidder `i` is offered `i`-th, so it is the first
acceptor iff it accepts and every bidder `j < i` bids below its price. -/
theorem isFirstAcceptor_one_iff (p b : Fin n → ℝ) (i : Fin n) :
    IsFirstAcceptor 1 p b i ↔ p i ≤ b i ∧ ∀ j, j < i → b j < p j := by
  simp only [IsFirstAcceptor, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]

/-- Giving `1` to the first acceptor and `0` to everyone else is an allocation in the solid
simplex. -/
theorem ite_isFirstAcceptor_mem (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ)
    [DecidablePred (IsFirstAcceptor σ p b)] :
    (fun i => if IsFirstAcceptor σ p b i then (1 : ℝ) else 0) ∈ solidSimplex (Fin n) := by
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · by_cases h : ∃ i, IsFirstAcceptor σ p b i
    · obtain ⟨i, hi⟩ := h
      rw [sum_ite_isFirstAcceptor hi]
    · rw [sum_ite_isFirstAcceptor_of_forall_not (not_exists.mp h)]
      norm_num

/-- **Sequential posted-price mechanism.** Offer the item to the bidders `Fin n` in the order
`σ` (`σ k` is offered `k`-th) at the personal prices `p`; the first bidder `i` with
`p i ≤ b i` gets the item and pays `p i`, everyone else gets nothing and pays nothing. Its
allocations lie in the solid simplex at every bid profile. -/
noncomputable def sequentialPostedPrice (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    QuasilinearMechanism (Fin n) (solidSimplex (Fin n)) where
  alloc b i := by
    classical
    exact if IsFirstAcceptor σ p b i then 1 else 0
  pay b i := by
    classical
    exact if IsFirstAcceptor σ p b i then p i else 0
  alloc_mem b _ := by
    classical
    exact ite_isFirstAcceptor_mem σ p b

section Rules

variable (σ : Equiv.Perm (Fin n)) (p b : Fin n → ℝ) (i : Fin n)

open Classical in
/-- The allocation of `sequentialPostedPrice σ p`: `1` to the first acceptor, `0`
otherwise. -/
theorem sequentialPostedPrice_alloc :
    (sequentialPostedPrice σ p).alloc b i = if IsFirstAcceptor σ p b i then 1 else 0 := by
  simp only [sequentialPostedPrice]

open Classical in
/-- The payment of `sequentialPostedPrice σ p`: `p i` from the first acceptor `i`, `0` from
everyone else. -/
theorem sequentialPostedPrice_pay :
    (sequentialPostedPrice σ p).pay b i = if IsFirstAcceptor σ p b i then p i else 0 := by
  simp only [sequentialPostedPrice]

/-- The first acceptor gets the item. -/
theorem sequentialPostedPrice_alloc_of_isFirstAcceptor {σ : Equiv.Perm (Fin n)}
    {p b : Fin n → ℝ} {i : Fin n} (h : IsFirstAcceptor σ p b i) :
    (sequentialPostedPrice σ p).alloc b i = 1 := by
  classical
  rw [sequentialPostedPrice_alloc, ite_eq_left h]

/-- A bidder who is not the first acceptor gets nothing. -/
theorem sequentialPostedPrice_alloc_of_not_isFirstAcceptor {σ : Equiv.Perm (Fin n)}
    {p b : Fin n → ℝ} {i : Fin n} (h : ¬ IsFirstAcceptor σ p b i) :
    (sequentialPostedPrice σ p).alloc b i = 0 := by
  classical
  rw [sequentialPostedPrice_alloc, ite_eq_right h]

/-- The first acceptor pays its own price. -/
theorem sequentialPostedPrice_pay_of_isFirstAcceptor {σ : Equiv.Perm (Fin n)}
    {p b : Fin n → ℝ} {i : Fin n} (h : IsFirstAcceptor σ p b i) :
    (sequentialPostedPrice σ p).pay b i = p i := by
  classical
  rw [sequentialPostedPrice_pay, ite_eq_left h]

/-- A bidder who is not the first acceptor pays nothing. -/
theorem sequentialPostedPrice_pay_of_not_isFirstAcceptor {σ : Equiv.Perm (Fin n)}
    {p b : Fin n → ℝ} {i : Fin n} (h : ¬ IsFirstAcceptor σ p b i) :
    (sequentialPostedPrice σ p).pay b i = 0 := by
  classical
  rw [sequentialPostedPrice_pay, ite_eq_right h]

/-- **Feasibility at every bid profile**, negative bids included: the allocation lies in the
solid simplex. -/
theorem sequentialPostedPrice_alloc_mem :
    (sequentialPostedPrice σ p).alloc b ∈ solidSimplex (Fin n) := by
  classical
  exact ite_isFirstAcceptor_mem σ p b

/-- Each payment is the price times the allocation. -/
theorem sequentialPostedPrice_pay_eq_mul :
    (sequentialPostedPrice σ p).pay b i = p i * (sequentialPostedPrice σ p).alloc b i := by
  classical
  rw [sequentialPostedPrice_pay, sequentialPostedPrice_alloc]
  split_ifs <;> ring

open Classical in
/-- **Utility.** Bidder `i` with value `v` gets `v - p i` if it is the first acceptor and `0`
otherwise. -/
theorem sequentialPostedPrice_utility (v : ℝ) :
    (sequentialPostedPrice σ p).utility i v b =
      if IsFirstAcceptor σ p b i then v - p i else 0 := by
  classical
  unfold QuasilinearMechanism.utility
  rw [sequentialPostedPrice_alloc, sequentialPostedPrice_pay]
  split_ifs <;> ring

/-- **Arbitrary orders are permuted bidders: allocation.** The allocation of bidder `i` in
the order `σ` is the allocation of position `σ.symm i` in the identity order with permuted
prices `p ∘ σ` and bids `b ∘ σ`. -/
theorem sequentialPostedPrice_alloc_perm :
    (sequentialPostedPrice σ p).alloc b i =
      (sequentialPostedPrice 1 (p ∘ σ)).alloc (b ∘ σ) (σ.symm i) := by
  classical
  rw [sequentialPostedPrice_alloc, sequentialPostedPrice_alloc,
    if_congr (isFirstAcceptor_iff_perm σ p b i) rfl rfl]

/-- **Arbitrary orders are permuted bidders: payment.** The payment of bidder `i` in the
order `σ` is the payment of position `σ.symm i` in the identity order with permuted prices
`p ∘ σ` and bids `b ∘ σ`. -/
theorem sequentialPostedPrice_pay_perm :
    (sequentialPostedPrice σ p).pay b i =
      (sequentialPostedPrice 1 (p ∘ σ)).pay (b ∘ σ) (σ.symm i) := by
  classical
  rw [sequentialPostedPrice_pay, sequentialPostedPrice_pay,
    if_congr (isFirstAcceptor_iff_perm σ p b i) rfl rfl]
  simp

end Rules

section Incentives

variable (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)

/-- **Sequential posted prices are DSIC**, for every order and all real prices: a bidder
offered after an acceptor gets `0` whatever it bids, and otherwise it faces a take-it-or-
leave-it price, where bidding its value takes the item exactly when that gives utility
`v - p i ≥ 0`. -/
theorem sequentialPostedPrice_isDSIC : (sequentialPostedPrice σ p).IsDSIC := by
  classical
  intro i v b' b _ _ _
  rw [sequentialPostedPrice_utility, sequentialPostedPrice_utility,
    if_congr (isFirstAcceptor_update_self_iff σ p b i b') rfl rfl,
    if_congr (isFirstAcceptor_update_self_iff σ p b i v) rfl rfl]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have : v < p i := lt_of_not_ge fun hv => h2 ⟨hv, h1.2⟩
    linarith
  · linarith [h2.1]
  · exact le_rfl

/-- **Sequential posted prices are individually rational**, for every order and all real
prices: a truthful bidder who gets the item has `p i ≤ v`, so its utility `v - p i` is
nonnegative. -/
theorem sequentialPostedPrice_isIndividuallyRational :
    (sequentialPostedPrice σ p).IsIndividuallyRational := by
  classical
  intro i v b _ _
  rw [sequentialPostedPrice_utility]
  split_ifs with h
  · have := h.1
    rw [Function.update_self] at this
    linarith
  · exact le_rfl

/-- **No payment is negative** when every price is nonnegative. -/
theorem sequentialPostedPrice_pay_nonneg (hp : ∀ i, 0 ≤ p i) (b : Fin n → ℝ) (i : Fin n) :
    0 ≤ (sequentialPostedPrice σ p).pay b i := by
  classical
  rw [sequentialPostedPrice_pay]
  split_ifs
  · exact hp i
  · exact le_rfl

/-- **Sequential posted prices with nonnegative prices are normalized:** a bid of `0` either
loses or wins at price `0`, so it pays `0`. -/
theorem sequentialPostedPrice_isNormalized (hp : ∀ i, 0 ≤ p i) :
    (sequentialPostedPrice σ p).IsNormalized := by
  classical
  intro i b _
  rw [sequentialPostedPrice_pay]
  split_ifs with h
  · have := h.1
    rw [Function.update_self] at this
    exact le_antisymm this (hp i)
  · rfl

end Incentives

section Revenue

variable (σ : Equiv.Perm (Fin n))

/-- **Sale decision.** For every order and all prices, the total allocation is `1` if some
bidder bids at least its own price and `0` otherwise. -/
theorem sum_alloc_sequentialPostedPrice (p b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ p).alloc b i = if ∃ i, p i ≤ b i then 1 else 0 := by
  classical
  simp only [sequentialPostedPrice_alloc]
  by_cases h : ∃ i, IsFirstAcceptor σ p b i
  · obtain ⟨i, hi⟩ := h
    rw [sum_ite_isFirstAcceptor hi, ite_eq_left ⟨i, hi.1⟩]
  · rw [sum_ite_isFirstAcceptor_of_forall_not (not_exists.mp h),
      ite_eq_right ((exists_isFirstAcceptor_iff σ p b).not.mp h)]

/-- **Revenue of a sale.** If bidder `i` is the first acceptor, the total payment is its
price `p i`. -/
theorem sum_pay_sequentialPostedPrice_of_isFirstAcceptor {p b : Fin n → ℝ} {i : Fin n}
    (hi : IsFirstAcceptor σ p b i) : ∑ j, (sequentialPostedPrice σ p).pay b j = p i := by
  classical
  simp only [sequentialPostedPrice_pay]
  exact sum_ite_isFirstAcceptor hi p

/-- **No sale, no revenue.** If every bid is below its bidder's price, the total payment
is `0`. -/
theorem sum_pay_sequentialPostedPrice_of_forall_lt {p b : Fin n → ℝ}
    (h : ∀ i, b i < p i) : ∑ j, (sequentialPostedPrice σ p).pay b j = 0 := by
  classical
  simp only [sequentialPostedPrice_pay]
  refine sum_ite_isFirstAcceptor_of_forall_not (fun i hi => ?_) p
  exact absurd hi.1 (not_le_of_gt (h i))

/-- **A common price is an anonymous posted price: sale decision.** With the price `p`
offered to every bidder, in every order, the item is sold (total allocation `1`) iff some
bid is at least `p`, and otherwise the total allocation is `0`. -/
theorem sum_alloc_sequentialPostedPrice_const (p : ℝ) (b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ fun _ => p).alloc b i = if ∃ i, p ≤ b i then 1 else 0 :=
  sum_alloc_sequentialPostedPrice σ (fun _ => p) b

/-- **A common price is an anonymous posted price: revenue.** With the price `p` offered to
every bidder, in every order, the total payment is `p` if some bid is at least `p` (ties
accept) and `0` otherwise. -/
theorem sum_pay_sequentialPostedPrice_const (p : ℝ) (b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ fun _ => p).pay b i = if ∃ i, p ≤ b i then p else 0 := by
  classical
  by_cases h : ∃ i, p ≤ b i
  · obtain ⟨i, hi⟩ := (exists_isFirstAcceptor_iff σ (fun _ => p) b).mpr h
    rw [sum_pay_sequentialPostedPrice_of_isFirstAcceptor σ hi, ite_eq_left h]
  · rw [ite_eq_right h]
    exact sum_pay_sequentialPostedPrice_of_forall_lt σ fun i => not_le.mp (not_exists.mp h i)

/-- **With a common price the order does not change the revenue:** any two orders `σ` and
`τ` collect the same total payment at every bid profile. -/
theorem sum_pay_sequentialPostedPrice_const_order (τ : Equiv.Perm (Fin n)) (p : ℝ)
    (b : Fin n → ℝ) :
    ∑ i, (sequentialPostedPrice σ fun _ => p).pay b i =
      ∑ i, (sequentialPostedPrice τ fun _ => p).pay b i := by
  rw [sum_pay_sequentialPostedPrice_const, sum_pay_sequentialPostedPrice_const]

end Revenue

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
