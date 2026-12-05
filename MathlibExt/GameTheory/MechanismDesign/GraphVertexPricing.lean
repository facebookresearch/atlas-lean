/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Graph vertex pricing: the random-cut algorithm and its factor-4 revenue guarantee

A seller with unlimited supply of every item of a finite set `V`, at zero marginal cost, faces a
finite list of customers. Each customer wants either one item or two distinct items (an edge of
a multigraph on `V`; several customers may want the same bundle) and has a value for the bundle.
Under an item price vector `p`, a customer buys exactly when the bundle's total price is at most
the value, ties buying, and then pays that total price. Unlimited supply means that customers do
not interact, so the revenue of `p` is the sum of the payments; with free disposal and
nonnegative prices no customer gains from buying more than its bundle. Prices are required to be
nonnegative, as in the source, whose §5 shows that pricing below cost can earn more.

For a cut given by the set `S` of priced vertices, the algorithm puts price zero on every vertex
outside `S`. For each `u ∈ S` it collects the values of the customers local to `u`: singletons
at `u` and edges from `u` to a vertex outside `S`. With the other endpoint free, each of them is
a single-item buyer of `u`, so `u` gets a price maximizing single-item revenue on those values.
The candidates are `0` and the values themselves, scanned in list order, ties kept at the earlier
candidate (`bestPrice`); `itemRevenue_le_bestPrice` shows the result beats every price, not just
every candidate. Both orientations, `S` and its complement, are priced this way, and the one
with higher revenue on the whole market is returned, `S` on a tie (`chosenPrices`). The cut is
uniform over all subsets of `V`, the law of independent fair coins; the probabilities `1/2` and
`1/4` the proof uses appear in `sum_localShare_single_mul_two` and `sum_localShare_pair_mul_four`.

`revenue_le_four_mul_expectedRevenue`, a variant of the source's Theorem 3.1, proves that for
every nonnegative item price vector `q`, `revenue q ≤ 4 * E[revenue of the returned prices]`.
The variant fixes choices the source leaves open or makes differently: `0` is a candidate price
and ties go to the earlier candidate in list order, and the orientation is selected by revenue on
the whole market, edges with both ends on one side included, whereas the source ignores those
edges when it runs its bipartite algorithm. It is a revenue guarantee against every
nonnegative item price vector, whether or not an optimal one is known or attained. It
says nothing about welfare, and the algorithm prices known values: it is not a truthful
mechanism when the values are reports.

M.-F. Balcan and A. Blum, “Approximation algorithms and online mechanisms for item pricing”,
*Theory of Computing* 3 (2007), 179–195, §2 (model) and §3, Theorem 3.1 (graph vertex pricing:
a random partition into a priced side and a zero-price side gives a factor-4 approximation);
footnote 4 and §5 for nonnegative prices.
-/

namespace MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing

open Finset

/-- What a customer requests: one item, or two distinct items (an edge of the multigraph). -/
inductive Demand (V : Type*) where
  /-- A single item. -/
  | single (u : V) : Demand V
  /-- Two distinct items. -/
  | pair (u w : V) (hne : u ≠ w) : Demand V

namespace Demand

variable {V : Type*}

/-- The requested bundle as a finite set of items. -/
def items [DecidableEq V] : Demand V → Finset V
  | single u => {u}
  | pair u w _ => {u, w}

/-- Every demand is a bundle of one or two items. -/
theorem card_items [DecidableEq V] (d : Demand V) : 1 ≤ #d.items ∧ #d.items ≤ 2 := by
  cases d with
  | single u => simp [items]
  | pair u w h => simp [items, Finset.card_pair h]

/-- The total price of the requested bundle. -/
def price {K : Type*} [Add K] (p : V → K) : Demand V → K
  | single u => p u
  | pair u w _ => p u + p w

/-- The bundle price is the sum of the item prices over the bundle. -/
theorem price_eq_sum [DecidableEq V] {K : Type*} [AddCommMonoid K] (p : V → K) (d : Demand V) :
    d.price p = ∑ i ∈ d.items, p i := by
  cases d with
  | single u => simp [price, items]
  | pair u w h => simp [price, items, Finset.sum_pair h]

end Demand

/-- A customer: a demanded bundle and a value for it. -/
structure Customer (V K : Type*) where
  /-- The demanded bundle. -/
  demand : Demand V
  /-- The value for the bundle. -/
  value : K

/-! ### The algorithm -/

section Algorithm

variable {V K : Type*} [Field K] [LinearOrder K]

/-- What a customer pays under item prices `p`: the bundle price if it is at most the value
(buying at equality), otherwise nothing. -/
def payment (p : V → K) (c : Customer V K) : K :=
  if c.demand.price p ≤ c.value then c.demand.price p else 0

/-- Revenue of item prices `p` on a list of customers (unlimited supply, zero cost). -/
def revenue (I : List (Customer V K)) (p : V → K) : K :=
  (I.map (payment p)).sum

/-- What a single-item buyer with value `v` pays at price `x`. -/
def itemPayment (x v : K) : K :=
  if x ≤ v then x else 0

/-- Single-item revenue of price `x` against the list of values `vs`. -/
def itemRevenue (vs : List K) (x : K) : K :=
  (vs.map (itemPayment x)).sum

/-- One step of the scan: move to `x` only on a strict revenue improvement. -/
def bestStep (vs : List K) (b x : K) : K :=
  if itemRevenue vs b < itemRevenue vs x then x else b

/-- The candidate price chosen for values `vs`: scan `0` and then every value in list order,
keeping the first revenue maximizer. -/
def bestPrice (vs : List K) : K :=
  vs.foldl (bestStep vs) 0

variable [DecidableEq V]

/-- Customer `c` is local to vertex `u` when `S` is the priced side: a singleton at `u`, or an
edge from `u` to a vertex outside `S`. -/
def isLocal (S : Finset V) (u : V) (c : Customer V K) : Bool :=
  match c.demand with
  | .single x => decide (x = u)
  | .pair x y _ => decide ((x = u ∧ y ∉ S) ∨ (y = u ∧ x ∉ S))

/-- The values of the customers local to `u`, in list order, duplicates kept. -/
def localValues (I : List (Customer V K)) (S : Finset V) (u : V) : List K :=
  (I.filter (isLocal S u)).map Customer.value

/-- The prices of one orientation: the best candidate price on `S`, zero elsewhere. -/
def sidePrices (I : List (Customer V K)) (S : Finset V) : V → K :=
  fun u ↦ if u ∈ S then bestPrice (localValues I S u) else 0

variable [Fintype V]

/-- The prices returned for the cut `S`: the better orientation on the whole market, `S` on a
tie. -/
def chosenPrices (I : List (Customer V K)) (S : Finset V) : V → K :=
  if revenue I (sidePrices I S) < revenue I (sidePrices I Sᶜ) then sidePrices I Sᶜ
  else sidePrices I S

/-- Revenue of the algorithm on the cut `S`. -/
def cutRevenue (I : List (Customer V K)) (S : Finset V) : K :=
  revenue I (chosenPrices I S)

/-- Expected revenue of the algorithm when the cut is uniform over all `2 ^ |V|` subsets. -/
def expectedRevenue (I : List (Customer V K)) : K :=
  (∑ S : Finset V, cutRevenue I S) / 2 ^ Fintype.card V

end Algorithm

/-! ### Sums over lists -/

private theorem finset_sum_list_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (l : List β)
    (F : α → β → M) :
    ∑ a ∈ s, (l.map (F a)).sum = (l.map fun b ↦ ∑ a ∈ s, F a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [Finset.sum_add_distrib, ih]

/-! ### Single-item candidate prices -/

section Item

variable {K : Type*} [Field K] [LinearOrder K]

/-- At a nonnegative single-item price, the payment is nonnegative for every buyer value. -/
theorem itemPayment_nonneg {x : K} (v : K) (hx : 0 ≤ x) : 0 ≤ itemPayment x v := by
  unfold itemPayment
  split_ifs
  · exact hx
  · exact le_rfl

private theorem itemRevenue_le_bestStep_left (vs : List K) (b x : K) :
    itemRevenue vs b ≤ itemRevenue vs (bestStep vs b x) := by
  unfold bestStep
  split_ifs with h
  · exact h.le
  · exact le_rfl

private theorem itemRevenue_le_bestStep_right (vs : List K) (b x : K) :
    itemRevenue vs x ≤ itemRevenue vs (bestStep vs b x) := by
  unfold bestStep
  split_ifs with h
  · exact le_rfl
  · exact not_lt.1 h

private theorem le_foldl_bestStep (vs : List K) :
    ∀ (l : List K) (b : K), itemRevenue vs b ≤ itemRevenue vs (l.foldl (bestStep vs) b)
  | [], _ => le_rfl
  | x :: l, b => (itemRevenue_le_bestStep_left vs b x).trans (le_foldl_bestStep vs l _)

private theorem mem_le_foldl_bestStep (vs : List K) :
    ∀ (l : List K) (b : K), ∀ x ∈ l, itemRevenue vs x ≤ itemRevenue vs (l.foldl (bestStep vs) b)
  | [], _, x, hx => by simp at hx
  | y :: l, b, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (itemRevenue_le_bestStep_right vs b x).trans (le_foldl_bestStep vs l _)
    · exact mem_le_foldl_bestStep vs l _ x hx

private theorem foldl_bestStep_mem (vs : List K) :
    ∀ (l : List K) (b : K), l.foldl (bestStep vs) b = b ∨ l.foldl (bestStep vs) b ∈ l
  | [], _ => Or.inl rfl
  | x :: l, b => by
    rcases foldl_bestStep_mem vs l (bestStep vs b x) with h | h
    · rw [List.foldl_cons, h]
      unfold bestStep
      split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The returned candidate is `0` or one of the values. -/
theorem bestPrice_eq_zero_or_mem (vs : List K) : bestPrice vs = 0 ∨ bestPrice vs ∈ vs :=
  foldl_bestStep_mem vs vs 0

private theorem itemRevenue_zero (vs : List K) : itemRevenue vs 0 = 0 := by
  have h : itemPayment (0 : K) = fun _ ↦ 0 := by
    funext v
    simp [itemPayment]
  simp [itemRevenue, h]

variable [IsStrictOrderedRing K]

/-- At any nonnegative price, total single-item revenue is nonnegative for any list of values. -/
theorem itemRevenue_nonneg (vs : List K) {x : K} (hx : 0 ≤ x) : 0 ≤ itemRevenue vs x := by
  unfold itemRevenue
  exact List.sum_nonneg fun y hy ↦ by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
    exact itemPayment_nonneg v hx

private theorem itemRevenue_le_zero_price (vs : List K) {x : K} (hx : x ≤ 0) :
    itemRevenue vs x ≤ itemRevenue vs 0 :=
  List.sum_le_sum fun v _ ↦ by
    unfold itemPayment
    split_ifs <;> linarith

private theorem foldl_bestStep_nonneg (vs : List K) :
    ∀ (l : List K) (b : K), 0 ≤ b → 0 ≤ l.foldl (bestStep vs) b
  | [], _, hb => hb
  | x :: l, b, hb => by
    apply foldl_bestStep_nonneg vs l
    unfold bestStep
    split_ifs with h
    · by_contra hx
      have h1 := itemRevenue_nonneg vs hb
      have h2 := itemRevenue_le_zero_price vs (le_of_lt (not_le.1 hx))
      have h3 := itemRevenue_zero vs
      linarith
    · exact hb

/-- The returned candidate is nonnegative. -/
theorem bestPrice_nonneg (vs : List K) : 0 ≤ bestPrice vs :=
  foldl_bestStep_nonneg vs vs 0 le_rfl

/-- For any list of buyer values, the price selected by `bestPrice` earns at least as much
single-item revenue as any price `q`, including prices not on the candidate list. -/
theorem itemRevenue_le_bestPrice (vs : List K) (q : K) :
    itemRevenue vs q ≤ itemRevenue vs (bestPrice vs) := by
  have h0 : itemRevenue vs 0 ≤ itemRevenue vs (bestPrice vs) := le_foldl_bestStep vs vs 0
  by_cases hq : q ≤ 0
  · exact (itemRevenue_le_zero_price vs hq).trans h0
  rw [not_le] at hq
  set s := vs.toFinset.filter fun v ↦ q ≤ v with hs_def
  by_cases hs : s.Nonempty
  · set m := s.min' hs
    have hm : m ∈ s := Finset.min'_mem s hs
    simp only [s, Finset.mem_filter, List.mem_toFinset] at hm
    have hle : itemRevenue vs q ≤ itemRevenue vs m := by
      apply List.sum_le_sum
      intro v hv
      unfold itemPayment
      by_cases hqv : q ≤ v
      · have hmv : m ≤ v := Finset.min'_le s v (by simp [s, hv, hqv])
        simp only [hqv, hmv, ↓reduceIte]
        exact hm.2
      · simp only [hqv, ↓reduceIte]
        split_ifs
        · linarith [hm.2]
        · exact le_rfl
    exact hle.trans (mem_le_foldl_bestStep vs vs 0 m hm.1)
  · have hz : itemRevenue vs q ≤ itemRevenue vs 0 := by
      apply List.sum_le_sum
      intro v hv
      have hqv : ¬q ≤ v := fun hqv ↦ hs ⟨v, by simp [s, hv, hqv]⟩
      simp [itemPayment, hqv]
    exact hz.trans h0

end Item

/-! ### The uniform random cut -/

section Cut

variable {V : Type*} [DecidableEq V]

/-- Flip membership of `x`. -/
private def toggle (x : V) (S : Finset V) : Finset V :=
  if x ∈ S then S.erase x else insert x S

private theorem mem_toggle_self (x : V) (S : Finset V) : x ∈ toggle x S ↔ x ∉ S := by
  unfold toggle
  split_ifs with h <;> simp [h]

private theorem mem_toggle_of_ne {x y : V} (h : y ≠ x) (S : Finset V) : y ∈ toggle x S ↔ y ∈ S := by
  unfold toggle
  split_ifs <;> simp [h]

private theorem toggle_toggle (x : V) (S : Finset V) : toggle x (toggle x S) = S := by
  ext y
  by_cases h : y = x
  · subst h
    simp [mem_toggle_self]
  · simp [mem_toggle_of_ne h]

variable [Fintype V]

/-- Half of the sets satisfying a toggle-invariant predicate contain `x`, half do not. -/
private theorem card_filter_toggle (P : Finset V → Prop) [DecidablePred P] (x : V)
    (hP : ∀ S, P (toggle x S) ↔ P S) :
    #(univ.filter fun S ↦ P S ∧ x ∈ S) * 2 = #(univ.filter P) ∧
      #(univ.filter fun S ↦ P S ∧ x ∉ S) * 2 = #(univ.filter P) := by
  have hbij : #(univ.filter fun S ↦ P S ∧ x ∈ S) = #(univ.filter fun S ↦ P S ∧ x ∉ S) := by
    refine Finset.card_nbij' (toggle x) (toggle x) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      exact ⟨(hP S).2 hS.1, fun h ↦ (mem_toggle_self x S).1 h hS.2⟩
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      exact ⟨(hP S).2 hS.1, (mem_toggle_self x S).2 hS.2⟩
    · intro S _
      exact toggle_toggle x S
    · intro S _
      exact toggle_toggle x S
  have hsplit := Finset.card_filter_add_card_filter_not (s := univ.filter P) (fun S ↦ x ∈ S)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  omega

/-- A uniform cut contains a given vertex with probability `1/2`. -/
private theorem card_filter_mem_mul_two (x : V) :
    #(univ.filter fun S : Finset V ↦ x ∈ S) * 2 = 2 ^ Fintype.card V := by
  have h := (card_filter_toggle (fun _ : Finset V ↦ True) x (fun _ ↦ Iff.rfl)).1
  simpa [Finset.filter_true, Fintype.card_finset] using h

/-- A uniform cut puts `x` inside and `y ≠ x` outside with probability `1/4`. -/
private theorem card_filter_mem_not_mem_mul_four {x y : V} (hxy : x ≠ y) :
    #(univ.filter fun S : Finset V ↦ x ∈ S ∧ y ∉ S) * 4 = 2 ^ Fintype.card V := by
  have h := (card_filter_toggle (fun S : Finset V ↦ x ∈ S) y
    (fun S ↦ mem_toggle_of_ne hxy S)).2
  have h2 := card_filter_mem_mul_two (V := V) x
  omega

end Cut

/-! ### Structure of one orientation -/

section Orientation

variable {V K : Type*} [Field K] [LinearOrder K] [DecidableEq V]

/-- An item outside the priced side `S` has price zero under `sidePrices I S`. -/
theorem sidePrices_of_not_mem (I : List (Customer V K)) {S : Finset V} {u : V} (hu : u ∉ S) :
    sidePrices I S u = 0 := by
  simp [sidePrices, hu]

/-- Sum the payments `itemPayment (p u) c.value` over the vertices `u ∈ S` to which `c` is
local: its requested singleton, or the endpoint of its requested edge whose other end is off `S`.
All other vertices contribute zero. -/
def localShare (S : Finset V) (p : V → K) (c : Customer V K) : K :=
  ∑ u ∈ S, if isLocal S u c then itemPayment (p u) c.value else 0

/-- A singleton customer contributes its single-item payment if its item is in `S`, and zero
otherwise. -/
theorem localShare_single (S : Finset V) (p : V → K) (x : V) (v : K) :
    localShare S p ⟨.single x, v⟩ = if x ∈ S then itemPayment (p x) v else 0 := by
  simp [localShare, isLocal, Finset.sum_ite_eq]

/-- For a customer requesting two distinct items, the local share is zero if both lie on the
same side. If exactly one lies in `S`, the share is the single-item payment at that endpoint. -/
theorem localShare_pair (S : Finset V) (p : V → K) {x y : V} (hxy : x ≠ y) (v : K) :
    localShare S p ⟨.pair x y hxy, v⟩ =
      (if x ∈ S ∧ y ∉ S then itemPayment (p x) v else 0) +
        (if y ∈ S ∧ x ∉ S then itemPayment (p y) v else 0) := by
  have hpt : ∀ u ∈ S, (if isLocal S u ⟨.pair x y hxy, v⟩ then itemPayment (p u) v else 0) =
      (if x = u then (if y ∉ S then itemPayment (p u) v else 0) else 0) +
        (if y = u then (if x ∉ S then itemPayment (p u) v else 0) else 0) := by
    intro u _
    by_cases hx : x = u <;> by_cases hy : y = u
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx; simp [isLocal, hy]
    · subst hy; simp [isLocal, hx]
    · simp [isLocal, hx, hy]
  rw [localShare, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

private theorem itemRevenue_localValues (I : List (Customer V K)) (S : Finset V) (u : V) (x : K) :
    itemRevenue (localValues I S u) x =
      (I.map fun c ↦ if isLocal S u c then itemPayment x c.value else 0).sum := by
  induction I with
  | nil => simp [itemRevenue, localValues]
  | cons c I ih =>
    by_cases h : isLocal S u c = true
    · have hl : localValues (c :: I) S u = c.value :: localValues I S u := by
        simp [localValues, h]
      rw [hl]
      simp only [itemRevenue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [h]
    · have hl : localValues (c :: I) S u = localValues I S u := by
        simp [localValues, h]
      rw [hl, ih]
      simp [h]

private theorem sum_itemRevenue_localValues (I : List (Customer V K)) (S : Finset V) (p : V → K) :
    ∑ u ∈ S, itemRevenue (localValues I S u) (p u) = (I.map (localShare S p)).sum := by
  simp only [itemRevenue_localValues]
  exact finset_sum_list_comm S I fun u c ↦ if isLocal S u c then itemPayment (p u) c.value else 0

variable [Fintype V]

/-- For a fixed cut `S`, whole-market revenue from pricing side `S` is at most the revenue
from the orientation the algorithm returns. -/
theorem revenue_sidePrices_le_cutRevenue (I : List (Customer V K)) (S : Finset V) :
    revenue I (sidePrices I S) ≤ cutRevenue I S := by
  unfold cutRevenue chosenPrices
  split_ifs with h
  · exact h.le
  · exact le_rfl

omit [LinearOrder K] in
private theorem sum_univ_ite_mem_not_mem (x y : V) (a : K) :
    ∑ S : Finset V, (if x ∈ S ∧ y ∉ S then a else 0) =
      #(univ.filter fun S : Finset V ↦ x ∈ S ∧ y ∉ S) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

omit [LinearOrder K] in
private theorem sum_univ_ite_mem (x : V) (a : K) :
    ∑ S : Finset V, (if x ∈ S then a else 0) = #(univ.filter fun S : Finset V ↦ x ∈ S) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Summed over all cuts, a singleton customer is credited exactly its payment at the price of
its item on half of them. -/
theorem sum_localShare_single_mul_two (q : V → K) (x : V) (v : K) :
    (∑ S : Finset V, localShare S q ⟨.single x, v⟩) * 2 =
      2 ^ Fintype.card V * itemPayment (q x) v := by
  simp only [localShare_single, sum_univ_ite_mem]
  have hc : (#(univ.filter fun S : Finset V ↦ x ∈ S) : K) * 2 = 2 ^ Fintype.card V := by
    have h := congrArg (fun n : ℕ ↦ (n : K)) (card_filter_mem_mul_two (V := V) x)
    push_cast at h
    exact h
  rw [← hc]
  ring

/-- Summed over all cuts, an edge customer is credited the single-item payment at each
endpoint's price on a quarter of them. -/
theorem sum_localShare_pair_mul_four (q : V → K) {x y : V} (hxy : x ≠ y) (v : K) :
    (∑ S : Finset V, localShare S q ⟨.pair x y hxy, v⟩) * 4 =
      2 ^ Fintype.card V * (itemPayment (q x) v + itemPayment (q y) v) := by
  simp only [localShare_pair, Finset.sum_add_distrib, sum_univ_ite_mem_not_mem]
  have h1 : (#(univ.filter fun S : Finset V ↦ x ∈ S ∧ y ∉ S) : K) * 4 =
      2 ^ Fintype.card V := by
    have h := congrArg (fun n : ℕ ↦ (n : K)) (card_filter_mem_not_mem_mul_four (V := V) hxy)
    push_cast at h
    exact h
  have h2 : (#(univ.filter fun S : Finset V ↦ y ∈ S ∧ x ∉ S) : K) * 4 =
      2 ^ Fintype.card V := by
    have h := congrArg (fun n : ℕ ↦ (n : K))
      (card_filter_mem_not_mem_mul_four (V := V) (Ne.symm hxy))
    push_cast at h
    exact h
  calc ((#(univ.filter fun S : Finset V ↦ x ∈ S ∧ y ∉ S) : K) * itemPayment (q x) v +
        (#(univ.filter fun S : Finset V ↦ y ∈ S ∧ x ∉ S) : K) * itemPayment (q y) v) * 4
      = (#(univ.filter fun S : Finset V ↦ x ∈ S ∧ y ∉ S) : K) * 4 * itemPayment (q x) v +
          (#(univ.filter fun S : Finset V ↦ y ∈ S ∧ x ∉ S) : K) * 4 * itemPayment (q y) v := by
        ring
    _ = _ := by rw [h1, h2]; ring

/-- The expectation is the average over the uniform law on cuts. -/
theorem expectedRevenue_eq_sum (I : List (Customer V K)) :
    expectedRevenue I = ∑ S : Finset V, (1 / 2 ^ Fintype.card V) * cutRevenue I S := by
  rw [expectedRevenue, ← Finset.mul_sum, div_eq_mul_one_div, mul_comm]

end Orientation

/-! ### The factor-4 guarantee -/

section Guarantee

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If every item price is nonnegative, so is the total price of every requested bundle. -/
theorem price_nonneg {p : V → K} (hp : ∀ u, 0 ≤ p u) (d : Demand V) : 0 ≤ d.price p := by
  cases d with
  | single u => exact hp u
  | pair u w _ => exact add_nonneg (hp u) (hp w)

/-- With pointwise nonnegative item prices, every customer pays a nonnegative amount. -/
theorem payment_nonneg {p : V → K} (hp : ∀ u, 0 ≤ p u) (c : Customer V K) :
    0 ≤ payment p c := by
  unfold payment
  split_ifs
  · exact price_nonneg hp _
  · exact le_rfl

/-- With pointwise nonnegative item prices, total revenue is nonnegative for every market. -/
theorem revenue_nonneg (I : List (Customer V K)) {p : V → K} (hp : ∀ u, 0 ≤ p u) :
    0 ≤ revenue I p :=
  List.sum_nonneg fun y hy ↦ by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    exact payment_nonneg hp c

variable [DecidableEq V]

/-- For any market and priced side `S`, every item price returned by `sidePrices I S` is
nonnegative. -/
theorem sidePrices_nonneg (I : List (Customer V K)) (S : Finset V) (u : V) :
    0 ≤ sidePrices I S u := by
  unfold sidePrices
  split_ifs
  · exact bestPrice_nonneg _
  · exact le_rfl

/-- With nonnegative prices vanishing off `S`, the credited share never exceeds the payment. -/
theorem localShare_le_payment {S : Finset V} {p : V → K} (hp : ∀ u, 0 ≤ p u)
    (hpS : ∀ u ∉ S, p u = 0) (c : Customer V K) : localShare S p c ≤ payment p c := by
  obtain ⟨d, v⟩ := c
  cases d with
  | single x =>
    rw [localShare_single]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      exact le_rfl
    · simpa [hx] using payment_nonneg hp ⟨.single x, v⟩
  | pair x y hxy =>
    rw [localShare_pair]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simpa [hx, hy] using payment_nonneg hp ⟨.pair x y hxy, v⟩
    · simp [payment, Demand.price, hx, hy, hpS y hy, itemPayment]
    · simp [payment, Demand.price, hx, hy, hpS x hx, itemPayment]
    · simpa [hx, hy] using payment_nonneg hp ⟨.pair x y hxy, v⟩

/-- One orientation earns at least the shares credited to any price vector `q`; no sign or
optimality assumption on `q` is needed here. -/
theorem sum_localShare_le_revenue_sidePrices (I : List (Customer V K)) (S : Finset V)
    (q : V → K) : (I.map (localShare S q)).sum ≤ revenue I (sidePrices I S) := by
  rw [← sum_itemRevenue_localValues]
  calc ∑ u ∈ S, itemRevenue (localValues I S u) (q u)
      ≤ ∑ u ∈ S, itemRevenue (localValues I S u) (sidePrices I S u) :=
        Finset.sum_le_sum fun u hu ↦ by
          simp only [sidePrices, hu, ↓reduceIte]
          exact itemRevenue_le_bestPrice _ _
    _ = (I.map (localShare S (sidePrices I S))).sum := sum_itemRevenue_localValues ..
    _ ≤ revenue I (sidePrices I S) :=
        List.sum_le_sum fun c _ ↦ localShare_le_payment (sidePrices_nonneg I S)
          (fun _ hu ↦ sidePrices_of_not_mem I hu) c

variable [Fintype V]

/-- The returned prices are nonnegative. -/
theorem chosenPrices_nonneg (I : List (Customer V K)) (S : Finset V) (u : V) :
    0 ≤ chosenPrices I S u := by
  unfold chosenPrices
  split_ifs <;> exact sidePrices_nonneg ..

/-- For any customer `c` and any pointwise nonnegative item prices `q` on a finite set `V`,
`2 ^ |V|` times its payment under `q` is at most four times the sum of its local shares at `q`
over all cuts. -/
theorem pow_mul_payment_le_sum_localShare {q : V → K} (hq : ∀ u, 0 ≤ q u) (c : Customer V K) :
    2 ^ Fintype.card V * payment q c ≤ 4 * ∑ S : Finset V, localShare S q c := by
  have hpow : (0 : K) ≤ 2 ^ Fintype.card V := by positivity
  obtain ⟨d, v⟩ := c
  cases d with
  | single x =>
    have h := sum_localShare_single_mul_two q x v
    have hpay : payment q ⟨.single x, v⟩ = itemPayment (q x) v := rfl
    have hnn := mul_nonneg hpow (itemPayment_nonneg v (hq x))
    rw [hpay]
    linarith
  | pair x y hxy =>
    have h := sum_localShare_pair_mul_four q hxy v
    have hpay : payment q ⟨.pair x y hxy, v⟩ ≤ itemPayment (q x) v + itemPayment (q y) v := by
      change (if q x + q y ≤ v then q x + q y else 0) ≤ _
      unfold itemPayment
      split_ifs <;> linarith [hq x, hq y]
    have hmul := mul_le_mul_of_nonneg_left hpay hpow
    linarith

/-- Let `a ≥ 0` and let `q` be any item prices on a finite set `V`. If each customer `c` in
market `I` satisfies `2 ^ |V| * payment q c ≤ a * ∑ S, localShare S q c`, summing over all
cuts, then `revenue I q ≤ a * expectedRevenue I`. -/
theorem revenue_le_mul_expectedRevenue_of_credit (I : List (Customer V K)) {q : V → K} {a : K}
    (ha : 0 ≤ a)
    (h : ∀ c ∈ I, 2 ^ Fintype.card V * payment q c ≤ a * ∑ S : Finset V, localShare S q c) :
    revenue I q ≤ a * expectedRevenue I := by
  have hsum : 2 ^ Fintype.card V * revenue I q ≤ a * ∑ S : Finset V, cutRevenue I S := by
    calc 2 ^ Fintype.card V * revenue I q
        = (I.map fun c ↦ 2 ^ Fintype.card V * payment q c).sum := by
          rw [revenue, List.sum_map_mul_left]
      _ ≤ (I.map fun c ↦ a * ∑ S : Finset V, localShare S q c).sum := List.sum_le_sum h
      _ = a * ∑ S : Finset V, (I.map (localShare S q)).sum := by
          rw [List.sum_map_mul_left, finset_sum_list_comm]
      _ ≤ a * ∑ S : Finset V, cutRevenue I S := by
          gcongr with S
          exact (sum_localShare_le_revenue_sidePrices I S q).trans
            (revenue_sidePrices_le_cutRevenue I S)
  have hpos : (0 : K) < 2 ^ Fintype.card V := by positivity
  unfold expectedRevenue
  rw [mul_div_assoc', le_div_iff₀ hpos]
  linarith

/-- **A variant of Balcan–Blum, Theorem 3.1.** For every nonnegative item price vector `q`, in
particular an optimal one, the expected revenue of the random-cut algorithm is at least a
quarter of the revenue of `q`. The algorithm adds the candidate `0`, breaks ties toward the
earlier candidate, and selects the orientation by revenue on the whole market, edges inside one
side included; the source ignores those edges when running its bipartite algorithm. -/
theorem revenue_le_four_mul_expectedRevenue (I : List (Customer V K)) {q : V → K}
    (hq : ∀ u, 0 ≤ q u) : revenue I q ≤ 4 * expectedRevenue I :=
  revenue_le_mul_expectedRevenue_of_credit I (by norm_num) fun c _ ↦
    pow_mul_payment_le_sum_localShare hq c

/-- For a finite graph-pricing market `I` and any pointwise nonnegative price vector `q`,
the uniform random-cut pricing algorithm earns at least `revenue I q / 4` in expectation. -/
theorem revenue_div_four_le_expectedRevenue (I : List (Customer V K)) {q : V → K}
    (hq : ∀ u, 0 ≤ q u) : revenue I q / 4 ≤ expectedRevenue I := by
  have := revenue_le_four_mul_expectedRevenue I hq
  linarith

end Guarantee

end MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing
