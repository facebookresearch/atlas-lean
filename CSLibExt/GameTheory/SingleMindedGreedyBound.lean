/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SingleMindedGreedy
public import Mathlib.Data.Fintype.Powerset

/-!
# The square-root welfare bound for the greedy single-minded allocation

Lehmann, O'Callaghan and Shoham, *Truth revelation in approximately efficient combinatorial
auctions*, J. ACM 49(5), 2002, Theorem 7.2; Nisan, Roughgarden, Tardos and Vazirani (eds.),
*Algorithmic Game Theory*, 2007, Theorem 11.8.

With `m` goods, nonempty requests and nonnegative bids, the greedy allocation ranked by
`bid / √|request|` has reported welfare at least `1 / √m` of the welfare of every feasible set
of bidders (`welfare_le_sqrt_card_mul_greedyWelfare`), so the optimum is at most `√m` times the
greedy welfare (`optWelfare_le_sqrt_card_mul_greedyWelfare`).

## Proof

Every bidder `t` of a feasible comparator set `T` is charged to a winner `charge t`: itself if
it wins, and otherwise the first winner of the executed scan that blocked it
(`firstBlocker`). The charged winner ranks at least as high as `t` and shares a good with it
(`charge_spec`). Since the requests of `T` are disjoint, choosing a shared good is injective on
the bidders charged to one winner `w`, so at most `|S_w|` bidders are charged to `w`, and their
requests have at most `m` goods together. For a bidder `t` charged to `w`,
`b_t² ≤ (b_w² / |S_w|) |S_t|`, and Cauchy–Schwarz gives
`(∑ b_t)² ≤ |S_w| ∑ b_t² ≤ m b_w²` over the bidders charged to `w`
(`sq_sum_fiber_le`). Summing these square-root bounds gives
`(∑_T b)² ≤ m (∑_W b)²` (`sq_welfare_le_card_mul_sq_greedyWelfare`). The bound is stated
in squared form, so it holds in every linearly ordered field; over `ℝ` it is the `√m` bound.

## Tightness

`tightReq`, `tightBid`, `tightOrder`: one bidder requests all `m` goods at bid `c` with
`c² = m`, and `m` unit bidders bid `1` on one good each, after it in the priority order. All
ranking keys equal `1`, the whole-bundle bidder wins the tie and blocks everyone else, so the
greedy welfare is `c`, while the unit bidders together have welfare `m = c · c`
(`tight_greedyWelfare`, `tight_optWelfare`). Over `ℝ` with `c = √m` the ratio is exactly `√m`
for every `m ≥ 1` (`sqrt_card_le_of_tight`), so no smaller factor works for `m` goods; with
`m = k²` the witness is rational.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GameTheory.SingleMinded

open Finset
open scoped List

variable {ι G K : Type*} [DecidableEq ι] [DecidableEq G]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Square-root summation in squared form -/

/-- If $x_i^2 \le c\,y_i^2$ with $x_i, y_i, c \ge 0$, then $(\sum x_i)^2 \le c\,(\sum y_i)^2$:
the termwise bound $x_i \le \sqrt c\, y_i$ summed, without square roots. -/
theorem sq_sum_le_mul_sq_sum {κ : Type*} {s : Finset κ} {x y : κ → K} {c : K} (hc : 0 ≤ c)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) (h : ∀ i ∈ s, x i ^ 2 ≤ c * y i ^ 2) :
    (∑ i ∈ s, x i) ^ 2 ≤ c * (∑ i ∈ s, y i) ^ 2 := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hxy : 0 ≤ c * (y i * y j) := mul_nonneg hc (mul_nonneg (hy i hi) (hy j hj))
  have key : (x i * x j) ^ 2 ≤ (c * (y i * y j)) ^ 2 := by
    have := mul_le_mul (h i hi) (h j hj) (sq_nonneg _) (mul_nonneg hc (sq_nonneg _))
    calc (x i * x j) ^ 2 = x i ^ 2 * x j ^ 2 := by ring
      _ ≤ c * y i ^ 2 * (c * y j ^ 2) := this
      _ = (c * (y i * y j)) ^ 2 := by ring
  have := (pow_le_pow_iff_left₀ (mul_nonneg (hx i hi) (hx j hj)) hxy two_ne_zero).mp key
  linarith

variable (req : ι → Finset G) (bid : ι → K) (order : List ι)

/-! ### Charging comparator bidders to winners -/

/-- **Charge.** A winner is charged to itself; a rejected bidder to its first blocking winner
in the executed scan. -/
def charge (t : ι) : ι :=
  if t ∈ winners req bid order then t
  else (firstBlocker req (scanOrder req bid order) t).getD t

omit [IsStrictOrderedRing K] in
/-- The charge of a bidder of `order` with a nonempty request is a winner that ranks at least as
high as the bidder and shares a good with it. -/
theorem charge_spec {t : ι} (ht : t ∈ order) (hne : (req t).Nonempty) :
    charge req bid order t ∈ winners req bid order ∧ Outranks req bid (charge req bid order t) t ∧
      ¬Disjoint (req t) (req (charge req bid order t)) := by
  unfold charge
  split_ifs with hw
  · exact ⟨hw, le_refl _, fun h => hne.ne_empty (disjoint_self_iff_empty _ |>.mp h)⟩
  · obtain ⟨w, hfw, hwin, hsub, hd, -⟩ :=
      firstBlocker_spec req (mem_scanOrder.mpr ht) hw
    rw [hfw, Option.getD_some]
    exact ⟨hwin, List.pairwise_pair.mp ((scanOrder_pairwise req bid order).sublist hsub), hd⟩

variable [Fintype G]

omit [Fintype G] [IsStrictOrderedRing K] in
/-- At most `|S_w|` bidders of a feasible set are charged to a winner `w`. -/
theorem card_fiber_le {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order) (hfeas : IsFeasible req T)
    (hne : ∀ i ∈ order, (req i).Nonempty) (w : ι) :
    (T.filter fun t => charge req bid order t = w).card ≤ (req w).card := by
  set F := T.filter fun t => charge req bid order t = w
  have hmeet : ∀ t ∈ F, (req t ∩ req w).Nonempty := by
    intro t ht
    rw [mem_filter] at ht
    have := (charge_spec req bid order (hT t ht.1) (hne t (hT t ht.1))).2.2
    rwa [ht.2, not_disjoint_iff_nonempty_inter] at this
  have hdisj : (F : Set ι).PairwiseDisjoint fun t => req t ∩ req w := by
    intro a ha b hb hab
    exact (hfeas a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).mono inter_subset_left
      inter_subset_left
  calc F.card = ∑ _t ∈ F, 1 := by simp
    _ ≤ ∑ t ∈ F, (req t ∩ req w).card := sum_le_sum fun t ht => (hmeet t ht).card_pos
    _ = (F.biUnion fun t => req t ∩ req w).card := (card_biUnion hdisj).symm
    _ ≤ (req w).card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

omit [DecidableEq ι] [DecidableEq G] in
/-- The requests of a feasible set have at most `m` goods together. -/
theorem sum_card_le_of_isFeasible {S : Finset ι} (hfeas : IsFeasible req S) :
    ∑ t ∈ S, (req t).card ≤ Fintype.card G := by
  classical
  rw [← card_biUnion hfeas]
  exact card_le_univ _

omit [DecidableEq ι] [DecidableEq G] [Fintype G] in
/-- If bidder `w` outranks bidder `t`, `t` has a nonempty request and both bids are nonnegative,
then
$b_t^2 \le (b_w^2 / |S_w|)\,|S_t|$. -/
theorem sq_le_of_outranks {w t : ι} (ht : (req t).Nonempty)
    (hbw : 0 ≤ bid w) (hbt : 0 ≤ bid t) (h : Outranks req bid w t) :
    bid t ^ 2 ≤ bid w ^ 2 / (req w).card * (req t).card := by
  have ht' : (0 : K) < (req t).card := by exact_mod_cast ht.card_pos
  unfold Outranks at h
  rw [rankKey_of_nonneg hbw, rankKey_of_nonneg hbt, div_le_iff₀ ht'] at h
  exact h

/-- **Per-winner bound.** The bidders of a feasible set charged to a winner `w` have squared
total bid at most $m\,b_w^2$. -/
theorem sq_sum_fiber_le {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order) (hfeas : IsFeasible req T)
    (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) {w : ι}
    (hw : w ∈ winners req bid order) :
    (∑ t ∈ T.filter (fun t => charge req bid order t = w), bid t) ^ 2 ≤
      Fintype.card G * bid w ^ 2 := by
  set F := T.filter fun t => charge req bid order t = w
  have hwo : w ∈ order := mem_of_mem_winners req bid order hw
  have hkw : (0 : K) < (req w).card := by exact_mod_cast (hne w hwo).card_pos
  set c : K := bid w ^ 2 / (req w).card
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) hkw.le
  have hF : ∀ t ∈ F, t ∈ order := fun t ht => hT t (mem_filter.mp ht).1
  have hsq : ∀ t ∈ F, bid t ^ 2 ≤ c * (req t).card := by
    intro t ht
    have hch := (charge_spec req bid order (hF t ht) (hne t (hF t ht))).2.1
    rw [(mem_filter.mp ht).2] at hch
    exact sq_le_of_outranks req bid (hne t (hF t ht)) (hbid w hwo) (hbid t (hF t ht))
      hch
  have hfeasF : IsFeasible req F := fun a ha b hb hab =>
    hfeas a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
  have hcardF : (F.card : K) ≤ (req w).card := by
    exact_mod_cast card_fiber_le req bid order hT hfeas hne w
  have hsumk : (∑ t ∈ F, ((req t).card : K)) ≤ Fintype.card G := by
    exact_mod_cast sum_card_le_of_isFeasible req hfeasF
  have hcs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : K)) bid
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  calc (∑ t ∈ F, bid t) ^ 2 ≤ F.card * ∑ t ∈ F, bid t ^ 2 := hcs
    _ ≤ (req w).card * (c * Fintype.card G) := by
      refine mul_le_mul hcardF ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      calc ∑ t ∈ F, bid t ^ 2 ≤ ∑ t ∈ F, c * (req t).card := sum_le_sum hsq
        _ = c * ∑ t ∈ F, ((req t).card : K) := (mul_sum _ _ _).symm
        _ ≤ c * Fintype.card G := mul_le_mul_of_nonneg_left hsumk hc
    _ = Fintype.card G * bid w ^ 2 := by
      simp only [c]
      field_simp

/-! ### The square-root bound (LOS Theorem 7.2) -/

/-- **LOS Theorem 7.2, squared form.** For nonempty requests and nonnegative bids, the welfare of
every feasible set `T` of bidders of `order` satisfies
$(\sum_{t \in T} b_t)^2 \le m\,(\sum_{w \in W} b_w)^2$, where `W` are the greedy winners and `m`
the number of goods. -/
theorem sq_welfare_le_card_mul_sq_greedyWelfare {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order)
    (hfeas : IsFeasible req T) (hne : ∀ i ∈ order, (req i).Nonempty)
    (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    welfare bid T ^ 2 ≤ Fintype.card G * greedyWelfare req bid order ^ 2 := by
  set W := (winners req bid order).toFinset
  have hmaps : ∀ t ∈ T, charge req bid order t ∈ W := fun t ht =>
    List.mem_toFinset.mpr (charge_spec req bid order (hT t ht) (hne t (hT t ht))).1
  have hWo : ∀ w ∈ W, w ∈ order := fun w hw =>
    mem_of_mem_winners req bid order (List.mem_toFinset.mp hw)
  unfold welfare greedyWelfare welfare
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sq_sum_le_mul_sq_sum (Nat.cast_nonneg _) (fun w _ => ?_) (fun w hw => hbid w (hWo w hw))
    fun w hw => sq_sum_fiber_le req bid order hT hfeas hne hbid (List.mem_toFinset.mp hw)
  exact sum_nonneg fun t ht => hbid t (hT t (mem_filter.mp ht).1)

/-- **LOS Theorem 7.2.** For nonempty requests and nonnegative real bids, the welfare of every
feasible set of bidders is at most $\sqrt m$ times the greedy welfare. -/
theorem welfare_le_sqrt_card_mul_greedyWelfare (req : ι → Finset G) (bid : ι → ℝ)
    (order : List ι) {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order) (hfeas : IsFeasible req T)
    (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    welfare bid T ≤ √(Fintype.card G : ℝ) * greedyWelfare req bid order := by
  have h := sq_welfare_le_card_mul_sq_greedyWelfare req bid order hT hfeas hne hbid
  have hg : 0 ≤ greedyWelfare req bid order :=
    sum_nonneg fun w hw => hbid w (mem_of_mem_winners req bid order (List.mem_toFinset.mp hw))
  have hr : 0 ≤ √(Fintype.card G : ℝ) * greedyWelfare req bid order :=
    mul_nonneg (Real.sqrt_nonneg _) hg
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ hr)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h

/-! ### The optimum -/

omit [DecidableEq ι] [DecidableEq G] [Fintype G] [IsStrictOrderedRing K] in
theorem isFeasible_empty : IsFeasible req (∅ : Finset ι) := by
  simp [IsFeasible]

/-- The feasible sets of bidders of `order`. -/
def feasibleSets : Finset (Finset ι) := order.toFinset.powerset.filter (IsFeasible req)

omit [IsStrictOrderedRing K] [Fintype G] in
theorem feasibleSets_nonempty : (feasibleSets req order).Nonempty :=
  ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, isFeasible_empty req⟩⟩

/-- **Optimal welfare.** The largest welfare of a feasible set of bidders of `order`. -/
def optWelfare : K := (feasibleSets req order).sup' (feasibleSets_nonempty req order) (welfare bid)

omit [IsStrictOrderedRing K] [Fintype G] in
theorem mem_feasibleSets {S : Finset ι} :
    S ∈ feasibleSets req order ↔ (∀ t ∈ S, t ∈ order) ∧ IsFeasible req S := by
  simp [feasibleSets, subset_iff]

omit [IsStrictOrderedRing K] [Fintype G] in
theorem welfare_le_optWelfare {S : Finset ι} (hS : ∀ t ∈ S, t ∈ order) (hfeas : IsFeasible req S) :
    welfare bid S ≤ optWelfare req bid order :=
  le_sup' (welfare bid) ((mem_feasibleSets req order).mpr ⟨hS, hfeas⟩)

omit [IsStrictOrderedRing K] [Fintype G] in
/-- The optimum is attained by a feasible set. -/
theorem exists_optWelfare_eq : ∃ S, (∀ t ∈ S, t ∈ order) ∧ IsFeasible req S ∧
    optWelfare req bid order = welfare bid S := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup' (feasibleSets_nonempty req order) (welfare bid)
  exact ⟨S, ((mem_feasibleSets req order).mp hS).1, ((mem_feasibleSets req order).mp hS).2, h⟩

omit [IsStrictOrderedRing K] [Fintype G] in
theorem greedyWelfare_le_optWelfare : greedyWelfare req bid order ≤ optWelfare req bid order :=
  welfare_le_optWelfare req bid order (fun _ ht => mem_of_mem_winners req bid order
    (List.mem_toFinset.mp ht)) (isFeasible_winners req bid order)

/-- The optimum satisfies the squared bound. -/
theorem sq_optWelfare_le (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    optWelfare req bid order ^ 2 ≤ Fintype.card G * greedyWelfare req bid order ^ 2 := by
  obtain ⟨S, hS, hfeas, h⟩ := exists_optWelfare_eq req bid order
  rw [h]
  exact sq_welfare_le_card_mul_sq_greedyWelfare req bid order hS hfeas hne hbid

/-- **Approximation factor $\sqrt m$.** For nonempty requests and nonnegative real bids, the
optimal welfare is at most $\sqrt m$ times the greedy welfare. -/
theorem optWelfare_le_sqrt_card_mul_greedyWelfare (req : ι → Finset G) (bid : ι → ℝ)
    (order : List ι) (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    optWelfare req bid order ≤ √(Fintype.card G : ℝ) * greedyWelfare req bid order := by
  obtain ⟨S, hS, hfeas, h⟩ := exists_optWelfare_eq req bid order
  rw [h]
  exact welfare_le_sqrt_card_mul_greedyWelfare req bid order hS hfeas hne hbid

/-! ### The tight family -/

/-- Requests of the tight family on `m` goods: bidder `none` requests every good, bidder
`some g` requests the good `g` alone. -/
def tightReq (m : ℕ) : Option (Fin m) → Finset (Fin m)
  | none => univ
  | some g => {g}

/-- Bids of the tight family: `c` for the whole bundle, `1` for each single good. -/
def tightBid {m : ℕ} (c : K) : Option (Fin m) → K
  | none => c
  | some _ => 1

/-- Priority order of the tight family: the whole-bundle bidder first. -/
def tightOrder (m : ℕ) : List (Option (Fin m)) := none :: (List.finRange m).map some

/-- The unit bidders of the tight family. -/
def tightUnits (m : ℕ) : Finset (Option (Fin m)) := univ.map Function.Embedding.some

omit [DecidableEq ι] [Fintype G] [IsStrictOrderedRing K] in
/-- A scan stays empty while every bidder's request meets the used goods. -/
theorem scanFrom_eq_nil {used : Finset G} {l : List ι} (h : ∀ i ∈ l, ¬Disjoint (req i) used) :
    scanFrom req used l = [] := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [scanFrom_cons_of_not_disjoint req _ (h i List.mem_cons_self)]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

section Tight

variable {m : ℕ} {c : K}

theorem tight_rankKey (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) (i : Option (Fin m)) :
    rankKey (tightReq m) (tightBid c) i = 1 := by
  have hm' : (m : K) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  cases i with
  | none =>
    rw [rankKey_of_nonneg (by exact hc)]
    simp [tightReq, tightBid, hcm, hm']
  | some g => simp [rankKey, tightReq, tightBid]

theorem tight_scanOrder (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    scanOrder (tightReq m) (tightBid c) (tightOrder m) = tightOrder m := by
  rw [scanOrder_eq_insertionSort]
  exact List.Pairwise.insertionSort_eq (List.pairwise_of_forall fun i j => by
    simp only [Outranks, tight_rankKey hm hc hcm, le_refl])

/-- In the tight family the whole-bundle bidder wins the tie and is the only winner. -/
theorem tight_winners (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    winners (tightReq m) (tightBid c) (tightOrder m) = [none] := by
  rw [winners, tight_scanOrder hm hc hcm, tightOrder,
    scanFrom_cons_of_disjoint _ _ (disjoint_empty_right _)]
  congr 1
  refine scanFrom_eq_nil _ fun i hi => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hi
  simp [tightReq]

theorem tight_greedyWelfare (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    greedyWelfare (tightReq m) (tightBid c) (tightOrder m) = c := by
  simp [greedyWelfare, welfare, tight_winners hm hc hcm, tightBid]

theorem isFeasible_tightUnits : IsFeasible (tightReq m) (tightUnits m) := by
  intro a ha b hb hab
  simp only [tightUnits, mem_map, Function.Embedding.some_apply] at ha hb
  obtain ⟨g, -, rfl⟩ := ha
  obtain ⟨h, -, rfl⟩ := hb
  simpa [tightReq] using fun e => hab (congrArg some e)

theorem mem_tightOrder (i : Option (Fin m)) : i ∈ tightOrder m := by
  cases i <;> simp [tightOrder]

omit [DecidableEq ι] [DecidableEq G] [LinearOrder K] [IsStrictOrderedRing K] in
theorem welfare_tightUnits : welfare (tightBid (m := m) c) (tightUnits m) = m := by
  simp [welfare, tightUnits, tightBid]

/-- **Tight family.** The optimal welfare is `m`, attained by the unit bidders, while the greedy
welfare is `c` with `c² = m`. -/
theorem tight_optWelfare (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    optWelfare (tightReq m) (tightBid c) (tightOrder m) = m := by
  have hne : ∀ i ∈ tightOrder m, (tightReq m i).Nonempty := by
    intro i _
    cases i with
    | none => exact univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    | some g => exact singleton_nonempty g
  have hbid : ∀ i ∈ tightOrder m, 0 ≤ tightBid (m := m) c i := by
    intro i _
    cases i <;> simp [tightBid, hc]
  refine le_antisymm ?_ ?_
  · have h := sq_optWelfare_le (tightReq m) (tightBid c) (tightOrder m) hne hbid
    rw [tight_greedyWelfare hm hc hcm, Fintype.card_fin, hcm] at h
    have h' : optWelfare (tightReq m) (tightBid c) (tightOrder m) ^ 2 ≤ (m : K) ^ 2 := by
      rw [sq (m : K)]
      exact h
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h' (Nat.cast_nonneg _))
  · rw [← welfare_tightUnits (c := c)]
    exact welfare_le_optWelfare _ _ _ (fun i _ => mem_tightOrder i) isFeasible_tightUnits

/-- The tight family attains ratio `c` exactly: optimum `c · c`, greedy welfare `c`. -/
theorem tight_optWelfare_eq_mul (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    optWelfare (tightReq m) (tightBid c) (tightOrder m) =
      c * greedyWelfare (tightReq m) (tightBid c) (tightOrder m) := by
  rw [tight_optWelfare hm hc hcm, tight_greedyWelfare hm hc hcm, ← sq, hcm]

/-- **Square root is tight.** For every `m ≥ 1`, on the tight family with real bid `√m` the
optimum equals `√m` times the greedy welfare, so a factor `α` with optimum at most `α` times the
greedy welfare there satisfies `√m ≤ α`. -/
theorem sqrt_card_le_of_tight (hm : 1 ≤ m) {α : ℝ}
    (h : optWelfare (tightReq m) (tightBid √(m : ℝ)) (tightOrder m) ≤
      α * greedyWelfare (tightReq m) (tightBid √(m : ℝ)) (tightOrder m)) :
    √(m : ℝ) ≤ α := by
  have hc : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have hcm : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  rw [tight_optWelfare_eq_mul hm hc hcm, tight_greedyWelfare hm hc hcm] at h
  exact le_of_mul_le_mul_right h hpos

end Tight

end Cslib.GameTheory.SingleMinded
