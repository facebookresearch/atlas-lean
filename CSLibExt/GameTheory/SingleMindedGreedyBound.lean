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
auctions*, J. ACM 49(5), 2002, Theorem 7.2 (journal numbering). See also Blumrosen and Nisan,
*Combinatorial Auctions*, in *Algorithmic Game Theory*, 2007, §11.2, Figure 11.1 and Lemma 11.10
(pp. 273–275) for the allocation bound; Theorem 11.8 also treats incentives.

Let `m` be the number of goods. If every bidder listed in `order` has a nonempty request and a
nonnegative bid, every feasible set `T` of bidders **from that list** has reported welfare at
most `√m` times the greedy welfare. The squared inequality holds over a linearly ordered field.

The bounds come from `GreedySetPacking`. Its bids are positions in `order`, so equal keys use
the auction's fixed priority. Each comparator bidder can be represented by its first occurrence.
Distinct accepted positions cannot represent the same bidder: their requests are disjoint and
nonempty. Thus the sums over positions give the auction's welfare, even when `order` has repeats.

## Tightness

The following example is derived here for the fixed tie rule. For `m ≥ 1` goods and `c ≥ 0`
with `c² = m`, one bidder requests every good at bid `c` and has first priority; each of `m`
other bidders requests one distinct good at bid `1`. All keys are `1`. Greedy accepts only the
whole bundle, for welfare `c`; the singletons attain the optimum `m`. Over `ℝ`, taking `c = √m`
attains the factor for every `m ≥ 1`; for positive square `m` the bids can be rational.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GameTheory.SingleMinded

open Finset
open scoped List

variable {ι G K : Type*} [DecidableEq ι] [DecidableEq G]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Cslib.Algorithms.Lean.Approximation

variable (req : ι → Finset G) (bid : ι → K) (order : List ι)

/-! ### Transfer from set packing on priority positions -/

private theorem exists_positionPacking {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order)
    (hfeas : IsFeasible req T) (hne : ∀ i ∈ order, (req i).Nonempty)
    (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    ∃ T' : Finset (Fin order.length), GreedySetPacking.IsPacking (req ∘ order.get) T' ∧
      welfare bid T = ∑ k ∈ T', bid (order.get k) ∧
      greedyWelfare req bid order =
        ∑ k ∈ GreedySetPacking.greedyPacking (req ∘ order.get) (bid ∘ order.get),
          bid (order.get k) := by
  set e : Fin order.length → ι := order.get
  have he : ∀ k, e k ∈ order := List.get_mem order
  -- The comparator, lifted to the first occurrence of each of its bidders.
  set T' : Finset (Fin order.length) :=
    univ.filter fun k => e k ∈ T ∧ order.idxOf (e k) = k
  have hinjT : Set.InjOn e T' := by
    intro k hk k' hk' hkk
    have h1 := (mem_filter.mp hk).2.2
    have h2 := (mem_filter.mp hk').2.2
    exact Fin.ext (h1.symm.trans (hkk ▸ h2))
  have himT : T'.image e = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hk).2.1
    · intro ht
      have hlt := List.idxOf_lt_length_of_mem (hT t ht)
      have hget : e ⟨order.idxOf t, hlt⟩ = t := List.getElem_idxOf hlt
      refine mem_image.mpr ⟨⟨order.idxOf t, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hget⟩
      · rw [hget]; exact ht
      · rw [hget]
  have hpack : GreedySetPacking.IsPacking (req ∘ e) T' := by
    intro k hk k' hk' hkk
    exact hfeas _ (mem_filter.mp hk).2.1 _ (mem_filter.mp hk').2.1
      fun h => hkk (hinjT hk hk' h)
  -- The greedy side: `order.get` is injective on the accepted bids.
  set P := GreedySetPacking.greedyPacking (req ∘ e) (bid ∘ e)
  have hinjP : Set.InjOn e P := by
    intro k hk k' hk' hkk
    by_contra hne'
    have hd := GreedySetPacking.isPacking_greedyPacking (req ∘ e) (bid ∘ e) hk hk' hne'
    obtain ⟨g, hg⟩ := hne (e k) (he k)
    exact disjoint_left.mp hd hg (show g ∈ req (e k') from hkk ▸ hg)
  have hW : (winners req bid order).toFinset = P.image e := by
    have hkey : rankKey req bid ∘ order.get =
        GreedySetPacking.sqrtDensityKey (req ∘ e) (bid ∘ e) :=
      rankKey_eq_sqrtDensityKey (req ∘ e) (b := bid ∘ e) fun k => hbid _ (he k)
    rw [winners_eq_map_greedyByList, hkey]
    ext x
    simp only [List.mem_toFinset, List.mem_map, mem_image, P, GreedySetPacking.greedyPacking,
      GreedySetPacking.greedyBy]
    rfl
  have hG : greedyWelfare req bid order = ∑ k ∈ P, bid (e k) := by
    rw [greedyWelfare, welfare, hW, sum_image hinjP]
  have hTw : welfare bid T = ∑ k ∈ T', bid (e k) := by
    rw [welfare, ← himT, sum_image hinjT]
  exact ⟨T', hpack, hTw, hG⟩

variable [Fintype G]

/-- With `m` goods, nonempty requests and nonnegative bids in `order`, every feasible set `T`
of bidders in `order` satisfies `welfare(T)² ≤ m · greedyWelfare²`. -/
theorem sq_welfare_le_card_mul_sq_greedyWelfare {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order)
    (hfeas : IsFeasible req T) (hne : ∀ i ∈ order, (req i).Nonempty)
    (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    welfare bid T ^ 2 ≤ Fintype.card G * greedyWelfare req bid order ^ 2 := by
  obtain ⟨T', hpack, hcomp, hgreedy⟩ := exists_positionPacking req bid order hT hfeas hne hbid
  rw [hcomp, hgreedy]
  exact GreedySetPacking.sq_sum_le_card_mul_sq_sum_greedyPacking (req ∘ order.get) (bid ∘ order.get)
    (fun k => hne _ (List.get_mem order k)) (fun k => hbid _ (List.get_mem order k)) hpack

/-- With `m` goods, nonempty requests and nonnegative real bids in `order`, every feasible set
of bidders from `order` has welfare at most `√m` times the greedy welfare (LOS Theorem 7.2). -/
theorem welfare_le_sqrt_card_mul_greedyWelfare (req : ι → Finset G) (bid : ι → ℝ)
    (order : List ι) {T : Finset ι} (hT : ∀ t ∈ T, t ∈ order) (hfeas : IsFeasible req T)
    (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    welfare bid T ≤ √(Fintype.card G : ℝ) * greedyWelfare req bid order := by
  obtain ⟨T', hpack, hcomp, hgreedy⟩ := exists_positionPacking req bid order hT hfeas hne hbid
  rw [hcomp, hgreedy]
  exact GreedySetPacking.sum_le_sqrt_card_mul_sum_greedyPacking (req ∘ order.get) (bid ∘ order.get)
    (fun k => hne _ (List.get_mem order k)) (fun k => hbid _ (List.get_mem order k)) hpack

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

/-- With `m` goods, nonempty requests and nonnegative bids in `order`, the squared optimal
welfare over that list is at most `m` times the squared greedy welfare. -/
theorem sq_optWelfare_le (hne : ∀ i ∈ order, (req i).Nonempty) (hbid : ∀ i ∈ order, 0 ≤ bid i) :
    optWelfare req bid order ^ 2 ≤ Fintype.card G * greedyWelfare req bid order ^ 2 := by
  obtain ⟨S, hS, hfeas, h⟩ := exists_optWelfare_eq req bid order
  rw [h]
  exact sq_welfare_le_card_mul_sq_greedyWelfare req bid order hS hfeas hne hbid

/-- For `m` goods, if all listed requests are nonempty and their real bids are nonnegative,
optimal welfare over the listed bidders is at most `√m` times greedy welfare. -/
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

/-- In `tightOrder m`, one bidder requests all `m ≥ 1` goods at bid `c ≥ 0` with `c² = m`.
It has priority over the `m` bidders who each bid `1` for a distinct singleton. The whole-bundle
bidder wins the tie and is the only greedy winner. -/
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

/-- In the market `tightReq m`, `tightBid c`, `tightOrder m`, a bidder offers `c` for all
`m ≥ 1` goods and has first priority. One other bidder per good offers `1` for that good alone.
If `c ≥ 0` and `c² = m`, those singleton bidders attain the optimal welfare `m`. -/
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

/-- On `m ≥ 1` goods, give first priority to a bid `c ≥ 0` for the whole bundle and let one
bidder per good bid `1` for its singleton (`tightReq m`, `tightBid c`, `tightOrder m`). If
`c² = m`, optimal welfare equals `c` times greedy welfare. -/
theorem tight_optWelfare_eq_mul (hm : 1 ≤ m) (hc : 0 ≤ c) (hcm : c ^ 2 = m) :
    optWelfare (tightReq m) (tightBid c) (tightOrder m) =
      c * greedyWelfare (tightReq m) (tightBid c) (tightOrder m) := by
  rw [tight_optWelfare hm hc hcm, tight_greedyWelfare hm hc hcm, ← sq, hcm]

/-- On `m ≥ 1` goods, give the first bidder all goods as its request and bid `√m`; give each
other bidder a distinct singleton request and bid `1`, one per good. Any factor `α` satisfying
`optWelfare ≤ α · greedyWelfare` on this market must satisfy `√m ≤ α`. -/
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
