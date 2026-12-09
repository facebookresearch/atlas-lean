/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.HoffmanCirculation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Gale's feasibility condition for transportation problems

Finitely many sources `i : I` have supplies `a i ≥ 0`, finitely many destinations `j : J` have
demands `d j ≥ 0`, with `∑ᵢ a i = ∑ⱼ d j`, and `E` is a finite set of allowed source–destination
pairs. A *shipment* is a nonnegative `x : I → J → ℝ` that vanishes off `E`, ships `a i` out of
every source and `d j` into every destination (`IsShipment`). Gale's condition asks that every set
`D` of destinations have demand at most the supply of its neighbours, the sources with an allowed
pair into `D` (`neighbors`).

## Main results

* `gale_transportation`: a shipment exists if and only if Gale's condition holds; under this
  condition, with integral supplies and demands, there is an integral shipment, and for any real
  costs the minimum cost over the shipments is attained at an integral shipment.

## Implementation notes

The transportation network has the vertices `I ⊕ J` and an arc `inl i → inr j` for every pair
`(i, j)`, with lower bound `0`, upper bound `∑ᵢ a i` on the allowed pairs and `0` on the others,
and net inflow `-a i` at source `i` and `d j` at destination `j`. Shipments are the bounded flows
of this network, so feasibility is Hoffman's theorem with prescribed net inflows
(`ArcNetwork.exists_boundedFlow_iff`), whose cut condition reduces to Gale's: a cut entered by an
allowed pair holds trivially, and any other cut contains the neighbours of its destinations.
The integral form `ArcNetwork.exists_int_boundedFlow` rounds every shipment `x` to an integral
shipment `g` with `⌊x⌋ ≤ g ≤ ⌈x⌉`. A shipment `x` of least cost exists by compactness, and
`x - t (g - x)` is still a shipment for a small `t > 0`, so the cost of `g` is at most that of
`x`.

## References

* D. Gale, *A theorem on flows in networks*, Pacific Journal of Mathematics 7 (1957),
  1073–1082, Section 2.
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of
  Amsterdam (2017), Section 4.5 (Theorems 4.6 and 4.7, Exercise 4.13), Section 8.2
  (Corollary 8.1a) and Section 8.4 (Theorem 8.4).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.Transportation

open Finset MathlibExt.Combinatorics.Graph.ArcNetwork

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

-- `x` is a shipment for the allowed pairs `E`, the supplies `a` and the demands `d`: it is
-- nonnegative, vanishes off `E`, ships `a i` out of every source and `d j` into every
-- destination.
def IsShipment (E : Finset (I × J)) (a : I → ℝ) (d : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, (i, j) ∉ E → x i j = 0) ∧ (∀ i, ∑ j, x i j = a i) ∧
    ∀ j, ∑ i, x i j = d j

-- The neighbours of a set `D` of destinations: the sources with an allowed pair into `D`.
def neighbors (E : Finset (I × J)) (D : Finset J) : Finset I :=
  univ.filter fun i => ∃ j ∈ D, (i, j) ∈ E

/-! ### The transportation network -/

-- The tail and the head of the arc of the pair `(i, j)`: from source `i` to destination `j`.
private def arcTail (p : I × J) : I ⊕ J := Sum.inl p.1

private def arcHead (p : I × J) : I ⊕ J := Sum.inr p.2

-- The net inflow: `-a i` at source `i` and `d j` at destination `j`.
private def inflow (a : I → ℝ) (d : J → ℝ) : I ⊕ J → ℝ := Sum.elim (fun i => -a i) d

-- The upper bound: the total supply on the allowed pairs, and `0` on the others.
private def cap (E : Finset (I × J)) (a : I → ℝ) (p : I × J) : ℝ :=
  if p ∈ E then ∑ i, a i else 0

omit [Fintype J] in
private theorem cap_nonneg {E : Finset (I × J)} {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (p : I × J) :
    0 ≤ cap E a p := by
  unfold cap
  split_ifs
  · exact sum_nonneg fun i _ => ha i
  · exact le_rfl

-- The net inflow at a source is minus the flow out of it.
private theorem mulVec_inl (f : I × J → ℝ) (i : I) :
    (incidenceMatrix arcTail arcHead).mulVec f (Sum.inl i) = -∑ j, f (i, j) := by
  rw [incidence_mulVec]
  simp only [arcTail, arcHead, Finset.sum_filter, Fintype.sum_prod_type, reduceCtorEq,
    ite_false, sum_const_zero, zero_sub, Sum.inl.injEq, neg_inj]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

-- The net inflow at a destination is the flow into it.
private theorem mulVec_inr (f : I × J → ℝ) (j : J) :
    (incidenceMatrix arcTail arcHead).mulVec f (Sum.inr j) = ∑ i, f (i, j) := by
  rw [incidence_mulVec]
  simp [arcTail, arcHead, Finset.sum_filter, Fintype.sum_prod_type]

-- A flow has the net inflow `inflow a d` exactly when it ships `a i` out of every source and
-- `d j` into every destination.
private theorem mulVec_eq_inflow_iff (a : I → ℝ) (d : J → ℝ) (x : I → J → ℝ) :
    (incidenceMatrix arcTail arcHead).mulVec (fun p => x p.1 p.2) = inflow a d ↔
      (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j = d j := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := congrFun h (Sum.inl i)
      rw [mulVec_inl] at this
      simp only [inflow, Sum.elim_inl] at this
      linarith
    · have := congrFun h (Sum.inr j)
      rwa [mulVec_inr] at this
  · rintro ⟨hr, hc⟩
    funext v
    cases v with
    | inl i => rw [mulVec_inl]; simp [inflow, hr]
    | inr j => rw [mulVec_inr]; simp [inflow, hc]

-- Shipments are the flows of the transportation network within the bounds `0` and `cap E a`.
private theorem isShipment_iff_isBoundedFlow {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (x : I → J → ℝ) :
    IsShipment E a d x ↔
      IsBoundedFlow arcTail arcHead 0 (cap E a) (inflow a d) (fun p => x p.1 p.2) := by
  constructor
  · rintro ⟨h0, hE, hr, hc⟩
    refine ⟨fun p => h0 p.1 p.2, fun p => ?_, (mulVec_eq_inflow_iff a d x).2 ⟨hr, hc⟩⟩
    change x p.1 p.2 ≤ cap E a p
    unfold cap
    split_ifs with hp
    · calc x p.1 p.2 ≤ ∑ j, x p.1 j := single_le_sum (fun j _ => h0 p.1 j) (mem_univ p.2)
        _ = a p.1 := hr p.1
        _ ≤ ∑ i, a i := single_le_sum (fun i _ => ha i) (mem_univ p.1)
    · exact (hE p.1 p.2 hp).le
  · rintro ⟨h0, hc, hm⟩
    obtain ⟨hr, hcol⟩ := (mulVec_eq_inflow_iff a d x).1 hm
    refine ⟨fun i j => h0 (i, j), fun i j hij => le_antisymm ?_ (h0 (i, j)), hr, hcol⟩
    simpa [cap, hij] using hc (i, j)

/-! ### Gale's condition -/

-- Gale's condition is necessary: the demand of `D` is shipped from the neighbours of `D`.
private theorem le_of_isShipment {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ} {x : I → J → ℝ}
    (hx : IsShipment E a d x) (D : Finset J) :
    ∑ j ∈ D, d j ≤ ∑ i ∈ neighbors E D, a i := by
  obtain ⟨h0, hE, hr, hc⟩ := hx
  calc ∑ j ∈ D, d j = ∑ j ∈ D, ∑ i ∈ neighbors E D, x i j := by
        refine sum_congr rfl fun j hj => ?_
        rw [← hc j]
        refine (sum_subset (subset_univ _) fun i _ hi => hE i j fun hij => hi ?_).symm
        simp only [neighbors, mem_filter, mem_univ, true_and]
        exact ⟨j, hj, hij⟩
    _ = ∑ i ∈ neighbors E D, ∑ j ∈ D, x i j := sum_comm
    _ ≤ ∑ i ∈ neighbors E D, ∑ j, x i j := sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h0 i j
    _ = ∑ i ∈ neighbors E D, a i := sum_congr rfl fun i _ => hr i

-- Gale's condition gives the cut condition of Hoffman's theorem for the transportation network.
private theorem cut_le {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ i, a i = ∑ j, d j)
    (hG : ∀ D : Finset J, ∑ j ∈ D, d j ≤ ∑ i ∈ neighbors E D, a i) (X : Finset (I ⊕ J)) :
    ∑ v ∈ X, inflow a d v ≤ (∑ e ∈ enteringArcs arcTail arcHead X, cap E a e) -
      ∑ e ∈ leavingArcs arcTail arcHead X, (0 : I × J → ℝ) e := by
  set S := univ.filter fun i => Sum.inl i ∈ X with hS
  set D := univ.filter fun j => Sum.inr j ∈ X with hD
  have hX : ∑ v ∈ X, inflow a d v = ∑ j ∈ D, d j - ∑ i ∈ S, a i := by
    have h1 : ∑ v ∈ X, inflow a d v = ∑ v, if v ∈ X then inflow a d v else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    have hl : ∑ i : I, (if (Sum.inl i : I ⊕ J) ∈ X then inflow a d (Sum.inl i) else 0) =
        -∑ i ∈ S, a i := by
      rw [hS, Finset.sum_filter, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [inflow]
    have hr : ∑ j : J, (if (Sum.inr j : I ⊕ J) ∈ X then inflow a d (Sum.inr j) else 0) =
        ∑ j ∈ D, d j := by
      rw [hD, Finset.sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [inflow]
    rw [h1, Fintype.sum_sum_type, hl, hr]
    ring
  have hent0 : 0 ≤ ∑ e ∈ enteringArcs arcTail arcHead X, cap E a e :=
    sum_nonneg fun e _ => cap_nonneg ha e
  simp only [Pi.zero_apply, sum_const_zero, sub_zero]
  rw [hX]
  have hS0 : 0 ≤ ∑ i ∈ S, a i := sum_nonneg fun i _ => ha i
  by_cases hent : ∃ p ∈ E, Sum.inl p.1 ∉ X ∧ Sum.inr p.2 ∈ X
  · -- an allowed pair enters the cut: its bound is the total supply
    obtain ⟨p, hpE, hp1, hp2⟩ := hent
    have hmem : p ∈ enteringArcs arcTail arcHead X := by
      simp only [enteringArcs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp1, hp2⟩
    have hge : ∑ i, a i ≤ ∑ e ∈ enteringArcs arcTail arcHead X, cap E a e := by
      have := single_le_sum (f := cap E a) (fun e _ => cap_nonneg ha e) hmem
      simpa [cap, hpE] using this
    have hDle : ∑ j ∈ D, d j ≤ ∑ j, d j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hd j
    linarith
  · -- no allowed pair enters the cut: the neighbours of its destinations lie in it
    push Not at hent
    have hsub : neighbors E D ⊆ S := by
      intro i hi
      simp only [neighbors, mem_filter, mem_univ, true_and] at hi
      obtain ⟨j, hjD, hijE⟩ := hi
      simp only [hS, mem_filter, mem_univ, true_and]
      by_contra hiX
      exact hent (i, j) hijE hiX (by simpa [hD] using hjD)
    have h1 := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ha i
    have h2 := hG D
    linarith

/-! ### Integral shipments -/

-- With integral supplies and demands, every shipment `x` rounds to an integral shipment `g` with
-- `⌊x⌋ ≤ g ≤ ⌈x⌉`.
omit [DecidableEq I] [DecidableEq J] in
private theorem exists_int_rounding {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ}
    (aZ : I → ℤ) (dZ : J → ℤ) (haZ : ∀ i, (aZ i : ℝ) = a i) (hdZ : ∀ j, (dZ j : ℝ) = d j)
    {x : I → J → ℝ} (hx : IsShipment E a d x) :
    ∃ g : I → J → ℤ, IsShipment E a d (fun i j => (g i j : ℝ)) ∧
      ∀ i j, (⌊x i j⌋ : ℝ) ≤ g i j ∧ (g i j : ℝ) ≤ ⌈x i j⌉ := by
  classical
  obtain ⟨h0, hE, hr, hc⟩ := hx
  have hinflow : (fun v => ((Sum.elim (fun i => -aZ i) dZ v : ℤ) : ℝ)) = inflow a d := by
    funext v
    cases v <;> simp [inflow, haZ, hdZ]
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_int_boundedFlow arcTail arcHead
    (fun p => ⌊x p.1 p.2⌋) (fun p => ⌈x p.1 p.2⌉) (Sum.elim (fun i => -aZ i) dZ)
    ⟨fun p => x p.1 p.2, fun p => Int.floor_le _, fun p => Int.le_ceil _,
      by rw [hinflow]; exact (mulVec_eq_inflow_iff a d x).2 ⟨hr, hc⟩⟩
  rw [hinflow] at hg3
  obtain ⟨hgr, hgc⟩ := (mulVec_eq_inflow_iff a d fun i j => (g (i, j) : ℝ)).1 hg3
  refine ⟨fun i j => g (i, j), ⟨fun i j => ?_, fun i j hij => ?_, hgr, hgc⟩,
    fun i j => ⟨hg1 (i, j), hg2 (i, j)⟩⟩
  · exact (Int.cast_nonneg (Int.floor_nonneg.2 (h0 i j))).trans (hg1 (i, j))
  · have h1 := hg1 (i, j)
    have h2 := hg2 (i, j)
    simp only [hE i j hij, Int.floor_zero, Int.ceil_zero, Int.cast_zero] at h1 h2
    exact le_antisymm h2 h1

/-! ### Shipments of least cost -/

-- The cost `∑ᵢ ∑ⱼ c i j * x i j` of `x` for the costs `c`.
private def cost (c x : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * x i j

-- When a shipment exists, some shipment has the least cost: the shipments form a compact set.
omit [DecidableEq I] [DecidableEq J] in
private theorem exists_le_cost {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hfeas : ∃ x, IsShipment E a d x) (c : I → J → ℝ) :
    ∃ x, IsShipment E a d x ∧ ∀ y, IsShipment E a d y → cost c x ≤ cost c y := by
  have hcoord (i : I) (j : J) : Continuous fun x : I → J → ℝ => x i j := by fun_prop
  have hsub : {x : I → J → ℝ | IsShipment E a d x} ⊆ Set.Icc 0 fun _ _ => ∑ i, a i := by
    rintro x ⟨h0, -, hr, -⟩
    refine ⟨fun i j => h0 i j, fun i j => ?_⟩
    calc x i j ≤ ∑ j', x i j' := single_le_sum (fun j' _ => h0 i j') (mem_univ j)
      _ = a i := hr i
      _ ≤ ∑ i', a i' := single_le_sum (fun i' _ => ha i') (mem_univ i)
  have hclosed : IsClosed {x : I → J → ℝ | IsShipment E a d x} := by
    simp only [IsShipment, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (hcoord i j)).inter ((isClosed_iInter fun i =>
        isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (hcoord i j) continuous_const).inter ((isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun j _ => hcoord i j) continuous_const).inter
        (isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum _ fun i _ => hcoord i j) continuous_const)))
  have hK := (isCompact_Icc (a := (0 : I → J → ℝ)) (b := fun _ _ => ∑ i, a i)).of_isClosed_subset
    hclosed hsub
  have hcont : Continuous fun x : I → J → ℝ => cost c x := by
    unfold cost
    fun_prop
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hfeas hcont.continuousOn
  exact ⟨x, hx, fun y hy => hmin hy⟩

-- With integral supplies and demands, the rounding of a shipment of least cost is an integral
-- shipment of least cost.
omit [DecidableEq I] [DecidableEq J] in
private theorem exists_int_le_cost {E : Finset (I × J)} {a : I → ℝ} {d : J → ℝ}
    (ha : ∀ i, 0 ≤ a i) (aZ : I → ℤ) (dZ : J → ℤ) (haZ : ∀ i, (aZ i : ℝ) = a i)
    (hdZ : ∀ j, (dZ j : ℝ) = d j) (hfeas : ∃ x, IsShipment E a d x) (c : I → J → ℝ) :
    ∃ z : I → J → ℤ, IsShipment E a d (fun i j => (z i j : ℝ)) ∧
      ∀ y, IsShipment E a d y → cost c (fun i j => (z i j : ℝ)) ≤ cost c y := by
  classical
  obtain ⟨x, hx, hopt⟩ := exists_le_cost ha hfeas c
  obtain ⟨g, hg, hbox⟩ := exists_int_rounding aZ dZ haZ hdZ hx
  refine ⟨g, hg, fun y hy => le_trans ?_ (hopt y hy)⟩
  obtain ⟨h0, hE, hr, hc⟩ := hx
  obtain ⟨-, hgE, hgr, hgc⟩ := hg
  simp only at hgE hgr hgc
  have hle1 (i : I) (j : J) : (g i j : ℝ) - x i j ≤ 1 := by
    have h1 := (hbox i j).2
    have h2 := Int.ceil_lt_add_one (x i j)
    linarith
  have hzero (i : I) (j : J) (hx0 : x i j = 0) : (g i j : ℝ) = 0 := by
    have h1 := (hbox i j).1
    have h2 := (hbox i j).2
    simp only [hx0, Int.floor_zero, Int.ceil_zero, Int.cast_zero] at h1 h2
    exact le_antisymm h2 h1
  set s := univ.filter fun p : I × J => 0 < x p.1 p.2 with hs_def
  rcases s.eq_empty_or_nonempty with hs | hs
  · -- `x = 0`, so `g = x`
    have hx0 (i : I) (j : J) : x i j = 0 := by
      by_contra hne
      have hmem : (i, j) ∈ s := by
        simp only [hs_def, mem_filter, mem_univ, true_and]
        exact lt_of_le_of_ne (h0 i j) (Ne.symm hne)
      simp [hs] at hmem
    unfold cost
    refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    simp only [hzero i j (hx0 i j), hx0 i j]
  · -- move from `x` away from `g` by the least positive entry of `x`
    set t := s.inf' hs fun p => x p.1 p.2 with ht_def
    have ht : 0 < t := (lt_inf'_iff hs).2 fun p hp => (mem_filter.1 hp).2
    have hy : IsShipment E a d fun i j => x i j - t * (g i j - x i j) := by
      refine ⟨fun i j => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
      · change 0 ≤ x i j - t * ((g i j : ℝ) - x i j)
        rcases (h0 i j).eq_or_lt with hx0 | hpos
        · rw [hzero i j hx0.symm, ← hx0]
          simp
        · have hmem : (i, j) ∈ s := by
            rw [hs_def, mem_filter]
            exact ⟨mem_univ _, hpos⟩
          have htle : t ≤ x i j := inf'_le _ hmem
          have := hle1 i j
          nlinarith
      · change x i j - t * ((g i j : ℝ) - x i j) = 0
        rw [hE i j hij, hgE i j hij]
        ring
      · change ∑ j, (x i j - t * ((g i j : ℝ) - x i j)) = a i
        rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hr i, hgr i, sub_self, mul_zero,
          sub_zero]
      · change ∑ i, (x i j - t * ((g i j : ℝ) - x i j)) = d j
        rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hc j, hgc j, sub_self, mul_zero,
          sub_zero]
    have hcost : cost c (fun i j => x i j - t * (g i j - x i j)) =
        cost c x - t * (cost c (fun i j => (g i j : ℝ)) - cost c x) := by
      simp only [cost, mul_sub, sum_sub_distrib, mul_sum]
      refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_) <;>
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have := hopt _ hy
    rw [hcost] at this
    nlinarith

/-! ### Gale's theorem -/

/-- **Gale's feasibility condition for transportation problems.** Let finitely many sources `i`
have supplies `a i ≥ 0` and finitely many destinations `j` have demands `d j ≥ 0`, with
`∑ᵢ a i = ∑ⱼ d j`, and let `E` be a set of allowed source–destination pairs. Call `x` a shipment
if `x i j ≥ 0` for all `i` and `j`, `x i j = 0` for `(i, j) ∉ E`, `∑ⱼ x i j = a i` for every
source `i` and `∑ᵢ x i j = d j` for every destination `j`. Then:
1. a shipment exists if and only if every set `D` of destinations satisfies
   `∑_{j ∈ D} d j ≤ ∑_{i ∈ N(D)} a i`, where `N(D)` is the set of sources with an allowed pair
   into `D`;
2. if these inequalities hold and every supply and demand is an integer, there is a shipment with
   integer values, and for any real costs `c i j` the minimum of `∑ᵢ ∑ⱼ c i j * x i j` over the
   shipments `x` is attained at a shipment with integer values.

Source: D. Gale, *A theorem on flows in networks*, Pacific Journal of Mathematics 7 (1957),
1073–1082, Section 2, the Feasibility Theorem and the remark after its proof (integral demands
and capacities give an integral flow), for the network of allowed pairs with unbounded
capacities (item 1 and the integral shipment of item 2); A. Schrijver, *A Course in Combinatorial
Optimization*, lecture notes, CWI and University of Amsterdam (2017), Section 8.2,
Corollary 8.1a, with Section 8.4, Theorem 8.4 (the integral minimum of item 2); derived here: the
condition over sets of destinations. -/
theorem gale_transportation (E : Finset (I × J)) (a : I → ℝ) (d : J → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ i, a i = ∑ j, d j) :
    ((∃ x, IsShipment E a d x) ↔
        ∀ D : Finset J, ∑ j ∈ D, d j ≤ ∑ i ∈ neighbors E D, a i) ∧
      ((∀ D : Finset J, ∑ j ∈ D, d j ≤ ∑ i ∈ neighbors E D, a i) →
        (∀ i, ∃ k : ℤ, (k : ℝ) = a i) → (∀ j, ∃ k : ℤ, (k : ℝ) = d j) →
        (∃ z : I → J → ℤ, IsShipment E a d fun i j => (z i j : ℝ)) ∧
          ∀ c : I → J → ℝ, ∃ z : I → J → ℤ, IsShipment E a d (fun i j => (z i j : ℝ)) ∧
            ∀ y, IsShipment E a d y →
              ∑ i, ∑ j, c i j * (z i j : ℝ) ≤ ∑ i, ∑ j, c i j * y i j) := by
  have hiff : (∃ x, IsShipment E a d x) ↔
      ∀ D : Finset J, ∑ j ∈ D, d j ≤ ∑ i ∈ neighbors E D, a i := by
    refine ⟨fun ⟨x, hx⟩ D => le_of_isShipment hx D, fun hG => ?_⟩
    have hb : ∑ v, inflow a d v = 0 := by
      simp [inflow, Fintype.sum_sum_type, hsum]
    obtain ⟨f, hf⟩ := (exists_boundedFlow_iff arcTail arcHead 0 (cap E a) (inflow a d)
      (fun p => cap_nonneg ha p) hb).2 (cut_le ha hd hsum hG)
    exact ⟨fun i j => f (i, j), (isShipment_iff_isBoundedFlow ha _).2 hf⟩
  refine ⟨hiff, fun hG haZ hdZ => ?_⟩
  choose aZ haZ using haZ
  choose dZ hdZ using hdZ
  obtain ⟨x, hx⟩ := hiff.2 hG
  refine ⟨?_, fun c => exists_int_le_cost ha aZ dZ haZ hdZ ⟨x, hx⟩ c⟩
  obtain ⟨g, hg, -⟩ := exists_int_rounding aZ dZ haZ hdZ hx
  exact ⟨g, hg⟩

end MathlibExt.Combinatorics.Graph.Transportation
