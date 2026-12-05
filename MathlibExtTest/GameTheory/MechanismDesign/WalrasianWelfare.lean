/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.WalrasianWelfare
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-! Two items, `false` and `true`, and two bidders, `false` and `true`. -/

private theorem allBundles :
    (univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false, true}} := by decide

private theorem bundlesWith (j : Bool) :
    (univ.filter (j ∈ ·) : Finset (Finset Bool)) = {{j}, {false, true}} := by
  cases j <;> decide

private theorem sum_bundles (f : Finset Bool → ℝ) :
    ∑ S, f S = f ∅ + f {false} + f {true} + f {false, true} := by
  rw [allBundles, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  ring

private theorem sum_bidders (f : Bool → ℝ) : ∑ i, f i = f true + f false :=
  Fintype.sum_bool f

private theorem bundle_cases (S : Finset Bool) :
    S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
  have hS : S ∈ (univ : Finset (Finset Bool)) := mem_univ _
  rw [allBundles] at hS
  simpa only [mem_insert, mem_singleton] using hS

private theorem sum_bundlesWith (j : Bool) (f : Finset Bool → ℝ) :
    ∑ S ∈ univ.filter (j ∈ ·), f S = f {j} + f {false, true} := by
  rw [bundlesWith, sum_insert (by cases j <;> decide), sum_singleton]

/-! ### An equilibrium with an unsold free item

Only item `false` has value: `3` for bidder `false` and `2` for bidder `true`. Bidder `false`
buys it at price `5/2`; item `true` is unsold, so it must be free. -/

private def val (i : Bool) (S : Finset Bool) : ℝ :=
  if false ∈ S then (if i then 2 else 3) else 0

private def alloc (i : Bool) : Finset Bool := if i then ∅ else {false}

private noncomputable def price (j : Bool) : ℝ := if j then 0 else 5 / 2

private theorem alloc_disjoint : Set.univ.PairwiseDisjoint alloc := by
  intro i _ k _ hik
  cases i <;> cases k <;> simp_all [Function.onFun, alloc]

private theorem walrasian : IsWalrasian val alloc price where
  disjoint := alloc_disjoint
  price_nonneg j := by cases j <;> norm_num [price]
  demand i S := by
    rcases bundle_cases S with rfl | rfl | rfl | rfl <;> cases i <;>
      norm_num [val, alloc, price]
  unallocated_price_eq_zero j hj := by
    cases j
    · exact (hj false (by simp [alloc])).elim
    · rfl

/-- A genuinely fractional point: bidder `false` splits its weight between `{false}` and the
pair, bidder `true` between `{false}` and the worthless `{true}`; both bidders have slack. -/
private noncomputable def frac (i : Bool) (S : Finset Bool) : ℝ :=
  if i then (if true ∈ S then (if false ∈ S then 0 else 1 / 2) else
      (if false ∈ S then 1 / 4 else 0))
  else (if false ∈ S then (if true ∈ S then 1 / 4 else 1 / 2) else 0)

private theorem frac_feasible : frac ∈ (configurationLP val).primalFeasible := by
  refine (mem_primalFeasible_iff _ _).mpr ⟨fun i S => ?_, fun i => ?_, fun j => ?_⟩
  · unfold frac
    split_ifs <;> norm_num
  · cases i <;> norm_num [sum_bundles, frac]
  · cases j <;> norm_num [sum_bundlesWith, sum_bidders, frac]

private theorem frac_objective : (configurationLP val).primalObjective frac = 11 / 4 := by
  rw [primalObjective_eq_welfare, VCG.welfare, sum_bidders]
  norm_num [sum_bundles, frac, val]

-- Theorem 11.13 bounds the fractional competitor by the equilibrium welfare `3`.
example : (configurationLP val).primalObjective frac ≤ ∑ i, val i (alloc i) :=
  walrasian.primalObjective_le_of_normalized (fun i => by simp [val]) frac_feasible

private theorem welfare_alloc : ∑ i, val i (alloc i) = 3 := by
  norm_num [sum_bidders, val, alloc]

-- The bound is strict here.
example : (configurationLP val).primalObjective frac < ∑ i, val i (alloc i) := by
  rw [frac_objective, welfare_alloc]
  norm_num

/-- A second fractional point that attains the LP optimum, so the bound is tight off the
integral points. -/
private noncomputable def fracTight (i : Bool) (S : Finset Bool) : ℝ :=
  if i then 0 else (if false ∈ S then 1 / 2 else 0)

example : fracTight ∈ (configurationLP val).primalFeasible ∧
    (configurationLP val).primalObjective fracTight = ∑ i, val i (alloc i) := by
  refine ⟨(mem_primalFeasible_iff _ _).mpr ⟨fun i S => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
  · unfold fracTight
    split_ifs <;> norm_num
  · cases i <;> norm_num [sum_bundles, fracTight]
  · cases j <;> norm_num [sum_bundlesWith, sum_bidders, fracTight]
  · rw [welfare_alloc, primalObjective_eq_welfare, VCG.welfare, sum_bidders]
    norm_num [sum_bundles, fracTight, val]

-- The equilibrium welfare is the optimal value of the configuration LP.
example : IsGreatest ((configurationLP val).primalObjective '' (configurationLP val).primalFeasible)
    3 :=
  welfare_alloc ▸ walrasian.firstWelfareTheorem.2 (fun i => by simp [val])

-- The equilibrium utilities and prices form an optimal dual point.
example : ((fun i => val i (alloc i) - ∑ j ∈ alloc i, price j), price) ∈
      (configurationLP val).dualFeasible ∧
    (configurationLP val).dualObjective ((fun i => val i (alloc i) - ∑ j ∈ alloc i, price j),
      price) = 3 :=
  ⟨walrasian.mem_dualFeasible fun i => (by simp [val] : (0 : ℝ) ≤ val i ∅).trans
      (walrasian.le_utility i), walrasian.dualObjective_eq_sum.trans welfare_alloc⟩

-- The ordinary corollary: giving the valuable item to bidder `true` instead loses welfare.
example : ∑ i, val i ((fun k : Bool => if k then ({false} : Finset Bool) else {true}) i) ≤ 3 := by
  refine welfare_alloc ▸ walrasian.sum_le ?_
  intro i _ k _ hik
  cases i <;> cases k <;> simp_all [Function.onFun]

-- Shifting every value up by one keeps the equilibrium; `v i ∅ = 1` is not normalized but is
-- nonnegative, which is what the theorem needs.
example : (configurationLP (fun i S => val i S + 1)).primalObjective frac ≤ 5 := by
  have h : IsWalrasian (fun i S => val i S + 1) alloc price :=
    ⟨walrasian.disjoint, walrasian.price_nonneg,
      fun i S => by linarith [walrasian.demand i S], walrasian.unallocated_price_eq_zero⟩
  have hx : frac ∈ (configurationLP (fun i S => val i S + 1)).primalFeasible := frac_feasible
  have hle := h.primalObjective_le (fun i => by simp [val]) hx
  have hw : ∑ i, (val i (alloc i) + 1) = 5 := by norm_num [sum_bidders, val, alloc]
  exact hw ▸ hle

/-! ### Unsold items must be free

Pricing the unsold item `true` at `1` breaks only market clearing. Leaving both items unsold at
price `7/2` meets disjointness, nonnegativity and demand, but the welfare `0` is below the
fractional objective `11/4`: without market clearing there is no welfare certificate. -/

example : ¬ IsWalrasian val alloc (fun j => if j then 1 else 5 / 2) := by
  intro h
  have := h.unallocated_price_eq_zero true (fun i => by cases i <;> simp [alloc])
  norm_num at this

example : Set.univ.PairwiseDisjoint (fun _ : Bool => (∅ : Finset Bool)) ∧
    (∀ _ : Bool, (0 : ℝ) ≤ 7 / 2) ∧
    (∀ i S, val i S - ∑ _ ∈ S, (7 / 2 : ℝ) ≤ val i ∅ - ∑ _ ∈ (∅ : Finset Bool), (7 / 2 : ℝ)) ∧
    ¬ IsWalrasian val (fun _ => ∅) (fun _ => 7 / 2) ∧
    ¬ (configurationLP val).primalObjective frac ≤ ∑ i, val i ∅ := by
  refine ⟨fun i _ k _ _ => disjoint_empty_left _, fun _ => by norm_num, fun i S => ?_,
    fun h => ?_, ?_⟩
  · rcases bundle_cases S with rfl | rfl | rfl | rfl <;> cases i <;> norm_num [val]
  · have := h.unallocated_price_eq_zero false (fun _ => notMem_empty _)
    norm_num at this
  · rw [frac_objective]
    norm_num [val]

/-! ### A fractional competitor rules out every equilibrium

Bidder `false` values only the pair, at `3`; bidder `true` wants any one item, at `2`. Every
allocation has welfare at most `3`, while half of the pair for bidder `false` and half of each
single item for bidder `true` is LP feasible with objective `7/2`. By Theorem 11.13 there is
no Walrasian equilibrium. -/

private def gapVal (i : Bool) (S : Finset Bool) : ℝ :=
  if i then (if false ∈ S ∨ true ∈ S then 2 else 0)
  else (if false ∈ S ∧ true ∈ S then 3 else 0)

private noncomputable def gapFrac (i : Bool) (S : Finset Bool) : ℝ :=
  if i then (if false ∈ S then (if true ∈ S then 0 else 1 / 2) else
      (if true ∈ S then 1 / 2 else 0))
  else (if false ∈ S ∧ true ∈ S then 1 / 2 else 0)

private theorem gapFrac_feasible : gapFrac ∈ (configurationLP gapVal).primalFeasible := by
  refine (mem_primalFeasible_iff _ _).mpr ⟨fun i S => ?_, fun i => ?_, fun j => ?_⟩
  · unfold gapFrac
    split_ifs <;> norm_num
  · cases i <;> norm_num [sum_bundles, gapFrac]
  · cases j <;> norm_num [sum_bundlesWith, sum_bidders, gapFrac]

private theorem gapFrac_objective :
    (configurationLP gapVal).primalObjective gapFrac = 7 / 2 := by
  rw [primalObjective_eq_welfare, VCG.welfare, sum_bidders]
  norm_num [sum_bundles, gapFrac, gapVal]

private theorem gap_integral {B : Bool → Finset Bool} (hB : Set.univ.PairwiseDisjoint B) :
    ∑ i, gapVal i (B i) ≤ 3 := by
  rw [sum_bidders]
  by_cases h : false ∈ B false ∧ true ∈ B false
  · have hd := disjoint_left.mp (hB (Set.mem_univ false) (Set.mem_univ true) Bool.false_ne_true)
    have h0 := hd h.1
    have h1 := hd h.2
    simp [gapVal, h, h0, h1]
  · simp only [gapVal, h, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> norm_num

example : ¬ ∃ A p, IsWalrasian gapVal A p := by
  rintro ⟨A, p, h⟩
  have hle := h.primalObjective_le_of_normalized (fun i => by cases i <;> simp [gapVal])
    gapFrac_feasible
  rw [gapFrac_objective] at hle
  linarith [gap_integral h.disjoint]

/-! ### Negative empty values

With one bidder valuing every bundle at `-1`, the empty allocation at zero prices is Walrasian.
The zero fractional point leaves the bidder all its capacity and has objective `0`, above the
equilibrium welfare `-1`. Thus the fractional bound can fail when an empty-bundle value is
negative. The integral bound still holds: every allocation has welfare `-1`. -/

example : IsWalrasian (fun (_ : Unit) (_ : Finset Bool) => (-1 : ℝ)) (fun _ => ∅) (fun _ => 0) ∧
    (fun _ _ => 0) ∈ (configurationLP fun (_ : Unit) (_ : Finset Bool) => (-1 : ℝ)).primalFeasible ∧
    ¬ (configurationLP fun (_ : Unit) (_ : Finset Bool) => (-1 : ℝ)).primalObjective
      (fun _ _ => 0) ≤ ∑ _ : Unit, (-1 : ℝ) := by
  refine ⟨⟨fun i _ k _ _ => disjoint_empty_left _, fun _ => le_rfl, fun _ S => by simp,
    fun _ _ => rfl⟩, (mem_primalFeasible_iff _ _).mpr ⟨fun _ _ => le_rfl, fun _ => by simp,
    fun _ => by simp⟩, ?_⟩
  rw [primalObjective_eq_welfare, VCG.welfare]
  norm_num

example (B : Unit → Finset Bool) :
    ∑ i, (fun (_ : Unit) (_ : Finset Bool) => (-1 : ℝ)) i (B i) ≤ ∑ _ : Unit, (-1 : ℝ) :=
  (⟨fun i _ k _ _ => disjoint_empty_left _, fun _ => le_rfl, fun _ S => by simp,
    fun _ _ => rfl⟩ : IsWalrasian (fun (_ : Unit) (_ : Finset Bool) => (-1 : ℝ))
      (fun _ => ∅) (fun _ => 0)).firstWelfareTheorem.1 B
    (fun i _ k _ hik => (hik (Subsingleton.elim i k)).elim)

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
