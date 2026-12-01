/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import MathlibExt.Topology.FixedPoint.BrouwerConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Constructions
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

@[expose] public section

namespace MathlibExt.GameTheory.NashEquilibriumWanted

/-! # Nash equilibrium existence for finite games

Records existence of mixed-strategy Nash equilibria for finite normal-form games.
-/

/-- A mixed strategy is a nonnegative probability vector summing to one. -/
def IsMixedStrategy {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ σ a) ∧ ∑ a : α, σ a = 1

/-- Expected payoff to player `p` under mixed profile `σ`. -/
def expectedPayoff {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) : ℝ :=
  ∑ a : (q : Player) → Action q, (∏ q : Player, σ q (a q)) * payoff p a

/-- `σ` is a Nash equilibrium when each `σ p` is mixed and no player can increase
expected payoff by a unilateral mixed deviation. -/
def IsNashEquilibrium {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) : Prop :=
  (∀ p, IsMixedStrategy (σ p)) ∧
    ∀ (p : Player) (σ' : (q : Player) → Action q → ℝ),
      (∀ q, IsMixedStrategy (σ' q)) →
      (∀ q, q ≠ p → σ' q = σ q) →
      expectedPayoff payoff σ' p ≤ expectedPayoff payoff σ p

/-- Deviation payoff `D(σ, p, a)`: expected payoff contribution when `p` plays `a`. -/
private noncomputable def nashDev {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) (a : Action p) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => b p = a),
    (∏ q ∈ Finset.univ.erase p, σ q (b q)) * payoff p b

/-- Expected payoff is linear in `σ p` with coefficients `D`. -/
private theorem nash_exp_eq_sum_mul_dev {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) :
    expectedPayoff payoff σ p = ∑ a, σ p a * nashDev payoff σ p a := by
  classical
  unfold expectedPayoff nashDev
  have hprod : ∀ b : (q : Player) → Action q,
      (∏ q : Player, σ q (b q)) * payoff p b
        = σ p (b p) * ((∏ q ∈ Finset.univ.erase p, σ q (b q)) * payoff p b) := by
    intro b
    have h := Finset.mul_prod_erase Finset.univ (fun q => σ q (b q)) (Finset.mem_univ p)
    rw [← h]
    ring
  have hsum : (∑ b : (q : Player) → Action q,
      (∏ q : Player, σ q (b q)) * payoff p b)
      = ∑ b : (q : Player) → Action q,
        σ p (b p) * ((∏ q ∈ Finset.univ.erase p, σ q (b q)) * payoff p b) :=
    Finset.sum_congr rfl (fun b _ => hprod b)
  rw [hsum]
  have hfib := Finset.sum_fiberwise Finset.univ (fun b : (q : Player) → Action q => b p)
    (fun b => σ p (b p) * ((∏ q ∈ Finset.univ.erase p, σ q (b q)) * payoff p b))
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_filter] at hb
  rw [hb.2]

/-- `D` does not depend on `σ p`. -/
private theorem nashDev_congr_off {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ σ' : (p : Player) → Action p → ℝ) (p : Player)
    (h : ∀ q, q ≠ p → σ' q = σ q) (a : Action p) :
    nashDev payoff σ' p a = nashDev payoff σ p a := by
  classical
  unfold nashDev
  apply Finset.sum_congr rfl
  intro b _
  have hprod : (∏ q ∈ Finset.univ.erase p, σ' q (b q))
      = ∏ q ∈ Finset.univ.erase p, σ q (b q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [Finset.mem_erase] at hq
    rw [h q hq.1]
  rw [hprod]

/-- Coordinate evaluation is continuous. -/
private theorem nash_cont_coord {Player : Type*} {Action : Player → Type*}
    (q : Player) (b : (q : Player) → Action q) :
    Continuous (fun σ : (p : Player) → Action p → ℝ => σ q (b q)) :=
  (continuous_apply (b q)).comp (continuous_apply q)

/-- Deviation payoff is continuous in the profile. -/
private theorem nash_cont_dev {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (p : Player) (a : Action p) :
    Continuous (fun σ : (p : Player) → Action p → ℝ => nashDev payoff σ p a) := by
  classical
  unfold nashDev
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro q _
  exact nash_cont_coord q b

/-- Expected payoff is continuous in the profile. -/
private theorem nash_cont_exp {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (p : Player) :
    Continuous (fun σ : (p : Player) → Action p → ℝ => expectedPayoff payoff σ p) := by
  classical
  unfold expectedPayoff
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul _ continuous_const
  have hprod : Continuous (fun σ : (p : Player) → Action p → ℝ =>
      ∏ q ∈ (Finset.univ : Finset Player), σ q (b q)) := by
    apply continuous_finsetProd
    intro q _
    exact nash_cont_coord q b
  have heq : (fun σ : (p : Player) → Action p → ℝ => ∏ q : Player, σ q (b q))
      = (fun σ : (p : Player) → Action p → ℝ =>
        ∏ q ∈ (Finset.univ : Finset Player), σ q (b q)) := by
    funext σ
    rfl
  rw [heq]
  exact hprod

/-- Gain function. -/
private noncomputable def nashGain {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) (a : Action p) : ℝ :=
  max 0 (nashDev payoff σ p a - expectedPayoff payoff σ p)

/-- Gain is continuous in the profile. -/
private theorem nash_cont_gain {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (p : Player) (a : Action p) :
    Continuous (fun σ : (p : Player) → Action p → ℝ => nashGain payoff σ p a) := by
  unfold nashGain
  exact continuous_const.max ((nash_cont_dev payoff p a).sub (nash_cont_exp payoff p))

/-- The Nash map. -/
private noncomputable def nashMap {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) (a : Action p) : ℝ :=
  (σ p a + nashGain payoff σ p a) / (1 + ∑ b, nashGain payoff σ p b)

/-- The set of mixed profiles. -/
private def nashSet {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    Set ((p : Player) → Action p → ℝ) :=
  {σ | ∀ p, IsMixedStrategy (σ p)}

/-- Gains are nonnegative. -/
private theorem nashGain_nonneg {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) (a : Action p) :
    0 ≤ nashGain payoff σ p a :=
  le_max_left _ _

/-- Nash denominator is positive. -/
private theorem nashDenom_pos {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) :
    0 < 1 + ∑ b, nashGain payoff σ p b := by
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Action p)))
    (f := fun b => nashGain payoff σ p b)
    (fun b _ => nashGain_nonneg payoff σ p b)
  linarith

/-- Nash denominator is nonzero. -/
private theorem nashDenom_ne {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (p : Player) :
    1 + ∑ b, nashGain payoff σ p b ≠ 0 :=
  ne_of_gt (nashDenom_pos payoff σ p)

/-- The Nash map is continuous. -/
private theorem nashMap_cont {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ) :
    Continuous (nashMap payoff) := by
  apply continuous_pi
  intro p
  apply continuous_pi
  intro a
  unfold nashMap
  apply Continuous.div
  · have hcoord : Continuous (fun σ : (p : Player) → Action p → ℝ => σ p a) :=
      (continuous_apply a).comp (continuous_apply p)
    exact hcoord.add (nash_cont_gain payoff p a)
  · exact continuous_const.add (continuous_finsetSum _ (fun b _ => nash_cont_gain payoff p b))
  · exact fun σ => nashDenom_ne payoff σ p

/-- The Nash map preserves mixed profiles. -/
private theorem nashMap_mem {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (hmem : σ ∈ nashSet) :
    nashMap payoff σ ∈ nashSet := by
  classical
  change ∀ p, IsMixedStrategy (nashMap payoff σ p)
  intro p
  have hσ := hmem p
  have hnn : ∀ a : Action p, 0 ≤ σ p a := hσ.1
  have hsum1 : ∑ a : Action p, σ p a = 1 := hσ.2
  have hdenom_pos := nashDenom_pos payoff σ p
  have hdenom_ne := nashDenom_ne payoff σ p
  have hdenom_nn : 0 ≤ 1 + ∑ b, nashGain payoff σ p b := le_of_lt hdenom_pos
  constructor
  · intro a
    unfold nashMap
    apply div_nonneg _ hdenom_nn
    exact add_nonneg (hnn a) (nashGain_nonneg payoff σ p a)
  · show ∑ a : Action p, nashMap payoff σ p a = 1
    have hnum : (∑ a : Action p, (σ p a + nashGain payoff σ p a))
        = 1 + ∑ b, nashGain payoff σ p b := by
      rw [Finset.sum_add_distrib, hsum1]
    unfold nashMap
    rw [← Finset.sum_div, hnum, div_self hdenom_ne]

/-- Dirac profile: each player plays one fixed action with probability 1. -/
private noncomputable def nashDirac {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    (p : Player) → Action p → ℝ :=
  fun p a => if a = Classical.arbitrary (Action p) then 1 else 0

/-- `S` is nonempty. -/
private theorem nashSet_nonempty {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    (nashSet : Set ((p : Player) → Action p → ℝ)).Nonempty := by
  classical
  refine ⟨nashDirac, fun p => ?_⟩
  constructor
  · intro a
    unfold nashDirac
    split_ifs with h <;> norm_num
  · change ∑ a : Action p, (if a = Classical.arbitrary (Action p) then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp

/-- `S` is closed. -/
private theorem nashSet_isClosed {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    IsClosed (nashSet : Set ((p : Player) → Action p → ℝ)) := by
  classical
  have hset : (nashSet : Set ((p : Player) → Action p → ℝ))
      = ⋂ p, ((⋂ a, {σ : (p : Player) → Action p → ℝ | 0 ≤ σ p a})
        ∩ {σ : (p : Player) → Action p → ℝ | ∑ a : Action p, σ p a = 1}) := by
    ext σ
    simp [nashSet, IsMixedStrategy, Set.mem_iInter, Set.mem_inter_iff]
  rw [hset]
  apply isClosed_iInter
  intro p
  apply IsClosed.inter
  · apply isClosed_iInter
    intro a
    exact isClosed_le continuous_const
      ((continuous_apply a).comp (continuous_apply p))
  · apply isClosed_eq
    · exact continuous_finsetSum _ (fun a _ => ((continuous_apply a).comp (continuous_apply p)))
    · exact continuous_const

/-- `S` is compact. -/
private theorem nashSet_isCompact {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    IsCompact (nashSet : Set ((p : Player) → Action p → ℝ)) := by
  classical
  have hcompact : IsCompact
      (Set.pi Set.univ (fun p : Player =>
        Set.pi Set.univ (fun _ : Action p => Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi (fun p => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply IsCompact.of_isClosed_subset hcompact nashSet_isClosed
  intro σ hσ p _ a _
  have hmix := hσ p
  have hnn : ∀ b : Action p, 0 ≤ σ p b := hmix.1
  have hsum1 : ∑ b : Action p, σ p b = 1 := hmix.2
  have hle : σ p a ≤ 1 := by
    calc σ p a ≤ ∑ b : Action p, σ p b :=
          Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
      _ = 1 := hsum1
  exact Set.mem_Icc.mpr ⟨hnn a, hle⟩

/-- `S` is convex. -/
private theorem nashSet_convex {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)] :
    Convex ℝ (nashSet : Set ((p : Player) → Action p → ℝ)) := by
  classical
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) ∈ nashSet
  intro p
  have hx_p := hx p
  have hy_p := hy p
  constructor
  · intro c
    have hxc : 0 ≤ x p c := hx_p.1 c
    have hyc : 0 ≤ y p c := hy_p.1 c
    have hsmul : (a • x + b • y) p c = a * x p c + b * y p c := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsmul]
    exact add_nonneg (mul_nonneg ha hxc) (mul_nonneg hb hyc)
  · have hx1 : ∑ c : Action p, x p c = 1 := hx_p.2
    have hy1 : ∑ c : Action p, y p c = 1 := hy_p.2
    have hsum : (∑ c : Action p, (a • x + b • y) p c)
        = a * (∑ c : Action p, x p c) + b * (∑ c : Action p, y p c) := by
      have heq : ∀ c : Action p, (a • x + b • y) p c = a * x p c + b * y p c := by
        intro c
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun c _ => heq c)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum, hx1, hy1]
    calc a * 1 + b * 1 = a + b := by rw [mul_one, mul_one]
      _ = 1 := hab

/-- Fixed points satisfy the pure-deviation inequalities. -/
private theorem nash_fix_le {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ) (hmem : σ ∈ nashSet)
    (hfix : nashMap payoff σ = σ) (p : Player) (a : Action p) :
    nashDev payoff σ p a ≤ expectedPayoff payoff σ p := by
  classical
  have hmix : IsMixedStrategy (σ p) := hmem p
  have hnn : ∀ b : Action p, 0 ≤ σ p b := hmix.1
  have hsum1 : ∑ b : Action p, σ p b = 1 := hmix.2
  have hexp := nash_exp_eq_sum_mul_dev payoff σ p
  have hsum_zero :
      ∑ b : Action p, σ p b * (nashDev payoff σ p b - expectedPayoff payoff σ p)
        = 0 := by
    have h1 :
        (∑ b : Action p, σ p b * (nashDev payoff σ p b - expectedPayoff payoff σ p))
        = (∑ b : Action p, σ p b * nashDev payoff σ p b)
          - ∑ b : Action p, σ p b * expectedPayoff payoff σ p := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_sub]
    rw [h1, ← hexp, ← Finset.sum_mul, hsum1, one_mul, sub_self]
  have hpos_exists : ∃ a₀ : Action p,
      0 < σ p a₀ ∧ nashDev payoff σ p a₀ - expectedPayoff payoff σ p ≤ 0 := by
    by_contra hcon
    have hgt : ∀ b : Action p, 0 < σ p b →
        0 < nashDev payoff σ p b - expectedPayoff payoff σ p := by
      intro b hb
      apply lt_of_not_ge
      intro hle
      exact hcon ⟨b, hb, hle⟩
    have hnn_term : ∀ b ∈ (Finset.univ : Finset (Action p)),
        0 ≤ σ p b * (nashDev payoff σ p b - expectedPayoff payoff σ p) := by
      intro b _
      by_cases hb : σ p b = 0
      · rw [hb, zero_mul]
      · have hpos : 0 < σ p b := lt_of_le_of_ne' (hnn b) hb
        exact le_of_lt (mul_pos hpos (hgt b hpos))
    have hne_sum : ∑ b : Action p, σ p b ≠ 0 := by
      rw [hsum1]
      exact one_ne_zero
    obtain ⟨a₀, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    have hpos0 : 0 < σ p a₀ := lt_of_le_of_ne' (hnn a₀) hne
    have hpos_term : 0 < σ p a₀ * (nashDev payoff σ p a₀ - expectedPayoff payoff σ p) :=
      mul_pos hpos0 (hgt a₀ hpos0)
    have hsum_pos := Finset.sum_pos' hnn_term ⟨a₀, Finset.mem_univ a₀, hpos_term⟩
    rw [hsum_zero] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨a₀, hpos0, hle0⟩ := hpos_exists
  have hgain0 : nashGain payoff σ p a₀ = 0 := by
    unfold nashGain
    exact max_eq_left hle0
  have hcoord : nashMap payoff σ p a₀ = σ p a₀ := congrFun (congrFun hfix p) a₀
  have hdenom_pos := nashDenom_pos payoff σ p
  have hdenom_ne := nashDenom_ne payoff σ p
  have heq : σ p a₀ / (1 + ∑ b, nashGain payoff σ p b) = σ p a₀ := by
    have h := hcoord
    unfold nashMap at h
    rw [hgain0, add_zero] at h
    exact h
  have hG : (∑ b, nashGain payoff σ p b) = 0 := by
    have hσne : σ p a₀ ≠ 0 := ne_of_gt hpos0
    rw [div_eq_iff hdenom_ne] at heq
    have hmul : σ p a₀ * 1 = σ p a₀ * (1 + ∑ b, nashGain payoff σ p b) := by
      rw [mul_one]
      exact heq
    have h1eq : (1 : ℝ) = 1 + ∑ b, nashGain payoff σ p b :=
      mul_left_cancel₀ hσne hmul
    linarith
  have hall : ∀ b ∈ (Finset.univ : Finset (Action p)), nashGain payoff σ p b = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => nashGain_nonneg payoff σ p b)).mp hG
    exact h
  have hg0 : nashGain payoff σ p a = 0 := hall a (Finset.mem_univ a)
  unfold nashGain at hg0
  have hle : nashDev payoff σ p a - expectedPayoff payoff σ p ≤ 0 :=
    max_eq_left_iff.mp hg0
  linarith

/-- Pure-deviation criterion. -/
private theorem nash_pure_crit {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ)
    (σ : (p : Player) → Action p → ℝ)
    (hmix : ∀ p, IsMixedStrategy (σ p))
    (h : ∀ (p : Player) (a : Action p),
      nashDev payoff σ p a ≤ expectedPayoff payoff σ p) :
    IsNashEquilibrium payoff σ := by
  refine ⟨hmix, fun p σ' hmix' hagree => ?_⟩
  have hE' := nash_exp_eq_sum_mul_dev payoff σ' p
  have hD : ∀ a : Action p,
      nashDev payoff σ' p a = nashDev payoff σ p a :=
    fun a => nashDev_congr_off payoff σ σ' p hagree a
  have hnn : ∀ a : Action p, 0 ≤ σ' p a := (hmix' p).1
  have hsum1 : ∑ a : Action p, σ' p a = 1 := (hmix' p).2
  calc expectedPayoff payoff σ' p
      = ∑ a : Action p, σ' p a * nashDev payoff σ p a := by
        rw [hE']
        apply Finset.sum_congr rfl
        intro a _
        rw [hD a]
    _ ≤ ∑ a : Action p, σ' p a * expectedPayoff payoff σ p := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (h p a) (hnn a)
    _ = expectedPayoff payoff σ p := by
        rw [← Finset.sum_mul, hsum1, one_mul]

/-- The Nash map has a fixed point in `S`. -/
private theorem nash_exists_fixed {Player : Type*} [Fintype Player]
    [DecidableEq Player] {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ) :
    ∃ σ ∈ (nashSet : Set ((p : Player) → Action p → ℝ)),
      nashMap payoff σ = σ := by
  classical
  have hfr : Module.finrank ℝ ((p : Player) → Action p → ℝ)
      = Module.finrank ℝ
        (EuclideanSpace ℝ
          (Fin (Module.finrank ℝ ((p : Player) → Action p → ℝ)))) := by
    rw [finrank_euclideanSpace_fin]
  let e : ((p : Player) → Action p → ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ ((p : Player) → Action p → ℝ))) :=
    (LinearEquiv.ofFinrankEq _ _ hfr).toContinuousLinearEquiv
  set K : Set
      (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ ((p : Player) → Action p → ℝ)))) :=
    e '' nashSet with hK
  have hK_nonempty : K.Nonempty := by
    obtain ⟨σ, hσ⟩ := nashSet_nonempty (Player := Player) (Action := Action)
    exact ⟨e σ, ⟨σ, hσ, rfl⟩⟩
  have hK_compact : IsCompact K := IsCompact.image nashSet_isCompact e.continuous
  have hK_convex : Convex ℝ K :=
    Convex.linear_image nashSet_convex e.toLinearMap
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ
          (Fin (Module.finrank ℝ ((p : Player) → Action p → ℝ))) =>
        e (nashMap payoff (e.symm x))) :=
    e.continuous.comp ((nashMap_cont payoff).comp e.symm.continuous)
  have hmaps : Set.MapsTo
      (fun x : EuclideanSpace ℝ
          (Fin (Module.finrank ℝ ((p : Player) → Action p → ℝ))) =>
        e (nashMap payoff (e.symm x))) K K := by
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    have hT := nashMap_mem payoff σ hσ
    have hsymm : e.symm (e σ) = σ := e.symm_apply_apply σ
    have hmem : e (nashMap payoff σ) ∈ K := ⟨nashMap payoff σ, hT, rfl⟩
    convert hmem using 2
    rw [hsymm]
  obtain ⟨x, hxK, hfx⟩ :=
    MathlibExt.Topology.FixedPoint.brouwer_fixedPoint_of_isCompact_convex
      hK_nonempty hK_compact hK_convex hcont.continuousOn hmaps
  obtain ⟨σ, hσ, rfl⟩ := hxK
  have hsymm : e.symm (e σ) = σ := e.symm_apply_apply σ
  rw [hsymm] at hfx
  have hfix : nashMap payoff σ = σ := e.injective hfx
  exact ⟨σ, hσ, hfix⟩

/--
Every finite game with real payoffs has a mixed-strategy Nash equilibrium `σ` satisfying
`IsNashEquilibrium payoff σ`. Source: J. F. Nash, Proc. Natl. Acad. Sci. USA 36 (1950) 48–49; Lean
states finite-player finite-action normal-form existence via dependent `Action` types giving mixed
equilibrium for all finite games.

Proves `Wanted` entry `nash_exists`.
-/
public theorem nash_exists
    {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Action : Player → Type*} [∀ p, Fintype (Action p)]
    [∀ p, DecidableEq (Action p)] [∀ p, Nonempty (Action p)]
    (payoff : (p : Player) → ((q : Player) → Action q) → ℝ) :
    ∃ σ : (p : Player) → Action p → ℝ, IsNashEquilibrium payoff σ := by
  classical
  obtain ⟨σ, hmem, hfix⟩ := nash_exists_fixed payoff
  exact ⟨σ, nash_pure_crit payoff σ (fun p => hmem p)
    (fun p a => nash_fix_le payoff σ hmem hfix p a)⟩

end MathlibExt.GameTheory.NashEquilibriumWanted
