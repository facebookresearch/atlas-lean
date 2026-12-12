/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ShiftedHillCircuit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Shifted Hill circuit bounds and invariant box

`WantedExt.Biology.ShiftedHillCircuitWanted.invariantBox` is the product of the intervals
between the extremal production rates divided by degradation.

The private proof lemmas
`WantedExt.Biology.ShiftedHillCircuitWanted.link_zero`,
`WantedExt.Biology.ShiftedHillCircuitWanted.link_limit`,
`WantedExt.Biology.ShiftedHillCircuitWanted.link_bounds`,
`WantedExt.Biology.ShiftedHillCircuitWanted.link_monotone`,
`WantedExt.Biology.ShiftedHillCircuitWanted.link_antitone`,
`WantedExt.Biology.ShiftedHillCircuitWanted.production_bounds`,
`WantedExt.Biology.ShiftedHillCircuitWanted.production_nonneg`,
`WantedExt.Biology.ShiftedHillCircuitWanted.production_lub`,
`WantedExt.Biology.ShiftedHillCircuitWanted.box_nonneg`,
`WantedExt.Biology.ShiftedHillCircuitWanted.equilibrium_in_box`,
`WantedExt.Biology.ShiftedHillCircuitWanted.exists_equilibrium`,
`WantedExt.Biology.ShiftedHillCircuitWanted.scalar_lower`,
`WantedExt.Biology.ShiftedHillCircuitWanted.links_nonneg_near`,
`WantedExt.Biology.ShiftedHillCircuitWanted.orthant_nonneg`,
`WantedExt.Biology.ShiftedHillCircuitWanted.interval_distance` and
`WantedExt.Biology.ShiftedHillCircuitWanted.trajectory_attraction` establish link and
production estimates, apply Brouwer's theorem, preserve the nonnegative orthant by a
first-exit argument, and compare trajectories using an integrating factor.

## Main results

* `WantedExt.Biology.ShiftedHillCircuitWanted.shiftedHill_invariant_box` gives each link's value
  one at zero and limit at its fold change, monotonicity for activation (`1 < lam`) and
  antitonicity for inhibition (`lam < 1`) on `[0, ∞)`, production bounds and their least upper
  bound on the nonnegative orthant, forward invariance of the box, exponential attraction from
  the nonnegative orthant, and equilibrium containment and existence, for positive basal and
  degradation rates, positive thresholds, Hill coefficients at least one, and nonnegative fold
  changes on regulator links.

Source: B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic,
"Interrogating the topological robustness of gene regulatory circuits by
randomization", PLoS Computational Biology 13(3) (2017) e1005456, Methods
(Equations (1)-(2), parameter randomization, the half-functional rule) and Results,
"RACIPE as an unbiased method to predict robust gene states for a gene circuit",
https://doi.org/10.1371/journal.pcbi.1005456 (PMC5391964).
-/

@[expose] public section

namespace WantedExt.Biology.ShiftedHillCircuitWanted

open Domains.Biology.Dynamics.ShiftedHillCircuit

open Filter Topology
open scoped BigOperators

private theorem link_zero (lam x0 : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    shiftedHill lam x0 n 0 = 1 := by
  simp [shiftedHill, MathlibExt.Biology.Dynamics.ToggleSwitch.hill,
    Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)]

private theorem link_limit (lam x0 : ℝ) (n : ℕ) (hx0 : 0 < x0) (hn : 1 ≤ n) :
    Tendsto (shiftedHill lam x0 n) atTop (𝓝 lam) := by
  have hp : Tendsto (fun x : ℝ => (x / x0) ^ n) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))).comp
      (tendsto_id.atTop_div_const hx0)
  have hd : Tendsto (fun x : ℝ => 1 + (x / x0) ^ n) atTop atTop :=
    tendsto_const_nhds.add_atTop hp
  change Tendsto (fun x : ℝ => lam + (1 - lam) / (1 + (x / x0) ^ n)) atTop (𝓝 lam)
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hd)

private theorem link_bounds (lam x0 : ℝ) (n : ℕ)
    (hx0 : 0 < x0) (x : ℝ) (hx : 0 ≤ x) :
    min 1 lam ≤ shiftedHill lam x0 n x ∧ shiftedHill lam x0 n x ≤ max 1 lam := by
  have hq : 0 ≤ (x / x0) ^ n := pow_nonneg (div_nonneg hx hx0.le) n
  have hd : 0 < 1 + (x / x0) ^ n := by positivity
  have hd1 : 1 ≤ 1 + (x / x0) ^ n := by linarith
  simp only [shiftedHill, MathlibExt.Biology.Dynamics.ToggleSwitch.hill]
  by_cases h : lam ≤ 1
  · rw [min_eq_right h, max_eq_left h]
    have h0 : 0 ≤ (1 - lam) / (1 + (x / x0) ^ n) := div_nonneg (by linarith) hd.le
    have h1 := div_le_self (show 0 ≤ 1 - lam by linarith) hd1
    constructor <;> linarith
  · have h : 1 ≤ lam := le_of_not_ge h
    rw [min_eq_left h, max_eq_right h]
    have h0 : (1 - lam) / (1 + (x / x0) ^ n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    have h1 : 1 - lam ≤ (1 - lam) / (1 + (x / x0) ^ n) := by
      apply (le_div_iff₀ hd).2
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - lam ≤ 0 by linarith) hq]
    constructor <;> linarith

private theorem link_monotone (lam x0 : ℝ) (n : ℕ) (hx0 : 0 < x0) (h : 1 < lam) :
    MonotoneOn (shiftedHill lam x0 n) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' := div_nonneg hx hx0.le
  have hy' := div_nonneg hy hx0.le
  have hp : (x / x0) ^ n ≤ (y / x0) ^ n :=
    pow_le_pow_left₀ hx' ((div_le_div_iff_of_pos_right hx0).2 hxy) n
  have hd : 0 < 1 + (x / x0) ^ n := by positivity
  have he : 0 < 1 + (y / x0) ^ n := by positivity
  unfold shiftedHill MathlibExt.Biology.Dynamics.ToggleSwitch.hill
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ hd he).2
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - lam ≤ 0 by linarith)
    (sub_nonneg.mpr hp)]

private theorem link_antitone (lam x0 : ℝ) (n : ℕ) (hx0 : 0 < x0) (h : lam < 1) :
    AntitoneOn (shiftedHill lam x0 n) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' := div_nonneg hx hx0.le
  have hy' := div_nonneg hy hx0.le
  have hp : (x / x0) ^ n ≤ (y / x0) ^ n :=
    pow_le_pow_left₀ hx' ((div_le_div_iff_of_pos_right hx0).2 hxy) n
  have hd : 0 < 1 + (x / x0) ^ n := by positivity
  have he : 0 < 1 + (y / x0) ^ n := by positivity
  unfold shiftedHill MathlibExt.Biology.Dynamics.ToggleSwitch.hill
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ he hd).2
  nlinarith [mul_nonneg (show 0 ≤ 1 - lam by linarith)
    (sub_nonneg.mpr hp)]

/-- **The box of extremal production rates.** The box `B = ∏ i, [m i / k i, G i / k i]` spanned
by the extremal production
rates of `minProduction` and `maxProduction`, scaled by the degradation rates. -/
def invariantBox {ι : Type*} (R : ι → Finset ι)
    (g k : ι → ℝ) (lam : ι → ι → ℝ) : Set (ι → ℝ) :=
  {X | ∀ i, X i ∈ Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)}

private theorem production_bounds {ι : Type*} (R : ι → Finset ι) (g : ι → ℝ)
    (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ) (hg : ∀ i, 0 < g i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i)
    (i : ι) (X : ι → ℝ) (hX : ∀ j, 0 ≤ X j) :
    minProduction R g lam i ≤
      g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) ∧
    g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) ≤
      maxProduction R g lam i := by
  have hb := fun j hj => link_bounds (lam j i) (x0 j i) (n j i) (hx0 i j hj) (X j) (hX j)
  have hmin : ∀ j ∈ R i, 0 ≤ min 1 (lam j i) :=
    fun j hj => le_min zero_le_one (hlam i j hj)
  have hlink : ∀ j ∈ R i, 0 ≤ shiftedHill (lam j i) (x0 j i) (n j i) (X j) :=
    fun j hj => (hmin j hj).trans (hb j hj).1
  exact ⟨mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ hmin (fun j hj => (hb j hj).1))
      (hg i).le,
    mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ hlink (fun j hj => (hb j hj).2)) (hg i).le⟩

private theorem production_nonneg {ι : Type*} (R : ι → Finset ι) (g : ι → ℝ)
    (lam : ι → ι → ℝ) (hg : ∀ i, 0 < g i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) (i : ι) :
    0 ≤ minProduction R g lam i := by
  exact mul_nonneg (hg i).le
    (Finset.prod_nonneg (fun j hj => le_min zero_le_one (hlam i j hj)))

private theorem production_lub {ι : Type*} (R : ι → Finset ι) (g : ι → ℝ)
    (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ) (hg : ∀ i, 0 < g i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hn : ∀ i, ∀ j ∈ R i, 1 ≤ n j i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) (i : ι) :
    IsLUB {p : ℝ | ∃ X : ι → ℝ, (∀ j, 0 ≤ X j) ∧
      p = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)}
      (maxProduction R g lam i) := by
  classical
  let X : ℝ → ι → ℝ := fun t j => if 1 < lam j i then t else 0
  have hlink : ∀ j ∈ R i, Tendsto
      (fun t => shiftedHill (lam j i) (x0 j i) (n j i) (X t j))
      atTop (𝓝 (max 1 (lam j i))) := by
    intro j hj
    by_cases h : 1 < lam j i
    · simpa only [X, ite_eq_left h, max_eq_right h.le] using
        link_limit (lam j i) (x0 j i) (n j i) (hx0 i j hj) (hn i j hj)
    · simpa only [X, ite_eq_right h, link_zero _ _ _ (hn i j hj),
        max_eq_left (le_of_not_gt h)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  have hlim : Tendsto
      (fun t => g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X t j))
      atTop (𝓝 (maxProduction R g lam i)) :=
    tendsto_const_nhds.mul (tendsto_finsetProd (R i) hlink)
  refine ⟨?_, ?_⟩
  · rintro p ⟨Y, hY, rfl⟩
    exact (production_bounds R g lam x0 n hg hx0 hlam i Y hY).2
  · intro b hb
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hb ⟨X t, fun j => by
      dsimp [X]
      split
      · exact ht
      · exact le_rfl, rfl⟩

private theorem box_nonneg {ι : Type*} (R : ι → Finset ι) (g k : ι → ℝ)
    (lam : ι → ι → ℝ) (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) {X : ι → ℝ}
    (hX : X ∈ invariantBox R g k lam) : ∀ i, 0 ≤ X i := by
  intro i
  exact (div_nonneg (production_nonneg R g lam hg hlam i) (hk i).le).trans (hX i).1

private theorem equilibrium_in_box {ι : Type*} (R : ι → Finset ι) (g k : ι → ℝ)
    (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ) (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (hfield : circuitField R g k lam x0 n e = 0) :
    e ∈ invariantBox R g k lam := by
  intro i
  have hb := production_bounds R g lam x0 n hg hx0 hlam i e he
  have hi := congrFun hfield i
  change g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (e j) - k i * e i = 0 at hi
  constructor
  · apply (div_le_iff₀ (hk i)).2
    nlinarith [hb.1]
  · apply (le_div_iff₀ (hk i)).2
    nlinarith [hb.2]

private theorem exists_equilibrium {ι : Type*} [Finite ι] (R : ι → Finset ι)
    (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) :
    ∃ e ∈ invariantBox R g k lam, circuitField R g k lam x0 n e = 0 := by
  let _ := Fintype.ofFinite ι
  let B := invariantBox R g k lam
  let F : (ι → ℝ) → ι → ℝ := fun X i =>
    (g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)) / k i
  have hbounds : ∀ i, minProduction R g lam i ≤ maxProduction R g lam i := by
    intro i
    have hb := production_bounds R g lam x0 n hg hx0 hlam i (fun _ => 0) (fun _ => le_rfl)
    exact hb.1.trans hb.2
  have hBc : IsCompact B :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hBcv : Convex ℝ B := by
    have hB : B = Set.Icc (fun i => minProduction R g lam i / k i)
        (fun i => maxProduction R g lam i / k i) := by
      ext X
      simp [B, invariantBox, Pi.le_def, forall_and]
    rw [hB]
    exact convex_Icc _ _
  have hBne : B.Nonempty := by
    refine ⟨fun i => minProduction R g lam i / k i, fun i => ⟨le_rfl, ?_⟩⟩
    exact (div_le_div_iff_of_pos_right (hk i)).2 (hbounds i)
  have hFc : ContinuousOn F B := by
    apply continuousOn_pi.2
    intro i
    apply ContinuousOn.div_const
    apply continuousOn_const.mul
    apply continuousOn_finsetProd (R i)
    intro j hj
    change ContinuousOn
      (fun X => lam j i + (1 - lam j i) / (1 + (X j / x0 j i) ^ n j i)) B
    apply continuousOn_const.add
    apply continuousOn_const.div
    · exact continuousOn_const.add (((continuous_apply j).continuousOn.div_const _).pow _)
    · intro X hX
      have hnonneg := box_nonneg R g k lam hg hk hlam hX j
      have hq := pow_nonneg (div_nonneg hnonneg (hx0 i j hj).le) (n j i)
      positivity
  have hFB : Set.MapsTo F B B := by
    intro X hX i
    have hb := production_bounds R g lam x0 n hg hx0 hlam i X
      (box_nonneg R g k lam hg hk hlam hX)
    exact ⟨(div_le_div_iff_of_pos_right (hk i)).2 hb.1,
      (div_le_div_iff_of_pos_right (hk i)).2 hb.2⟩
  obtain ⟨e, he, hfix⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hBc hBcv hBne hFc hFB
  refine ⟨e, he, ?_⟩
  funext i
  have hi := congrFun hfix i
  change (g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (e j)) / k i = e i at hi
  change g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (e j) - k i * e i = 0
  rw [div_eq_iff (hk i).ne'] at hi
  nlinarith

private theorem scalar_lower (f f' : ℝ → ℝ) (k c t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hb : ∀ s ∈ Set.Icc 0 t, k * c ≤ f' s + k * f s) :
    Real.exp (-k * t) * (f 0 - c) ≤ f t - c := by
  let v : ℝ → ℝ := fun s => Real.exp (k * s) * (f s - c)
  have hv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt v
      (Real.exp (k * s) * (f' s + k * (f s - c))) (Set.Ici 0) s := by
    intro s hs
    convert (((hasDerivAt_id s).const_mul k).exp.hasDerivWithinAt).mul
      ((hd s hs).sub_const c) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hc : ContinuousOn v (Set.Icc 0 t) :=
    fun s hs => (hv s hs).continuousWithinAt.mono (fun _ hx => hx.1)
  have hm : MonotoneOn v (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
    · intro s hs
      exact (hv s (interior_subset hs)).mono (fun x hx => (interior_subset hx).1)
    · intro s hs
      apply mul_nonneg (Real.exp_pos _).le
      have h := hb s (interior_subset hs)
      nlinarith
  have h := hm (show 0 ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩) ht
  dsimp [v] at h
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have he : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
    rw [neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-k * t)).le
  simpa only [← mul_assoc, he, one_mul] using hmul

private theorem links_nonneg_near {ι : Type*} [Finite ι] (R : ι → Finset ι)
    (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hn : ∀ i, ∀ j ∈ R i, 1 ≤ n j i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) :
    ∃ δ > 0, ∀ i, ∀ j ∈ R i, ∀ x : ℝ, -δ ≤ x →
      0 ≤ shiftedHill (lam j i) (x0 j i) (n j i) x := by
  have he : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, ∀ j ∈ R i,
      0 ≤ shiftedHill (lam j i) (x0 j i) (n j i) x := by
    apply eventually_all.2
    intro i
    apply eventually_all.2
    intro j
    by_cases hj : j ∈ R i
    · have hc : ContinuousAt (shiftedHill (lam j i) (x0 j i) (n j i)) 0 := by
        change ContinuousAt (fun x : ℝ =>
          lam j i + (1 - lam j i) / (1 + (x / x0 j i) ^ n j i)) 0
        apply continuousAt_const.add
        apply continuousAt_const.div
        · exact continuousAt_const.add ((continuousAt_id.div_const _).pow _)
        · simp [Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hn i j hj))]
      have hpos : 0 < shiftedHill (lam j i) (x0 j i) (n j i) 0 := by
        rw [link_zero _ _ _ (hn i j hj)]
        exact zero_lt_one
      filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with x hx
      exact fun _ => hx.le
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨ε / 2, by linarith, ?_⟩
  intro i j hj x hx
  by_cases h : 0 ≤ x
  · exact (le_min zero_le_one (hlam i j hj)).trans
      (link_bounds _ _ _ (hx0 i j hj) x h).1
  · apply he (y := x) ?_ i j hj
    rw [Real.dist_eq, sub_zero, abs_of_neg (lt_of_not_ge h)]
    linarith

private theorem orthant_nonneg {ι : Type*} [Finite ι] (X : ℝ → ι → ℝ)
    (P : (ι → ℝ) → ι → ℝ) (k : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hP : ∀ Y : ι → ℝ, (∀ i, -δ ≤ Y i) → ∀ i, 0 ≤ P Y i)
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt X
      (fun i => P (X s) i - k i * X s i) (Set.Ici 0) s)
    (h0 : ∀ i, 0 ≤ X 0 i) (t : ℝ) (ht : 0 ≤ t) : ∀ i, 0 ≤ X t i := by
  let _ := Fintype.ofFinite ι
  have hdc : ∀ s, 0 ≤ s → ∀ i, HasDerivWithinAt (fun s => X s i)
      (P (X s) i - k i * X s i) (Set.Ici 0) s := by
    intro s hs i
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        s (hd s hs)
  have hxc : ContinuousOn X (Set.Icc 0 t) :=
    fun s hs => (hd s hs.1).continuousWithinAt.mono
      (fun x (hx : x ∈ Set.Icc (0 : ℝ) t) => hx.1)
  have hpos : ∀ a ∈ Set.Icc 0 t, (∀ s ∈ Set.Icc 0 a, ∀ i, -δ ≤ X s i) →
      ∀ i, 0 ≤ X a i := by
    intro a ha hdom i
    have h := scalar_lower (fun s => X s i) (fun s => P (X s) i - k i * X s i)
      (k i) 0 a ha.1 (fun s hs => hdc s hs.1 i) (fun s hs => by
        have h := hP (X s) (hdom s hs) i
        nlinarith)
    simp only [sub_zero] at h
    exact (mul_nonneg (Real.exp_pos _).le (h0 i)).trans h
  let S : Set (Set.Icc (0 : ℝ) t) := {s | ∃ i, X s i ≤ -δ}
  have hrest : Continuous (fun s : Set.Icc (0 : ℝ) t => X s) :=
    continuousOn_iff_continuous_domRestrict.1 hxc
  have hSc : IsCompact S := by
    let _ : CompactSpace (Set.Icc (0 : ℝ) t) := inferInstance
    apply IsClosed.isCompact
    convert isClosed_iUnion_of_finite (fun i =>
      isClosed_le ((continuous_apply i).comp hrest)
        (continuous_const : Continuous (fun _ : Set.Icc (0 : ℝ) t => -δ))) using 1
    ext s
    simp [S]
  have hSempty : ¬ S.Nonempty := by
    intro hS
    obtain ⟨a, ha, hleast⟩ := hSc.exists_isLeast hS
    have hdom : ∀ s ∈ Set.Icc 0 (a : ℝ), ∀ i, -δ ≤ X s i := by
      intro s hs i
      by_contra hbad
      have hbad : X s i < -δ := lt_of_not_ge hbad
      have hcs : ContinuousOn (fun u : ℝ => -(X u i)) (Set.Icc 0 s) :=
        fun u hu => ((hdc u hu.1 i).continuousWithinAt.mono
          (fun v (hv : v ∈ Set.Icc (0 : ℝ) s) => hv.1)).neg
      obtain ⟨r, hr, hri⟩ := intermediate_value_Icc hs.1 hcs
        (show δ ∈ Set.Icc (-(X 0 i)) (-(X s i)) from ⟨by linarith [h0 i], by linarith⟩)
      have hrs : r < s := by
        have hne : r ≠ s := by intro h; subst r; linarith
        exact lt_of_le_of_ne hr.2 hne
      let r' : Set.Icc (0 : ℝ) t := ⟨r, hr.1, hr.2.trans (hs.2.trans a.property.2)⟩
      have hrS : r' ∈ S := ⟨i, by dsimp [r']; linarith⟩
      have hle : (a : ℝ) ≤ r := hleast hrS
      linarith [hs.2]
    obtain ⟨i, hi⟩ := ha
    have hnonneg := hpos a a.property hdom i
    linarith
  apply hpos t ⟨ht, le_rfl⟩
  intro s hs i
  have hnot : ¬ X s i ≤ -δ := by
    intro h
    exact hSempty ⟨⟨s, hs⟩, i, h⟩
  exact (lt_of_not_ge hnot).le

private theorem interval_distance (a b x : ℝ) (hab : a ≤ b) :
    Metric.infDist x (Set.Icc a b) = max (a - x) (max 0 (x - b)) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 hab
  apply le_antisymm
  · by_cases hxa : x ≤ a
    · calc
        Metric.infDist x (Set.Icc a b) ≤ dist x a :=
          Metric.infDist_le_dist_of_mem ⟨le_rfl, hab⟩
        _ = a - x := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxa)]; ring
        _ ≤ max (a - x) (max 0 (x - b)) := le_max_left _ _
    · by_cases hxb : x ≤ b
      · rw [Metric.infDist_zero_of_mem
          (show x ∈ Set.Icc a b from ⟨(lt_of_not_ge hxa).le, hxb⟩)]
        exact (le_max_left 0 (x - b)).trans (le_max_right _ _)
      · calc
          Metric.infDist x (Set.Icc a b) ≤ dist x b :=
            Metric.infDist_le_dist_of_mem ⟨hab, le_rfl⟩
          _ = x - b := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (lt_of_not_ge hxb).le)]
          _ ≤ max (a - x) (max 0 (x - b)) := (le_max_right _ _).trans (le_max_right _ _)
  · apply (Metric.le_infDist hne).2
    intro y hy
    rw [Real.dist_eq]
    apply max_le
    · have h := neg_le_abs (x - y)
      linarith [hy.1]
    · apply max_le (abs_nonneg _)
      have h := le_abs_self (x - y)
      linarith [hy.2]

private theorem trajectory_attraction {ι : Type*} [Finite ι] (R : ι → Finset ι)
    (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i) (hn : ∀ i, ∀ j ∈ R i, 1 ≤ n j i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) (X : ℝ → ι → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt X
      (circuitField R g k lam x0 n (X t)) (Set.Ici 0) t)
    (h0 : ∀ i, 0 ≤ X 0 i) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    Metric.infDist (X t i)
        (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)) ≤
      Real.exp (-k i * t) * Metric.infDist (X 0 i)
        (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)) := by
  let _ := Fintype.ofFinite ι
  let P : (ι → ℝ) → ι → ℝ := fun Y i =>
    g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (Y j)
  obtain ⟨δ, hδ, hnear⟩ := links_nonneg_near R lam x0 n hx0 hn hlam
  have hP : ∀ Y : ι → ℝ, (∀ i, -δ ≤ Y i) → ∀ i, 0 ≤ P Y i := by
    intro Y hY i
    exact mul_nonneg (hg i).le (Finset.prod_nonneg (fun j hj => hnear i j hj (Y j) (hY j)))
  have hX : ∀ s, 0 ≤ s → ∀ i, 0 ≤ X s i :=
    orthant_nonneg X P k δ hδ hP hd h0
  have hdc : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => X s i)
      (circuitField R g k lam x0 n (X s) i) (Set.Ici 0) s := by
    intro s hs
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        s (hd s hs)
  let a := minProduction R g lam i / k i
  let b := maxProduction R g lam i / k i
  have ha : a * k i = minProduction R g lam i := div_mul_cancel₀ _ (hk i).ne'
  have hb : b * k i = maxProduction R g lam i := div_mul_cancel₀ _ (hk i).ne'
  have hbounds : ∀ s, 0 ≤ s → minProduction R g lam i ≤ P (X s) i ∧
      P (X s) i ≤ maxProduction R g lam i :=
    fun s hs => production_bounds R g lam x0 n hg hx0 hlam i (X s) (hX s hs)
  have hab : a ≤ b := (div_le_div_iff_of_pos_right (hk i)).2
    ((hbounds 0 le_rfl).1.trans (hbounds 0 le_rfl).2)
  have hlow := scalar_lower (fun s => X s i)
    (fun s => circuitField R g k lam x0 n (X s) i) (k i) a t ht
    (fun s hs => hdc s hs.1) (fun s hs => by
      change k i * a ≤ P (X s) i - k i * X s i + k i * X s i
      nlinarith [(hbounds s hs.1).1])
  have hupp := scalar_lower (fun s => -(X s i))
    (fun s => -(circuitField R g k lam x0 n (X s) i)) (k i) (-b) t ht
    (fun s hs => (hdc s hs.1).neg) (fun s hs => by
      change k i * (-b) ≤ -(P (X s) i - k i * X s i) + k i * (-(X s i))
      nlinarith [(hbounds s hs.1).2])
  have hlow' : a - X t i ≤ Real.exp (-k i * t) * (a - X 0 i) := by nlinarith
  have hupp' : X t i - b ≤ Real.exp (-k i * t) * (X 0 i - b) := by nlinarith
  change Metric.infDist (X t i) (Set.Icc a b) ≤
    Real.exp (-k i * t) * Metric.infDist (X 0 i) (Set.Icc a b)
  rw [interval_distance a b (X t i) hab, interval_distance a b (X 0 i) hab]
  apply max_le
  · exact hlow'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  · apply max_le
    · exact mul_nonneg (Real.exp_pos _).le
        ((le_max_left 0 (X 0 i - b)).trans (le_max_right _ _))
    · exact hupp'.trans (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- **Bounds, invariant box and equilibria of a shifted Hill circuit.** For a circuit on finitely
many genes with regulator sets `R i`, basal rates `g i > 0`, degradation rates `k i > 0`,
and per-link thresholds `x0 j i > 0`, Hill coefficients `n j i ≥ 1` and fold changes
`lam j i ≥ 0`: each shifted Hill function satisfies `H^S(0) = 1`, tends to its fold
change at infinity, and is monotone on `[0, ∞)` (increasing for activation,
decreasing for inhibition); on the nonnegative orthant each gene's production rate
lies between `m i` and `G i`, and `G i` is the least upper bound of its production
rates. Here maximal production means a saturation supremum, which need not be
attained at finite concentrations. This sharpness is coordinatewise and does not
require a concentration vector simultaneously maximizing every gene's production.
Moreover, for forward solutions on `[0, ∞)`:
the box `B = ∏ i, [m i / k i, G i / k i]` is forward invariant; `B` attracts every
trajectory from the nonnegative orthant exponentially, coordinatewise with rate
`k i`; and every equilibrium in the nonnegative orthant lies in `B`, with at least
one equilibrium existing in `B`.

Solutions are curves with the circuit field as derivative within `[0, ∞)` at every
`t ≥ 0`, one-sided at `0`; equilibria are zeros of the circuit field. The source defines
the model and does not prove the invariance, attraction or equilibrium claims.

Source: B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic,
"Interrogating the topological robustness of gene regulatory circuits by
randomization", PLoS Computational Biology 13(3) (2017) e1005456, Methods
(Equations (1)-(2), parameter randomization, the half-functional rule) and Results,
"RACIPE as an unbiased method to predict robust gene states for a gene circuit",
https://doi.org/10.1371/journal.pcbi.1005456 (PMC5391964). -/
public theorem shiftedHill_invariant_box {ι : Type*} [Fintype ι]
    (R : ι → Finset ι) (g k : ι → ℝ) (lam x0 : ι → ι → ℝ) (n : ι → ι → ℕ)
    (hg : ∀ i, 0 < g i) (hk : ∀ i, 0 < k i)
    (hx0 : ∀ i, ∀ j ∈ R i, 0 < x0 j i)
    (hn : ∀ i, ∀ j ∈ R i, 1 ≤ n j i)
    (hlam : ∀ i, ∀ j ∈ R i, 0 ≤ lam j i) :
    (∀ i, ∀ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) 0 = 1)
    ∧ (∀ i, ∀ j ∈ R i,
      Tendsto (shiftedHill (lam j i) (x0 j i) (n j i)) atTop (𝓝 (lam j i)))
    ∧ (∀ i, ∀ j ∈ R i, 1 < lam j i →
      MonotoneOn (shiftedHill (lam j i) (x0 j i) (n j i)) (Set.Ici 0))
    ∧ (∀ i, ∀ j ∈ R i, lam j i < 1 →
      AntitoneOn (shiftedHill (lam j i) (x0 j i) (n j i)) (Set.Ici 0))
    ∧ (∀ i, ∀ X : ι → ℝ, (∀ j, 0 ≤ X j) →
      minProduction R g lam i
        ≤ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)
      ∧ g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)
        ≤ maxProduction R g lam i)
    ∧ (∀ i, IsLUB
      {p : ℝ | ∃ X : ι → ℝ, (∀ j, 0 ≤ X j) ∧
        p = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j)}
      (maxProduction R g lam i))
    ∧ (∀ X : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t →
        HasDerivWithinAt X (circuitField R g k lam x0 n (X t)) (Set.Ici 0) t) →
      X 0 ∈ invariantBox R g k lam →
      ∀ t, 0 ≤ t → X t ∈ invariantBox R g k lam)
    ∧ (∀ X : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t →
        HasDerivWithinAt X (circuitField R g k lam x0 n (X t)) (Set.Ici 0) t) →
      (∀ i, 0 ≤ X 0 i) →
      ∀ t, 0 ≤ t → ∀ i, Metric.infDist (X t i)
          (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i))
        ≤ Real.exp (-k i * t) * Metric.infDist (X 0 i)
          (Set.Icc (minProduction R g lam i / k i) (maxProduction R g lam i / k i)))
    ∧ (∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → circuitField R g k lam x0 n e = 0 →
      e ∈ invariantBox R g k lam)
    ∧ (∃ e ∈ invariantBox R g k lam, circuitField R g k lam x0 n e = 0)
    := by
  have hbound := production_bounds R g lam x0 n hg hx0 hlam
  have hattract := trajectory_attraction R g k lam x0 n hg hk hx0 hn hlam
  refine ⟨fun i j hj => link_zero _ _ _ (hn i j hj),
    fun i j hj => link_limit _ _ _ (hx0 i j hj) (hn i j hj),
    fun i j hj h => link_monotone _ _ _ (hx0 i j hj) h,
    fun i j hj h => link_antitone _ _ _ (hx0 i j hj) h,
    hbound, production_lub R g lam x0 n hg hx0 hn hlam, ?_, hattract,
    equilibrium_in_box R g k lam x0 n hg hk hx0 hlam,
    exists_equilibrium R g k lam x0 n hg hk hx0 hlam⟩
  intro X hd h0 t ht i
  have hb := hbound i (X 0) (box_nonneg R g k lam hg hk hlam h0)
  have hne : (Set.Icc (minProduction R g lam i / k i)
      (maxProduction R g lam i / k i)).Nonempty :=
    Set.nonempty_Icc.2 ((div_le_div_iff_of_pos_right (hk i)).2 (hb.1.trans hb.2))
  apply (isClosed_Icc.mem_iff_infDist_zero hne).2
  have h := hattract X hd (box_nonneg R g k lam hg hk hlam h0) t ht i
  rw [Metric.infDist_zero_of_mem (h0 i), mul_zero] at h
  exact le_antisymm h Metric.infDist_nonneg

end WantedExt.Biology.ShiftedHillCircuitWanted
