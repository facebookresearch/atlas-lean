/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ThermalBalances.HeatCascade
public import Mathlib.Data.Finset.Sort

/-! # Temperature intervals from sensible heat streams -/

open scoped BigOperators

namespace WantedExt.Physics

open Chemistry.HeatIntegration

open Classical in
/-- Finitely many sensible hot and cold streams have positive constant capacity-flow rates,
hot supply above target, and cold target above supply. Temperatures use one common scale and
capacity-flow rates use compatible units. For a positive minimum approach `ΔTmin`, shift both
hot endpoints down and both cold endpoints up by `ΔTmin / 2`. Collect exactly these shifted
endpoints in a finite set, merging repetitions, and sort them in descending order. Consecutive
levels give positive-width intervals; a stream is active when the entire interval lies in its
shifted temperature range. Its original sensible duty is the sum of width times its capacity
rate over all its active intervals.

These widths and sums of active hot and cold capacity rates supply `HeatCascade`, with interval
surplus equal to width times hot minus cold capacity rate. Its `minimumHotUtility` is the least
nonnegative input keeping every boundary residual nonnegative, as in
`HeatCascade.isLeast_feasible_hot_utility`; its `coldUtility` is the nonnegative bottom residual
at that input. This model includes neither latent heat nor losses. Cascade feasibility does
not assert existence of a synthesized exchanger network.

Either stream family may be empty. If both are empty, there are no levels or intervals and the
existing empty cascade applies. The default in `getD` is never used for an interval endpoint.

Source: Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
*Problem Table Algorithm – 2nd Part*, shifted-temperature intervals and hot and cold utility
targets.
<https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf> -/
public theorem_wanted heatStreams_temperatureIntervals
    (h c : ℕ) (hotSupply hotTarget hotCapacity : Fin h → ℝ)
    (coldSupply coldTarget coldCapacity : Fin c → ℝ) (ΔTmin : ℝ)
    (hΔ : 0 < ΔTmin)
    (hHotTemperatures : ∀ j, hotTarget j < hotSupply j)
    (hColdTemperatures : ∀ j, coldSupply j < coldTarget j)
    (hHotCapacity : ∀ j, 0 < hotCapacity j)
    (hColdCapacity : ∀ j, 0 < coldCapacity j) :
    let endpoints : Finset ℝ :=
      (Finset.univ.image fun j => hotSupply j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => hotTarget j - ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldSupply j + ΔTmin / 2) ∪
      (Finset.univ.image fun j => coldTarget j + ΔTmin / 2)
    let levels : List ℝ := endpoints.sort (· ≥ ·)
    let n : ℕ := levels.length - 1
    let upper : Fin n → ℝ := fun i => levels.getD i.val 0
    let lower : Fin n → ℝ := fun i => levels.getD (i.val + 1) 0
    let width : Fin n → ℝ := fun i => upper i - lower i
    let hotActive : Fin n → Fin h → Prop := fun i j =>
      hotTarget j - ΔTmin / 2 ≤ lower i ∧ upper i ≤ hotSupply j - ΔTmin / 2
    let coldActive : Fin n → Fin c → Prop := fun i j =>
      coldSupply j + ΔTmin / 2 ≤ lower i ∧ upper i ≤ coldTarget j + ΔTmin / 2
    let hotRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (hotActive i), hotCapacity j
    let coldRate : Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (coldActive i), coldCapacity j
    levels.toFinset = endpoints ∧ levels.SortedGT ∧
    (∀ i : Fin n, 0 < width i) ∧
    (∀ j : Fin h, hotCapacity j * (hotSupply j - hotTarget j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive i j), width i * hotCapacity j) ∧
    (∀ j : Fin c, coldCapacity j * (coldTarget j - coldSupply j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive i j), width i * coldCapacity j) ∧
    ∃ cascade : HeatCascade n,
      cascade.width = width ∧ cascade.hotCapacityFlow = hotRate ∧
      cascade.coldCapacityFlow = coldRate ∧
      (∀ (Q : ℝ) (k : Fin (n + 1)), cascade.residual Q k =
        Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          width i * (hotRate i - coldRate i)) ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n + 1), 0 ≤ cascade.residual Q k}
        cascade.minimumHotUtility ∧
      cascade.coldUtility = cascade.residual cascade.minimumHotUtility (Fin.last n) ∧
      0 ≤ cascade.coldUtility

end WantedExt.Physics
