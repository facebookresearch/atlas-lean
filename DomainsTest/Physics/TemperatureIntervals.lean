/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TemperatureIntervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Temperature interval checks

A concrete one-hot one-cold instance with overlapping shifted ranges: four distinct shifted
endpoints give three positive-width intervals, the hot and cold duties split over the active
intervals, and the induced cascade satisfies the residual formula with least hot utility and
nonnegative cold utility. A second hot-only instance covers the empty cold family.
-/

open scoped BigOperators

namespace DomainsTest.Physics.TemperatureIntervals

open Domains.Physics
open Chemistry.HeatIntegration

private def hotSupply1 : Fin 1 → ℝ := ![100]
private def hotTarget1 : Fin 1 → ℝ := ![60]
private def hotCapacity1 : Fin 1 → ℝ := ![2]
private def coldSupply1 : Fin 1 → ℝ := ![30]
private def coldTarget1 : Fin 1 → ℝ := ![80]
private def coldCapacity1 : Fin 1 → ℝ := ![3]

private theorem hΔ1 : (0 : ℝ) < 10 := by norm_num

private theorem hHotT1 : ∀ j : Fin 1, hotTarget1 j < hotSupply1 j := by
  intro j
  fin_cases j
  norm_num [hotTarget1, hotSupply1]

private theorem hColdT1 : ∀ j : Fin 1, coldSupply1 j < coldTarget1 j := by
  intro j
  fin_cases j
  norm_num [coldSupply1, coldTarget1]

private theorem hHotC1 : ∀ j : Fin 1, 0 < hotCapacity1 j := by
  intro j
  fin_cases j
  norm_num [hotCapacity1]

private theorem hColdC1 : ∀ j : Fin 1, 0 < coldCapacity1 j := by
  intro j
  fin_cases j
  norm_num [coldCapacity1]

open Classical in
private noncomputable def E1 : Finset ℝ :=
  (Finset.univ.image fun j : Fin 1 => hotSupply1 j - 10 / 2) ∪
  (Finset.univ.image fun j : Fin 1 => hotTarget1 j - 10 / 2) ∪
  (Finset.univ.image fun j : Fin 1 => coldSupply1 j + 10 / 2) ∪
  (Finset.univ.image fun j : Fin 1 => coldTarget1 j + 10 / 2)

open Classical in
private noncomputable def L1 : List ℝ := E1.sort (· ≥ ·)

private noncomputable def n1 : ℕ := L1.length - 1

private noncomputable def upper1 : Fin n1 → ℝ := fun i => L1.getD i.val 0

private noncomputable def lower1 : Fin n1 → ℝ := fun i => L1.getD (i.val + 1) 0

private noncomputable def width1 : Fin n1 → ℝ := fun i => upper1 i - lower1 i

@[reducible]
private noncomputable def hotActive1 : Fin n1 → Fin 1 → Prop := fun i j =>
  hotTarget1 j - 10 / 2 ≤ lower1 i ∧ upper1 i ≤ hotSupply1 j - 10 / 2

@[reducible]
private noncomputable def coldActive1 : Fin n1 → Fin 1 → Prop := fun i j =>
  coldSupply1 j + 10 / 2 ≤ lower1 i ∧ upper1 i ≤ coldTarget1 j + 10 / 2

open Classical in
private noncomputable def hotRate1 : Fin n1 → ℝ :=
  fun i => ∑ j ∈ Finset.univ.filter (hotActive1 i), hotCapacity1 j

open Classical in
private noncomputable def coldRate1 : Fin n1 → ℝ :=
  fun i => ∑ j ∈ Finset.univ.filter (coldActive1 i), coldCapacity1 j

-- The theorem applied to the one-hot one-cold instance, in mirror form.
open Classical in
private theorem inst1 : L1.toFinset = E1 ∧ L1.SortedGT ∧
    (∀ i : Fin n1, 0 < width1 i) ∧
    (∀ j : Fin 1, hotCapacity1 j * (hotSupply1 j - hotTarget1 j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive1 i j), width1 i * hotCapacity1 j) ∧
    (∀ j : Fin 1, coldCapacity1 j * (coldTarget1 j - coldSupply1 j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive1 i j), width1 i * coldCapacity1 j) ∧
    ∃ cascade : HeatCascade n1,
      cascade.width = width1 ∧ cascade.hotCapacityFlow = hotRate1 ∧
      cascade.coldCapacityFlow = coldRate1 ∧
      (∀ (Q : ℝ) (k : Fin (n1 + 1)), cascade.residual Q k =
        Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n1 => i.val < k.val),
          width1 i * (hotRate1 i - coldRate1 i)) ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n1 + 1), 0 ≤ cascade.residual Q k}
        cascade.minimumHotUtility ∧
      cascade.coldUtility = cascade.residual cascade.minimumHotUtility (Fin.last n1) ∧
      0 ≤ cascade.coldUtility :=
  heatStreams_temperatureIntervals 1 1 hotSupply1 hotTarget1 hotCapacity1 coldSupply1
    coldTarget1 coldCapacity1 10 hΔ1 hHotT1 hColdT1 hHotC1 hColdC1

-- Levels cover the shifted endpoints in strict descending order.
open Classical in
example : L1.toFinset = E1 ∧ L1.SortedGT := by
  obtain ⟨hmem, hgt, _, _, _, _⟩ := inst1
  exact ⟨hmem, hgt⟩

-- Every interval has positive width.
open Classical in
example (i : Fin n1) : 0 < width1 i := by
  obtain ⟨_, _, hwidth, _, _, _⟩ := inst1
  exact hwidth i

-- Hot duty 2 * (100 - 60) = 80 splits over the hot-active intervals.
open Classical in
example : (80 : ℝ)
    = ∑ i ∈ Finset.univ.filter (fun i => hotActive1 i 0), width1 i * 2 := by
  obtain ⟨_, _, _, hhot, _, _⟩ := inst1
  have h := hhot 0
  have hlhs : hotCapacity1 0 * (hotSupply1 0 - hotTarget1 0) = 80 := by
    norm_num [hotCapacity1, hotSupply1, hotTarget1]
  have h2 : hotCapacity1 0 = (2 : ℝ) := by norm_num [hotCapacity1]
  rw [hlhs, h2] at h
  exact h

-- Cold duty 3 * (80 - 30) = 150 splits over the cold-active intervals.
open Classical in
example : (150 : ℝ)
    = ∑ i ∈ Finset.univ.filter (fun i => coldActive1 i 0), width1 i * 3 := by
  obtain ⟨_, _, _, _, hcold, _⟩ := inst1
  have h := hcold 0
  have hlhs : coldCapacity1 0 * (coldTarget1 0 - coldSupply1 0) = 150 := by
    norm_num [coldCapacity1, coldTarget1, coldSupply1]
  have h3 : coldCapacity1 0 = (3 : ℝ) := by norm_num [coldCapacity1]
  rw [hlhs, h3] at h
  exact h

private theorem imgA1 : (Finset.univ.image fun j : Fin 1 => hotSupply1 j - 10 / 2)
    = {hotSupply1 0 - 10 / 2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem imgB1 : (Finset.univ.image fun j : Fin 1 => hotTarget1 j - 10 / 2)
    = {hotTarget1 0 - 10 / 2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem imgC1 : (Finset.univ.image fun j : Fin 1 => coldSupply1 j + 10 / 2)
    = {coldSupply1 0 + 10 / 2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem imgD1 : (Finset.univ.image fun j : Fin 1 => coldTarget1 j + 10 / 2)
    = {coldTarget1 0 + 10 / 2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem dAB : Disjoint ({hotSupply1 0 - 10 / 2} : Finset ℝ)
    {hotTarget1 0 - 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [hotSupply1, hotTarget1]

private theorem dAC : Disjoint ({hotSupply1 0 - 10 / 2} : Finset ℝ)
    {coldSupply1 0 + 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [hotSupply1, coldSupply1]

private theorem dAD : Disjoint ({hotSupply1 0 - 10 / 2} : Finset ℝ)
    {coldTarget1 0 + 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [hotSupply1, coldTarget1]

private theorem dBC : Disjoint ({hotTarget1 0 - 10 / 2} : Finset ℝ)
    {coldSupply1 0 + 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [hotTarget1, coldSupply1]

private theorem dBD : Disjoint ({hotTarget1 0 - 10 / 2} : Finset ℝ)
    {coldTarget1 0 + 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [hotTarget1, coldTarget1]

private theorem dCD : Disjoint ({coldSupply1 0 + 10 / 2} : Finset ℝ)
    {coldTarget1 0 + 10 / 2} := by
  rw [Finset.disjoint_singleton]
  norm_num [coldSupply1, coldTarget1]

open Classical in
private theorem cardE1 : E1.card = 4 := by
  have hE : E1 = {hotSupply1 0 - 10 / 2} ∪ {hotTarget1 0 - 10 / 2} ∪
      {coldSupply1 0 + 10 / 2} ∪ {coldTarget1 0 + 10 / 2} := by
    simp only [E1, imgA1, imgB1, imgC1, imgD1]
  have d2 : Disjoint ({hotSupply1 0 - 10 / 2} ∪ {hotTarget1 0 - 10 / 2} : Finset ℝ)
      {coldSupply1 0 + 10 / 2} := Finset.disjoint_union_left.mpr ⟨dAC, dBC⟩
  have d3 : Disjoint ({hotSupply1 0 - 10 / 2} ∪ {hotTarget1 0 - 10 / 2} ∪
      {coldSupply1 0 + 10 / 2} : Finset ℝ) {coldTarget1 0 + 10 / 2} := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_union_left.mpr ⟨dAD, dBD⟩, dCD⟩
  rw [hE, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint dAB]
  norm_num [Finset.card_singleton]

-- Four distinct shifted endpoints give three intervals.
open Classical in
example : n1 = 3 := by
  have hlen : L1.length = E1.card := Finset.length_sort (s := E1) (· ≥ ·)
  have h4 : L1.length = 4 := hlen.trans cardE1
  have hn1 : n1 = L1.length - 1 := rfl
  omega

-- The cascade carries the interval widths and active capacity rates.
open Classical in
example : ∃ cascade : HeatCascade n1, cascade.width = width1 ∧
    cascade.hotCapacityFlow = hotRate1 ∧ cascade.coldCapacityFlow = coldRate1 := by
  obtain ⟨_, _, _, _, _, cascade, hw, hhr, hcr, _, _, _, _⟩ := inst1
  exact ⟨cascade, hw, hhr, hcr⟩

-- The residual formula holds for every input and boundary.
open Classical in
example : ∃ cascade : HeatCascade n1, ∀ (Q : ℝ) (k : Fin (n1 + 1)),
    cascade.residual Q k = Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n1 => i.val < k.val),
      width1 i * (hotRate1 i - coldRate1 i) := by
  obtain ⟨_, _, _, _, _, cascade, _, _, _, hres, _, _, _⟩ := inst1
  exact ⟨cascade, hres⟩

-- The hot utility target is least among the feasible inputs.
open Classical in
example : ∃ cascade : HeatCascade n1,
    IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n1 + 1), 0 ≤ cascade.residual Q k}
      cascade.minimumHotUtility := by
  obtain ⟨_, _, _, _, _, cascade, _, _, _, _, hleast, _, _⟩ := inst1
  exact ⟨cascade, hleast⟩

-- Every boundary residual is nonnegative at the hot utility target.
open Classical in
example : ∃ cascade : HeatCascade n1, ∀ k : Fin (n1 + 1),
    0 ≤ cascade.residual cascade.minimumHotUtility k := by
  obtain ⟨_, _, _, _, _, cascade, _, _, _, _, hleast, _, _⟩ := inst1
  exact ⟨cascade, hleast.1.2⟩

-- The cold utility is the bottom residual at the hot utility target.
open Classical in
example : ∃ cascade : HeatCascade n1, cascade.coldUtility
    = cascade.residual cascade.minimumHotUtility (Fin.last n1) := by
  obtain ⟨_, _, _, _, _, cascade, _, _, _, _, _, hceq, _⟩ := inst1
  exact ⟨cascade, hceq⟩

-- The cold utility target is nonnegative.
open Classical in
example : ∃ cascade : HeatCascade n1, 0 ≤ cascade.coldUtility := by
  obtain ⟨_, _, _, _, _, cascade, _, _, _, _, _, _, hcn⟩ := inst1
  exact ⟨cascade, hcn⟩

private def coldSupply0 : Fin 0 → ℝ := fun j => Fin.elim0 j
private def coldTarget0 : Fin 0 → ℝ := fun j => Fin.elim0 j
private def coldCapacity0 : Fin 0 → ℝ := fun j => Fin.elim0 j

open Classical in
private noncomputable def E0 : Finset ℝ :=
  (Finset.univ.image fun j : Fin 1 => hotSupply1 j - 10 / 2) ∪
  (Finset.univ.image fun j : Fin 1 => hotTarget1 j - 10 / 2) ∪
  (Finset.univ.image fun j : Fin 0 => coldSupply0 j + 10 / 2) ∪
  (Finset.univ.image fun j : Fin 0 => coldTarget0 j + 10 / 2)

open Classical in
private noncomputable def L0 : List ℝ := E0.sort (· ≥ ·)

private noncomputable def n0 : ℕ := L0.length - 1

private noncomputable def upper0 : Fin n0 → ℝ := fun i => L0.getD i.val 0

private noncomputable def lower0 : Fin n0 → ℝ := fun i => L0.getD (i.val + 1) 0

private noncomputable def width0 : Fin n0 → ℝ := fun i => upper0 i - lower0 i

@[reducible]
private noncomputable def hotActive0 : Fin n0 → Fin 1 → Prop := fun i j =>
  hotTarget1 j - 10 / 2 ≤ lower0 i ∧ upper0 i ≤ hotSupply1 j - 10 / 2

@[reducible]
private noncomputable def coldActive0 : Fin n0 → Fin 0 → Prop := fun i j =>
  coldSupply0 j + 10 / 2 ≤ lower0 i ∧ upper0 i ≤ coldTarget0 j + 10 / 2

-- The theorem applied to the hot-only instance, in mirror form.
open Classical in
private theorem inst0 : L0.toFinset = E0 ∧ L0.SortedGT ∧
    (∀ i : Fin n0, 0 < width0 i) ∧
    (∀ j : Fin 1, hotCapacity1 j * (hotSupply1 j - hotTarget1 j) =
      ∑ i ∈ Finset.univ.filter (fun i => hotActive0 i j), width0 i * hotCapacity1 j) ∧
    (∀ j : Fin 0, coldCapacity0 j * (coldTarget0 j - coldSupply0 j) =
      ∑ i ∈ Finset.univ.filter (fun i => coldActive0 i j), width0 i * coldCapacity0 j) ∧
    ∃ cascade : HeatCascade n0,
      cascade.width = width0 ∧
      cascade.hotCapacityFlow = (fun i => ∑ j ∈ Finset.univ.filter (hotActive0 i),
        hotCapacity1 j) ∧
      cascade.coldCapacityFlow = (fun i => ∑ j ∈ Finset.univ.filter (coldActive0 i),
        coldCapacity0 j) ∧
      (∀ (Q : ℝ) (k : Fin (n0 + 1)), cascade.residual Q k =
        Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n0 => i.val < k.val),
          width0 i * ((∑ j ∈ Finset.univ.filter (hotActive0 i), hotCapacity1 j) -
            (∑ j ∈ Finset.univ.filter (coldActive0 i), coldCapacity0 j))) ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k : Fin (n0 + 1), 0 ≤ cascade.residual Q k}
        cascade.minimumHotUtility ∧
      cascade.coldUtility = cascade.residual cascade.minimumHotUtility (Fin.last n0) ∧
      0 ≤ cascade.coldUtility :=
  heatStreams_temperatureIntervals 1 0 hotSupply1 hotTarget1 hotCapacity1 coldSupply0
    coldTarget0 coldCapacity0 10 hΔ1 hHotT1 (fun j => Fin.elim0 j) hHotC1
    (fun j => Fin.elim0 j)

-- With no cold streams the levels still cover the hot shifted endpoints.
open Classical in
example : L0.toFinset = E0 ∧ L0.SortedGT := by
  obtain ⟨hmem, hgt, _, _, _, _⟩ := inst0
  exact ⟨hmem, hgt⟩

-- Every interval has positive width in the hot-only case.
open Classical in
example (i : Fin n0) : 0 < width0 i := by
  obtain ⟨_, _, hwidth, _, _, _⟩ := inst0
  exact hwidth i

-- Hot duty 80 still splits over the hot-active intervals with no cold streams.
open Classical in
example : (80 : ℝ)
    = ∑ i ∈ Finset.univ.filter (fun i => hotActive0 i 0), width0 i * 2 := by
  obtain ⟨_, _, _, hhot, _, _⟩ := inst0
  have h := hhot 0
  have hlhs : hotCapacity1 0 * (hotSupply1 0 - hotTarget1 0) = 80 := by
    norm_num [hotCapacity1, hotSupply1, hotTarget1]
  have h2 : hotCapacity1 0 = (2 : ℝ) := by norm_num [hotCapacity1]
  rw [hlhs, h2] at h
  exact h

-- The cold duty holds vacuously with no cold streams.
open Classical in
example : ∀ j : Fin 0, coldCapacity0 j * (coldTarget0 j - coldSupply0 j)
    = ∑ i ∈ Finset.univ.filter (fun i => coldActive0 i j),
      width0 i * coldCapacity0 j := by
  obtain ⟨_, _, _, _, hcold, _⟩ := inst0
  exact hcold

open Classical in
private theorem cardE0 : E0.card = 2 := by
  have hC : (Finset.univ.image fun j : Fin 0 => coldSupply0 j + 10 / 2) = ∅ := by
    apply Finset.card_eq_zero.mp
    have hle : (Finset.univ.image fun j : Fin 0 => coldSupply0 j + 10 / 2).card
        ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hD : (Finset.univ.image fun j : Fin 0 => coldTarget0 j + 10 / 2) = ∅ := by
    apply Finset.card_eq_zero.mp
    have hle : (Finset.univ.image fun j : Fin 0 => coldTarget0 j + 10 / 2).card
        ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hE : E0 = {hotSupply1 0 - 10 / 2} ∪ {hotTarget1 0 - 10 / 2} := by
    simp only [E0, imgA1, imgB1, hC, hD, Finset.union_empty]
  rw [hE, Finset.card_union_of_disjoint dAB]
  norm_num [Finset.card_singleton]

-- Two hot shifted endpoints give one interval.
open Classical in
example : n0 = 1 := by
  have hlen : L0.length = E0.card := Finset.length_sort (s := E0) (· ≥ ·)
  have h2 : L0.length = 2 := hlen.trans cardE0
  have hn0 : n0 = L0.length - 1 := rfl
  omega

end DomainsTest.Physics.TemperatureIntervals
