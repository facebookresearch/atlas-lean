/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnionMomentCertificates
import Mathlib.Tactic

/-! # Tables with identical overlap moments but different covered masses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3.3, pp. 29–30, considers clause occurrences. These finite weighted tables and their sharp certificates are calculated here. -/

open MathlibExt.Probability.UnionMomentCertificates Finset
namespace UnionMomentCertificatesTest

-- Points indexed by the number of clauses they satisfy. Both tables have total weight 4,
-- singleton moment 6 and ordered-pair moment 6. The union has weight 3 in the extremizer,
-- whereas all four units are covered in the other table.
example : let z := fun i : Fin 4 ↦ i.val
    let u : Fin 4 → ℝ := ![1,0,3,0]
    let w : Fin 4 → ℝ := ![0,3,0,1]
    moments u z = (6,6) ∧ moments w z = (6,6) ∧ covered u z = 3 ∧ covered w z = 4 := by
  norm_num [moments,covered,Fin.sum_univ_succ]

-- In this family, two sites share two events and the final site has all three.
-- The one-step Bonferroni correction gives only 2; the k=2 bound is 3 and is attained.
private def events : Fin 3 → Finset (Fin 3) := ![∅,{0,1},univ]
private def hits (i : Fin 3) : ℕ := (events i).card
private noncomputable def mass : Fin 3 → ℝ := ![1,2,1]

example : moments mass hits = (7,10) ∧ covered mass hits = 3 := by
  have hn : (univ : Finset (Fin 3)) ≠ ∅ := by decide
  norm_num [moments,covered,hits,mass,events,Fin.sum_univ_succ,hn]

example {Y : Type} [Fintype Y] (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (z : Y → ℕ)
    (h : moments w z = (7,10)) : 3 ≤ covered w z := by
  have H := certificate w hw z 2
  rw [h] at H; norm_num at H; linarith

-- The same family through the public API: `intersections` computes the ordered pair moment
-- from the event table, and `realization` gives a three-point table on the same three labels
-- with total weight 4, both moments unchanged and union mass 3 (at least 3 by the `k = 2`
-- certificate, at most the original union mass 3).
private def eventSets : Fin 3 → Finset (Fin 3) := ![∅, {0, 1}, univ]

private lemma eventSets_moments : moments mass (fun x ↦ (eventSets x).card) = (7, 10) := by
  rw [intersections]
  simp [mass, eventSets, Fin.sum_univ_succ]
  norm_num

example : ∃ (u : Fin 3 → ℝ) (sets : Fin 3 → Finset (Fin 3)), (∀ i, 0 ≤ u i) ∧
    ∑ i, u i = 4 ∧ moments u (fun i ↦ (sets i).card) = (7, 10) ∧
    covered u (fun i ↦ (sets i).card) = 3 := by
  have hw : ∀ x, 0 ≤ mass x := by
    intro x; fin_cases x <;> norm_num [mass]
  obtain ⟨k, u, sets, -, -, hu, tot, mom, -, le⟩ :=
    realization (by norm_num) mass hw eventSets (by rw [eventSets_moments]; norm_num)
  rw [eventSets_moments] at mom
  have hc : covered mass (fun x ↦ (eventSets x).card) = 3 := by
    have hn : (univ : Finset (Fin 3)) ≠ ∅ := by decide
    norm_num [covered, mass, eventSets, Fin.sum_univ_succ, hn]
  have H := certificate u hu (fun i ↦ (sets i).card) 2
  simp only [mom] at H
  refine ⟨u, sets, hu, ?_, mom, ?_⟩
  · rw [tot]; norm_num [mass, Fin.sum_univ_succ]
  · norm_num at H; linarith

-- Top bracket: every covered point of positive weight hits all three labels, so `ν = 2μ`
-- and the only admissible `k < 3` with `ν ≤ kμ` is `k = 2`, with `ν = kμ`.
example : ∃ k : ℕ, 0 < k ∧ k < 3 ∧
    ((k : ℝ) - 1) * (moments ![1, 2] ![3, 3]).1 ≤ (moments ![1, 2] ![3, 3]).2 ∧
    (moments ![(1 : ℝ), 2] ![3, 3]).2 ≤ k * (moments ![(1 : ℝ), 2] ![3, 3]).1 := by
  refine bracket _ (by intro x; fin_cases x <;> norm_num) _ (by norm_num)
    (by intro x; fin_cases x <;> simp) ?_
  norm_num [moments, Fin.sum_univ_succ]

example (k : ℕ) (hk : k < 3)
    (hi : (moments ![(1 : ℝ), 2] ![3, 3]).2 ≤ k * (moments ![(1 : ℝ), 2] ![3, 3]).1) :
    k = 2 ∧ (moments ![(1 : ℝ), 2] ![3, 3]).2 = k * (moments ![(1 : ℝ), 2] ![3, 3]).1 := by
  norm_num [moments, Fin.sum_univ_succ] at hi ⊢
  have : (2 : ℝ) ≤ k := by linarith
  have : 2 ≤ k := by exact_mod_cast this
  have k2 : k = 2 := by omega
  subst k2; norm_num

-- `zero`: a zero-weight point hitting three labels contributes neither first moment nor
-- covered mass.
example : (moments ![(0 : ℝ), 1] ![3, 0]).1 = 0 ∧ covered ![(0 : ℝ), 1] ![3, 0] = 0 := by
  have h1 : (moments ![(0 : ℝ), 1] ![3, 0]).1 = 0 := by
    norm_num [moments, Fin.sum_univ_succ]
  exact ⟨h1, (zero _ (by intro x; fin_cases x <;> norm_num) _).mp h1⟩

end UnionMomentCertificatesTest
