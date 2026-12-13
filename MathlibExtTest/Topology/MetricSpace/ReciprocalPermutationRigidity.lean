/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ReciprocalPermutationRigidity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Open covers and explicit permutations of the reciprocal sequence -/

open Set Filter Topology Real

namespace ReciprocalPermutationRigidityTest

private noncomputable abbrev v (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma decreasing : StrictAnti v := fun i j h ↦ one_div_lt_one_div_of_lt
  (by positivity : 0 < (i : ℝ) + 1) (by exact_mod_cast Nat.add_lt_add_right h 1)

-- Jiří Lebl, Basic Analysis I, v6.3, §7.4, Exercise 7.4.2(a,b), p. 285, https://www.jirka.org/ra/.
-- Both arguments use open covers. With zero omitted, no finite subfamily of the rays below
-- covers every reciprocal. With zero included, its open neighborhood covers a whole tail.
example : ¬ IsCompact (range v) ∧ IsCompact (range v ∪ {0}) := by
  classical
  constructor
  · intro hc
    let U (n : ℕ) := Ioi (v (n+1))
    obtain ⟨F, hF⟩ := hc.elim_finite_subcover U (fun _ ↦ isOpen_Ioi) (fun _ ⟨n,hn⟩ ↦
      hn ▸ mem_iUnion.mpr ⟨n, decreasing (Nat.lt_succ_self n)⟩)
    obtain ⟨m,hm⟩ := F.exists_le
    obtain ⟨k,hk,hlt⟩ := mem_iUnion₂.mp (hF (mem_range_self (m+1)))
    exact (decreasing.antitone (Nat.succ_le_succ (hm k hk))).not_gt hlt
  · apply isCompact_of_finite_subcover
    intro ι U hU hcov
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (Or.inr (mem_singleton 0)))
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat ((hU i).mem_nhds hi))
    have h (k : ℕ) : ∃ j, v k ∈ U j := mem_iUnion.mp (hcov (Or.inl (mem_range_self k)))
    choose f hf using h
    refine ⟨insert i ((Finset.range N).image f), ?_⟩
    rintro x (⟨k, rfl⟩ | hx)
    · rcases lt_or_ge k N with hk | hk
      · exact mem_iUnion₂.mpr ⟨f k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
          (Finset.mem_range.mpr hk)), hf k⟩
      · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self .., hN k hk⟩
    · exact mem_singleton_iff.mp hx ▸ mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self .., hi⟩

private abbrev Good (e : Equiv.Perm ℕ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : Option ℕ,
  |reciprocalPoint (i.map e) - reciprocalPoint (j.map e)| ≤
    C * |reciprocalPoint i - reciprocalPoint j| ∧
  |reciprocalPoint (i.map e.symm) - reciprocalPoint (j.map e.symm)| ≤
    C * |reciprocalPoint i - reciprocalPoint j|

private def neighbor (n : ℕ) := if n % 2 = 0 then n + 1 else n - 1
private def pairs : Equiv.Perm ℕ :=
  let h : Function.Involutive neighbor := by intro n; simp only [neighbor]; split_ifs <;> omega
  ⟨neighbor, neighbor, h, h⟩

-- Swapping every adjacent even/odd pair moves infinitely many indices but has a
-- bi-Lipschitz extension fixing zero; the induced map is not an isometry.
example : Good pairs ∧ (∀ n, pairs n ≠ n) ∧
    |reciprocalPoint ((some 0).map pairs) - reciprocalPoint none| ≠
      |reciprocalPoint (some 0) - reciprocalPoint none| := by
  refine ⟨pairs.bilipschitz_reciprocal_iff_bounded_displacement.mpr ⟨1, ?_⟩, ?_, ?_⟩
  · intro n; change neighbor n ≤ n+1 ∧ n ≤ neighbor n+1; unfold neighbor; split_ifs <;> omega
  · intro n; change neighbor n ≠ n; unfold neighbor; split_ifs <;> omega
  · norm_num [reciprocalPoint, pairs, neighbor]

-- This involution exchanges the coordinates in the natural-number pairing bijection.
private def transposePair : Equiv.Perm ℕ :=
  Nat.pairEquiv.symm.trans ((Equiv.prodComm ℕ ℕ).trans Nat.pairEquiv)

private theorem tr (a b : ℕ) : transposePair (Nat.pair a b) = Nat.pair b a := by
  change Nat.pair (Nat.unpair (Nat.pair a b)).2 (Nat.unpair (Nat.pair a b)).1 = _
  rw [Nat.unpair_pair]

private theorem unbounded : ¬ ∃ D : ℕ, ∀ n, transposePair n ≤ n+D ∧ n ≤ transposePair n+D := by
  rintro ⟨D,h⟩
  have hh := (h (Nat.pair (D+1) 0)).2
  rw [tr] at hh; simp only [Nat.pair, Nat.not_lt_zero, ite_false, Nat.zero_lt_succ,
    ite_true, Nat.add_zero] at hh
  omega

-- The permuted positive reciprocals still tend to zero. That topological fact does not
-- imply bounded metric distortion, either on the reciprocals or on the ordinary indices.
example : Tendsto (fun n ↦ v (transposePair n)) atTop (𝓝 0) ∧ ¬ Good transposePair ∧
    ¬ ∃ A : ℝ, 0 ≤ A ∧ (∀ i j : ℕ, |(transposePair i : ℝ) - transposePair j| ≤ A * |(i : ℝ)-j|) ∧
      ∀ i j : ℕ, |(transposePair.symm i : ℝ) - transposePair.symm j| ≤ A * |(i : ℝ)-j| :=
  ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp transposePair.injective.nat_tendsto_atTop,
    fun h ↦ unbounded (transposePair.bilipschitz_reciprocal_iff_bounded_displacement.mp h),
    fun h ↦ unbounded (transposePair.bilipschitz_indices_iff_bounded_displacement.mp h)⟩

-- The same example has inversions of unbounded span, not merely infinitely many inversions.
example : ∀ B : ℕ, ∃ i j, i < j ∧ transposePair j < transposePair i ∧ i + B < j := by
  have h := mt transposePair.bounded_displacement_iff_bounded_inversions.mpr unbounded
  push Not at h; exact h

-- Endpoint and first two coordinates, including the asymmetric first gap.
example : reciprocalPoint none = 0 ∧ reciprocalPoint (some 0) = 1 ∧
    reciprocalPoint (some 1) = 1/2 := by norm_num [reciprocalPoint]

end ReciprocalPermutationRigidityTest
