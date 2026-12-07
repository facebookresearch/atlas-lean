/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumericalSemigroup.PseudoFrobenius
import Mathlib.Tactic.IntervalCases

/-! Concrete numerical semigroups, including the gap-free boundary. -/

open AddSubmonoid

example : multiplicity (2 : ℕ) 8 = _root_.multiplicity 2 8 := rfl

private def pair35 : AddSubmonoid ℕ := closure {3, 5}

private theorem frobenius_pair35 : FrobeniusNumber 7 (pair35 : Set ℕ) := by
  rw [FrobeniusNumber, closure_eq]
  exact frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide)

private theorem numerical_pair35 : pair35.IsNumericalSemigroup := by
  simpa only [closure_eq] using frobenius_pair35.isNumericalSemigroup_closure

private theorem mem_pair35_iff {n : ℕ} : n ∈ pair35 ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 7 := by
  have hf := (frobeniusNumber_iff.mp frobenius_pair35)
  rw [closure_eq] at hf
  constructor
  · intro hn
    obtain ⟨a, b, hab⟩ := (mem_closure_pair 3 5 n).mp hn
    rw [Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at hab
    omega
  · intro hn
    by_cases hgt : 7 < n
    · exact hf.2 n hgt
    · interval_cases n
      all_goals first
        | omega
        | exact (mem_closure_pair 3 5 _).mpr ⟨0, 0, rfl⟩
        | exact (mem_closure_pair 3 5 _).mpr ⟨1, 0, rfl⟩
        | exact (mem_closure_pair 3 5 _).mpr ⟨0, 1, rfl⟩
        | exact (mem_closure_pair 3 5 _).mpr ⟨2, 0, rfl⟩

example : numerical_pair35.frobenius = 7 :=
  numerical_pair35.frobenius_eq_natCast_iff.mpr frobenius_pair35

example : numerical_pair35.gaps = {1, 2, 4, 7} := by
  ext n
  simp only [numerical_pair35.mem_gaps, mem_pair35_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

example : (4 : ℤ) ≤ numerical_pair35.frobenius :=
  numerical_pair35.le_frobenius_of_notMem (fun hm => (mem_pair35_iff.mp hm).2.2.1 rfl)

example : numerical_pair35.gapBound ∈ pair35 :=
  numerical_pair35.mem_of_gapBound_le le_rfl

example : pair35.numericalSemigroupMultiplicity = 3 := by
  obtain ⟨hpos, hmem, hmin⟩ := numerical_pair35.numericalSemigroupMultiplicity_properties
  have hle := hmin 3 (by decide) (mem_pair35_iff.mpr (by decide))
  have := mem_pair35_iff.mp hmem
  omega

-- In the symmetric case every gap reflects into the semigroup.
private theorem reflect_pair35 {z : ℕ} (hz : z ∉ pair35) : 7 - z ∈ pair35 := by
  rw [mem_pair35_iff] at hz ⊢
  omega

example : pair35.AlmostSymmetric 7 := fun _ hz => Or.inl (reflect_pair35 hz)

example : {f : ℕ | pair35.IsPseudoFrobenius f} = {7} := by
  ext f
  constructor
  · intro hf
    change pair35.IsPseudoFrobenius f at hf
    by_contra hne
    have hgap := hf.1
    have hle := (frobeniusNumber_iff.mp frobenius_pair35).2
    simp only [closure_eq] at hle
    have hle' : f ≤ 7 := le_of_not_gt fun h => hgap (hle f h)
    have hne' : f ≠ 7 := hne
    have hmem := hf.2 (7 - f) (reflect_pair35 hgap) (by omega)
    rw [Nat.add_sub_of_le hle'] at hmem
    exact (mem_pair35_iff.mp hmem).2.2.2 rfl
  · intro hf
    obtain rfl : f = 7 := hf
    exact frobenius_pair35.isPseudoFrobenius

-- This ordinary numerical semigroup has a nontrivial swap of pseudo-Frobenius numbers.
private def ordinary4 : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ 4 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ 4 ≤ a at ha
    change b = 0 ∨ 4 ≤ b at hb
    change a + b = 0 ∨ 4 ≤ a + b
    omega

private theorem frobenius_ordinary4 : FrobeniusNumber 3 (ordinary4 : Set ℕ) := by
  rw [frobeniusNumber_iff, closure_eq]
  exact ⟨by change ¬ (3 = 0 ∨ 4 ≤ 3); decide, fun _ hn => Or.inr hn⟩

private theorem pseudoFrobenius_ordinary4 {n : ℕ} :
    ordinary4.IsPseudoFrobenius n ↔ 1 ≤ n ∧ n ≤ 3 := by
  change ((¬ (n = 0 ∨ 4 ≤ n)) ∧ ∀ a, (a = 0 ∨ 4 ≤ a) → a ≠ 0 → n + a = 0 ∨ 4 ≤ n + a) ↔ _
  constructor
  · intro hn
    have := hn.1
    omega
  · intro hn
    exact ⟨by omega, fun _ ha hnz => Or.inr (by omega)⟩

example : {n : ℕ | ordinary4.IsPseudoFrobenius n} = {1, 2, 3} := by
  ext n
  simp only [Set.mem_ofPred_eq, pseudoFrobenius_ordinary4, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

example : ordinary4.AlmostSymmetric 3 := by
  refine (almostSymmetric_iff_reflection frobenius_ordinary4).mpr ?_
  intro f hf hne
  rw [pseudoFrobenius_ordinary4] at hf ⊢
  omega

example : ∃ z : ℕ, z ∉ ordinary4 ∧ 3 - z ∉ ordinary4 :=
  ⟨1, by change ¬ (1 = 0 ∨ 4 ≤ 1); decide,
    by change ¬ (2 = 0 ∨ 4 ≤ 2); decide⟩

example : ¬ ordinary4.IsPseudoFrobenius (3 - 3) := by
  rw [pseudoFrobenius_ordinary4]
  decide

-- The gap 4 is pseudo-Frobenius, while its reflection 1 remains a gap after adding 3.
private def nonsymmetric : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ n = 3 ∨ 6 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ a = 3 ∨ 6 ≤ a at ha
    change b = 0 ∨ b = 3 ∨ 6 ≤ b at hb
    change a + b = 0 ∨ a + b = 3 ∨ 6 ≤ a + b
    omega

private theorem frobenius_nonsymmetric : FrobeniusNumber 5 (nonsymmetric : Set ℕ) := by
  rw [frobeniusNumber_iff, closure_eq]
  exact ⟨by change ¬ (5 = 0 ∨ 5 = 3 ∨ 6 ≤ 5); decide, fun _ hn => Or.inr (Or.inr hn)⟩

example : ¬ nonsymmetric.AlmostSymmetric 5 := by
  intro hAS
  have hpf : nonsymmetric.IsPseudoFrobenius 4 := by
    refine ⟨by change ¬ (4 = 0 ∨ 4 = 3 ∨ 6 ≤ 4); decide, fun a ha hnz => ?_⟩
    change a = 0 ∨ a = 3 ∨ 6 ≤ a at ha
    exact Or.inr (Or.inr (by omega))
  have href := (almostSymmetric_iff_reflection frobenius_nonsymmetric).mp hAS 4 hpf (by decide)
  have hmem := href.2 3 (Or.inr (Or.inl rfl)) (by decide)
  change 4 = 0 ∨ 4 = 3 ∨ 6 ≤ 4 at hmem
  omega

example : ¬ (⊥ : AddSubmonoid ℕ).IsNumericalSemigroup := by
  intro hS
  obtain ⟨c, hc⟩ := isNumericalSemigroup_iff.mp hS
  have hz : c + 1 = 0 := AddSubmonoid.mem_bot.mp (hc (c + 1) (Nat.le_succ c))
  omega

private theorem numerical_top : (⊤ : AddSubmonoid ℕ).IsNumericalSemigroup :=
  isNumericalSemigroup_iff.mpr ⟨0, fun _ _ => AddSubmonoid.mem_top _⟩

example : numerical_top.frobenius = -1 :=
  numerical_top.frobenius_eq_neg_one_iff.mpr rfl

example : numerical_top.gaps = ∅ := by
  ext n
  simp

example : ¬ ∃ F : ℕ, FrobeniusNumber F ((⊤ : AddSubmonoid ℕ) : Set ℕ) := by
  rintro ⟨F, hF⟩
  have heq := numerical_top.frobenius_eq_natCast_iff.mpr hF
  rw [numerical_top.frobenius_eq_neg_one_iff.mpr rfl] at heq
  omega

example : (⨅ i ∈ ({false, true} : Finset Bool), (fun _ => pair35) i).IsNumericalSemigroup :=
  isNumericalSemigroup_iInf_finset _ (fun _ _ => numerical_pair35)

example : (⨅ i ∈ (∅ : Finset Bool), (fun _ => pair35) i).IsNumericalSemigroup :=
  isNumericalSemigroup_iInf_finset _ (by simp)
