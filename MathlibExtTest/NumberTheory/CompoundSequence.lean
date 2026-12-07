/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.CompoundSequence

/-! # Deletions, Apéry sets and Frobenius numbers of compound sequences -/

namespace MetaMathlibExt.CompoundSequenceTest

-- For the sequence 1, 2, deleting the last term leaves a cofinite monoid.
-- Deleting the first leaves only the even numbers.
example (j : ℕ) (hj : j ≤ 1) :
    (AddSubmonoid.closure ((((Finset.range 2).erase j).image
      (compoundSequence 1 (fun _ ↦ 1) (fun _ ↦ 2))) : Set ℕ) : Set ℕ)ᶜ.Finite ↔ j = 1 := by
  apply (compoundSequence_erase_cofinite_iff 1 (by decide) (fun _ ↦ 1) (fun _ ↦ 2)
    (by decide) (by decide) j hj).trans
  simp
  omega

private def a (i : ℕ) := if i = 1 then 2 else 3
private def b (i : ℕ) := if i = 2 then 4 else 5

example : (List.range 4).map (compoundSequence 3 a b) = [18, 45, 60, 100] := by
  change [compoundSequence 3 a b 0, compoundSequence 3 a b 1, compoundSequence 3 a b 2,
    compoundSequence 3 a b 3] = _
  rw [compoundSequence_zero, compoundSequence_succ_of_le a b (n := 2) (j := 1) (by decide),
    compoundSequence_succ_of_le a b (n := 1) (j := 1) (by decide),
    compoundSequence_succ_of_le a b (n := 2) (j := 2) (by decide)]
  simp only [compoundSequence_self]
  decide

-- Deleting 45 leaves a common factor of two.
-- Deleting 60 succeeds, even though each surviving pair has a common prime factor.
private abbrev remaining (j : ℕ) := ((Finset.range 4).erase j).image (compoundSequence 3 a b)

example : (AddSubmonoid.closure (remaining 1 : Set ℕ) : Set ℕ)ᶜ.Infinite :=
  (compoundSequence_erase_cofinite_iff 3 (by decide) a b (by decide) (by decide) 1
    (by decide)).not.mpr (by decide)

example : (AddSubmonoid.closure (remaining 2 : Set ℕ) : Set ℕ)ᶜ.Finite :=
  (compoundSequence_erase_cofinite_iff 3 (by decide) a b (by decide) (by decide) 2
    (by decide)).mpr (by decide)


private def two (_ : ℕ) : ℕ := 2
private def three (_ : ℕ) : ℕ := 3

private theorem compound_2469 :
    [compoundSequence 2 two three 0, compoundSequence 2 two three 1,
      compoundSequence 2 two three 2] = [4, 6, 9] := by
  rw [compoundSequence_zero, compoundSequence_succ_of_le two three (n := 1) (j := 1) (by decide)]
  simp only [compoundSequence_self]
  decide

open Finset

private abbrev S := AddSubmonoid.closure (((range 3).image (compoundSequence 2 two three) :
  Finset ℕ) : Set ℕ)

private theorem generators : ((range 3).image (compoundSequence 2 two three) : Finset ℕ) =
    {4, 6, 9} := by
  have hc₀ : compoundSequence 2 two three 0 = 4 := (List.cons.inj compound_2469).1
  have hc₁ : compoundSequence 2 two three 1 = 6 :=
    (List.cons.inj (List.cons.inj compound_2469).2).1
  have hc₂ : compoundSequence 2 two three 2 = 9 :=
    (List.cons.inj (List.cons.inj (List.cons.inj compound_2469).2).2).1
  have hr : range 3 = {0, 1, 2} := by decide
  rw [hr]
  simp only [image_insert, image_singleton, hc₀, hc₁, hc₂]

private theorem sample_mem_iff (m : ℕ) : m ∈ S ↔ ∃ u v w : ℕ, m = 4 * u + 6 * v + 9 * w := by
  have h4 : 4 ∈ S := AddSubmonoid.subset_closure (by rw [generators]; decide)
  have h6 : 6 ∈ S := AddSubmonoid.subset_closure (by rw [generators]; decide)
  have h9 : 9 ∈ S := AddSubmonoid.subset_closure (by rw [generators]; decide)
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx =>
      rw [generators] at hx
      simp only [mem_coe, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by decide⟩
      · exact ⟨0, 1, 0, by decide⟩
      · exact ⟨0, 0, 1, by decide⟩
    | zero => exact ⟨0, 0, 0, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, v, w, h⟩ := hx
      obtain ⟨u', v', w', h'⟩ := hy
      exact ⟨u + u', v + v', w + w', by omega⟩
  · rintro ⟨u, v, w, rfl⟩
    simpa only [Nat.nsmul_eq_mul, mul_comm] using
      S.add_mem (S.add_mem (S.nsmul_mem h4 u) (S.nsmul_mem h6 v)) (S.nsmul_mem h9 w)

-- Hand calculation in the four residue classes modulo four.
example : IsLeast {s | s ∈ S ∧ s ≡ 0 [MOD 4]} 0 ∧
    IsLeast {s | s ∈ S ∧ s ≡ 1 [MOD 4]} 9 ∧
    IsLeast {s | s ∈ S ∧ s ≡ 2 [MOD 4]} 6 ∧
    IsLeast {s | s ∈ S ∧ s ≡ 3 [MOD 4]} 15 := by
  refine ⟨⟨⟨S.zero_mem, by decide⟩, fun _ _ ↦ Nat.zero_le _⟩,
    ⟨⟨(sample_mem_iff _).mpr ⟨0, 0, 1, by decide⟩, by decide⟩, ?_⟩,
    ⟨⟨(sample_mem_iff _).mpr ⟨0, 1, 0, by decide⟩, by decide⟩, ?_⟩,
    ⟨⟨(sample_mem_iff _).mpr ⟨0, 1, 1, by decide⟩, by decide⟩, ?_⟩⟩ <;>
    rintro s ⟨hs, hc⟩ <;> obtain ⟨u, v, w, he⟩ := (sample_mem_iff _).mp hs <;>
    unfold Nat.ModEq at hc <;> omega

-- 11 is missing; 12 through 15 are consecutive members and 4 is a generator.
example : IsGreatest {m : ℤ | ∀ s ∈ S, (s : ℤ) ≠ m} 11 := by
  have H (m : ℕ) (hm : 12 ≤ m) : m ∈ S := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h : 16 ≤ m
      · have h4 : 4 ∈ S := (sample_mem_iff _).mpr ⟨1, 0, 0, by decide⟩
        simpa [Nat.sub_add_cancel (by omega : 4 ≤ m)] using S.add_mem (ih (m - 4) (by omega)
          (by omega)) h4
      · interval_cases m
        · exact (sample_mem_iff _).mpr ⟨3, 0, 0, by decide⟩
        · exact (sample_mem_iff _).mpr ⟨1, 0, 1, by decide⟩
        · exact (sample_mem_iff _).mpr ⟨2, 1, 0, by decide⟩
        · exact (sample_mem_iff _).mpr ⟨0, 1, 1, by decide⟩
  constructor
  · intro s hs he
    obtain ⟨u, v, w, he'⟩ := (sample_mem_iff _).mp hs
    omega
  · intro z hz
    by_contra! h
    exact hz z.toNat (H _ (by omega)) (Int.toNat_of_nonneg (by omega))

-- The API also covers the empty product: its only generator is one and its Frobenius number is -1.
example : IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure
    (((range 1).image (compoundSequence 0 two three) : Finset ℕ) : Set ℕ), (s : ℤ) ≠ m} (-1) := by
  have hc : compoundSequence 0 two three 0 = 1 := by rw [compoundSequence_zero]; decide
  simpa [hc] using (compoundSequence_apery_and_frobenius 0 two three (by decide) (by decide)).2

-- The unit middle factor makes 18 redundant in the compound sequence 4, 6, 18, 27.
private def mixedA (i : ℕ) := if i = 2 then 1 else 2

example :
    let M := AddSubmonoid.closure ({4, 6, 18, 27} : Set ℕ)
    {s | s ∈ M ∧ s ≠ 0 ∧ ∀ x ∈ M, ∀ y ∈ M, x + y = s → x = 0 ∨ y = 0}.ncard = 3 := by
  have h := compoundSequence_embeddingDimension 3 mixedA three (by decide) (by decide)
  have hc : (range 4).image (compoundSequence 3 mixedA three) = {4, 6, 18, 27} := by decide
  dsimp only at h ⊢
  rw [hc] at h
  have hcount : 3 - ((Icc 1 3).filter fun i ↦ mixedA i = 1).card + 1 = 3 := by decide
  simpa only [coe_insert, coe_singleton, hcount] using h

-- With no pairs the unique generator is the empty product, one, regardless of `a 0`.
example :
    let M := AddSubmonoid.closure ({1} : Set ℕ)
    {s | s ∈ M ∧ s ≠ 0 ∧ ∀ x ∈ M, ∀ y ∈ M, x + y = s → x = 0 ∨ y = 0}.ncard = 1 := by
  have h := compoundSequence_embeddingDimension 0 (fun _ ↦ 1) three (by decide) (by decide)
  simpa [compoundSequence_zero] using h

end MetaMathlibExt.CompoundSequenceTest
