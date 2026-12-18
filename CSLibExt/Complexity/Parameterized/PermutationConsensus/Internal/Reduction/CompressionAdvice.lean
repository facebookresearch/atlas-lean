/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.HalvingCover
import Mathlib.Tactic.NormNum

/-! # Short advice from an OR-compression

If the tuples of `T m` instances of length `m` are compressed by `c` into words of length at most
`ℓ m` with `ℓ m + 1 ≤ T m`, and `c` preserves the OR of the answers, then for each `m` there is a
set of at most `m + 1` short words such that every no-instance of length `m` lies in a tuple
compressed to one of these words, and every tuple compressed to one of these words consists of
no-instances.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.CompressionAdvice

open Finset HalvingCover

/-- All bit lists of length at most `ℓ`. -/
def shortWords (ℓ : ℕ) : Finset (List Bool) :=
  (Finset.range (ℓ + 1)).biUnion fun k => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

lemma mem_shortWords {ℓ : ℕ} {y : List Bool} : y ∈ shortWords ℓ ↔ y.length ≤ ℓ := by
  unfold shortWords
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, a, rfl⟩
    simpa using Nat.lt_succ_iff.mp hk
  · intro h
    refine ⟨y.length, Nat.lt_succ_of_le h, fun i => y.get i, ?_⟩
    exact List.ofFn_get y

lemma sum_two_pow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_shortWords (ℓ : ℕ) : (shortWords ℓ).card < 2 ^ (ℓ + 1) := by
  unfold shortWords
  calc _ ≤ ∑ k ∈ Finset.range (ℓ + 1),
        ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (ℓ + 1), 2 ^ k := by
        apply Finset.sum_le_sum
        intro k _
        refine (Finset.card_image_le).trans ?_
        simp
    _ < 2 ^ (ℓ + 1) := by
        have := sum_two_pow_lt (ℓ + 1)
        omega

open scoped Classical in
/-- The no-instances of length `m`. -/
noncomputable def noWords (S : List Bool → Prop) (m : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin m → Bool)).image List.ofFn).filter fun x => ¬ S x

lemma mem_noWords {S : List Bool → Prop} {m : ℕ} {x : List Bool} :
    x ∈ noWords S m ↔ x.length = m ∧ ¬ S x := by
  classical
  unfold noWords
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨hl, h⟩
    subst hl
    exact ⟨⟨fun i => x.get i, List.ofFn_get x⟩, h⟩

lemma card_noWords_le (S : List Bool → Prop) (m : ℕ) : (noWords S m).card ≤ 2 ^ m := by
  classical
  unfold noWords
  refine (Finset.card_filter_le _ _).trans ?_
  refine Finset.card_image_le.trans ?_
  simp

/-- **Short advice.** -/
theorem exists_advice (S : List Bool → Prop) (c : List (List Bool) → List Bool)
    (H1 : ∀ xs ys, c xs = c ys → ((∃ x ∈ xs, S x) ↔ (∃ y ∈ ys, S y)))
    (T ℓ : ℕ → ℕ) (hT : ∀ m, 1 ≤ T m) (hℓ : ∀ m, ℓ m + 1 ≤ T m)
    (H2 : ∀ m xs, xs.length = T m → (∀ x ∈ xs, x.length = m) → (c xs).length ≤ ℓ m) (m : ℕ) :
    ∃ Ys : Finset (List Bool), Ys.card ≤ m + 1 ∧ (∀ y ∈ Ys, y.length ≤ ℓ m) ∧
      (∀ y ∈ Ys, ∀ ys, c ys = y → ∀ x ∈ ys, ¬ S x) ∧
      ∀ x, x.length = m → ¬ S x → ∃ y ∈ Ys, ∃ xs : List (List Bool), xs.length = T m ∧
        (∀ z ∈ xs, z.length = m) ∧ x ∈ xs ∧ c xs = y := by
  classical
  let V := noWords S m
  let Y := shortWords (ℓ m)
  let F : (Fin (T m) → List Bool) → List Bool := fun s => c (List.ofFn s)
  have hY : Y.card ≤ 2 ^ (T m) := by
    have h1 : Y.card < 2 ^ (ℓ m + 1) := card_shortWords (ℓ m)
    have h2 : 2 ^ (ℓ m + 1) ≤ 2 ^ (T m) := Nat.pow_le_pow_right Nat.two_pos (hℓ m)
    omega
  have hF : ∀ s : Fin (T m) → List Bool, (∀ i, s i ∈ V) → F s ∈ Y := by
    intro s hs
    rw [mem_shortWords]
    apply H2 m _ (by simp)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (mem_noWords.mp (hs i)).1
  obtain ⟨Ys, hYsY, hYsc, hYsS, hcov⟩ :=
    exists_small_cover (T m) (hT m) Y F hY V hF
  refine ⟨Ys, ?_, fun y hy => mem_shortWords.mp (hYsY hy), ?_, ?_⟩
  · refine hYsc.trans ?_
    have : Nat.size V.card ≤ m + 1 := by
      rw [Nat.size_le]
      exact lt_of_le_of_lt (card_noWords_le S m) (Nat.pow_lt_pow_right (by decide) (by omega))
    exact this
  · intro y hy ys hys x hx hSx
    obtain ⟨s, hs, hFs⟩ := hYsS y hy
    have h1 := H1 ys (List.ofFn s) (by rw [hys]; exact hFs.symm)
    have : ∃ y ∈ List.ofFn s, S y := by
      rw [← h1]; exact ⟨x, hx, hSx⟩
    obtain ⟨z, hz, hSz⟩ := this
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact (mem_noWords.mp (hs i)).2 hSz
  · intro x hl hnS
    have hxV : x ∈ V := mem_noWords.mpr ⟨hl, hnS⟩
    obtain ⟨y, hy, s, hs, hFs, i, hi⟩ := hcov x hxV
    refine ⟨y, hy, List.ofFn s, by simp, ?_, ?_, hFs⟩
    · intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      exact (mem_noWords.mp (hs j)).1
    · exact List.mem_ofFn.mpr ⟨i, hi⟩

end Cslib.Complexity.PermutationConsensus.CompressionAdvice
