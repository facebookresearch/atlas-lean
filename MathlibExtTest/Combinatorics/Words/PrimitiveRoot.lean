/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.LyndonWord
import MathlibExt.Combinatorics.Words.PrimitiveRoot

namespace MathlibExtTest.Combinatorics.Words.PrimitiveRoot

open MetaMathlibExt

/-! Concrete primitive words, decided through their pairwise distinct rotations. -/

theorem isPrimitiveWord_zero : IsPrimitiveWord ([0] : List ℕ) :=
  isPrimitiveWord_iff_nodup_cyclicPermutations.mpr (by decide)

theorem isPrimitiveWord_one : IsPrimitiveWord ([1] : List ℕ) :=
  isPrimitiveWord_iff_nodup_cyclicPermutations.mpr (by decide)

theorem isPrimitiveWord_zero_one : IsPrimitiveWord ([0, 1] : List ℕ) :=
  isPrimitiveWord_iff_nodup_cyclicPermutations.mpr (by decide)

theorem isPrimitiveWord_zero_zero_one : IsPrimitiveWord ([0, 0, 1] : List ℕ) :=
  isPrimitiveWord_iff_nodup_cyclicPermutations.mpr (by decide)

theorem not_isPrimitiveWord_zero_zero : ¬IsPrimitiveWord ([0, 0] : List ℕ) := by
  rw [isPrimitiveWord_iff_nodup_cyclicPermutations]
  decide

/-! Item 1 gives a word a primitive root, and item 2 identifies it. -/

/-- The word `010101` has the primitive root `01`, with exponent `3`. -/
example : ∃ (R : List ℕ) (k : ℕ), IsPrimitiveWord R ∧
    (List.replicate k R).flatten = [0, 1, 0, 1, 0, 1] ∧ R = [0, 1] ∧ k = 3 := by
  obtain ⟨R, k, hR, hk, h⟩ :=
    exists_isPrimitiveWord_and_unique.1 ([0, 1, 0, 1, 0, 1] : List ℕ) (by simp)
  exact ⟨R, k, hR, h, exists_isPrimitiveWord_and_unique.2 R [0, 1] k 3 hR
    isPrimitiveWord_zero_one hk (by decide) (h.trans (by decide))⟩

/-- Every way of writing `001001` as a power of a primitive word is `(001)^2`. -/
example (R : List ℕ) (k : ℕ) (hR : IsPrimitiveWord R) (hk : 1 ≤ k)
    (h : (List.replicate k R).flatten = [0, 0, 1, 0, 0, 1]) : R = [0, 0, 1] ∧ k = 2 :=
  exists_isPrimitiveWord_and_unique.2 R [0, 0, 1] k 2 hR isPrimitiveWord_zero_zero_one hk
    (by decide) (h.trans (by decide))

/-- A primitive word is its own primitive root, with exponent `1`. -/
example {α : Type*} (W R : List α) (k : ℕ) (hW : IsPrimitiveWord W) (hR : IsPrimitiveWord R)
    (hk : 1 ≤ k) (h : (List.replicate k R).flatten = W) : R = W ∧ k = 1 :=
  exists_isPrimitiveWord_and_unique.2 R W k 1 hR hW hk le_rfl (by simpa using h)

/-! The hypotheses cannot all be dropped: item 1 fails for the empty word, and item 2 fails when
both exponents are `0` or when a base is not primitive. -/

/-- The empty word is no power `R^k` of a primitive word `R` with `k ≥ 1`. -/
example :
    ¬∃ (R : List ℕ) (k : ℕ), IsPrimitiveWord R ∧ 1 ≤ k ∧ (List.replicate k R).flatten = [] := by
  rintro ⟨R, k, hR, hk, h⟩
  have hk0 : k ≠ 0 := by omega
  simp [hk0] at h
  exact hR.1 h

/-- With both exponents `0`, the distinct primitive words `0` and `1` have equal powers. -/
example : IsPrimitiveWord ([0] : List ℕ) ∧ IsPrimitiveWord ([1] : List ℕ) ∧
    (List.replicate 0 [0]).flatten = (List.replicate 0 ([1] : List ℕ)).flatten ∧
    ([0] : List ℕ) ≠ [1] :=
  ⟨isPrimitiveWord_zero, isPrimitiveWord_one, rfl, by decide⟩

/-- Without the primitivity of `00`, `(00)^1 = 0^2` with distinct bases and exponents. -/
example : ¬IsPrimitiveWord ([0, 0] : List ℕ) ∧ IsPrimitiveWord ([0] : List ℕ) ∧
    (List.replicate 1 [0, 0]).flatten = (List.replicate 2 ([0] : List ℕ)).flatten ∧
    ([0, 0] : List ℕ) ≠ [0] ∧ 1 ≠ 2 :=
  ⟨not_isPrimitiveWord_zero_zero, isPrimitiveWord_zero, rfl, by decide, by decide⟩

/--
info: 'MetaMathlibExt.exists_isPrimitiveWord_and_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_isPrimitiveWord_and_unique

end MathlibExtTest.Combinatorics.Words.PrimitiveRoot
