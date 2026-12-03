/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.Sl2LefschetzDecomposition

@[expose] public section

namespace MathlibExtTest.Algebra.Lie.Sl2LefschetzDecomposition

open Module.End

/-! ### A two-dimensional example: `ℚ²` with `n = 1` -/

/-- The grading of `ℚ × ℚ` with the first axis in degree `0` and the second in degree `2`. -/
def planeGrade (k : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if k = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if k = 2 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

/-- `(a, b) ↦ (0, a)`, of degree `+2`. -/
def planeL : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)

/-- `(a, b) ↦ (b, 0)`, of degree `-2`. -/
def planeΛ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

theorem mem_planeGrade {k : ℤ} {x : ℚ × ℚ} :
    x ∈ planeGrade k ↔ (k = 0 ∧ x.2 = 0) ∨ (k = 2 ∧ x.1 = 0) ∨ x = 0 := by
  unfold planeGrade
  split_ifs with h0 h2
  · subst h0
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · rintro (⟨-, hx⟩ | ⟨h, -⟩ | rfl)
      · exact ⟨x.1, by ext <;> simp [hx]⟩
      · omega
      · exact Submodule.zero_mem _
  · subst h2
    constructor
    · rintro ⟨b, rfl⟩
      simp
    · rintro (⟨h, -⟩ | ⟨-, hx⟩ | rfl)
      · omega
      · exact ⟨x.2, by ext <;> simp [hx]⟩
      · exact Submodule.zero_mem _
  · rw [Submodule.mem_bot]
    constructor
    · exact fun h => Or.inr (Or.inr h)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
      · exact absurd h h0
      · exact absurd h h2
      · exact h

theorem isLefschetzPair : IsLefschetzPair planeL planeΛ planeGrade 1 where
  apply_mem_of_mem k x hx := by
    rw [mem_planeGrade] at hx ⊢
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, hx⟩ | rfl
    · simp [planeL]
    · right; right
      ext <;> simp [planeL, hx]
    · simp [planeL]
  apply_mem_of_mem' k x hx := by
    rw [mem_planeGrade] at hx ⊢
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, -⟩ | rfl
    · right; right
      ext <;> simp [planeΛ, hx]
    · simp [planeΛ]
    · simp [planeΛ]
  sub_apply_eq k x hx := by
    rw [mem_planeGrade] at hx
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | rfl
    · ext <;> simp [planeL, planeΛ, hx]
    · ext <;> simp [planeL, planeΛ, hx]
    · simp
  grade_eq_bot_of_lt k hk := by
    unfold planeGrade
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  grade_eq_bot_of_gt k hk := by
    unfold planeGrade
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

-- Hard Lefschetz: `L` maps degree `0` bijectively onto degree `2`.
example : Set.BijOn ⇑(planeL ^ 1) (planeGrade 0 : Set (ℚ × ℚ)) (planeGrade 2) :=
  isLefschetzPair.bijOn_pow (k := 0) (m := 1) (by norm_num)

-- The decomposition in degree `2`: everything is `L` of a primitive vector of degree `0`.
example :
    ⨆ r : ℕ, (lefschetzPrimitive planeΛ planeGrade (2 - 2 * r)).map (planeL ^ r) = planeGrade 2 :=
  isLefschetzPair.iSup_map_pow_lefschetzPrimitive 2

-- Degree `2 > n` has no nonzero primitive vectors; `(0, 1)` is not killed by `planeΛ`.
example : planeΛ (0, 1) ≠ 0 := by
  intro h
  have := isLefschetzPair.eq_zero_of_mem_lefschetzPrimitive_of_lt (j := 2) (p := (0, 1))
    ⟨mem_planeGrade.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩ (by norm_num)
  simp at this

-- A primitive vector of degree `0` is killed by `L ^ 2` but not by `L`.
example : (planeL ^ 2) (1, 0) = 0 :=
  isLefschetzPair.pow_apply_eq_zero_of_mem_lefschetzPrimitive (j := 0)
    ⟨mem_planeGrade.mpr (Or.inl ⟨rfl, rfl⟩), by simp [planeΛ]⟩ (by norm_num)

example : (planeL ^ 1) (1, 0) ≠ 0 := by
  rw [Ne, isLefschetzPair.pow_apply_eq_zero_iff_of_mem_lefschetzPrimitive (j := 0)
    ⟨mem_planeGrade.mpr (Or.inl ⟨rfl, rfl⟩), by simp [planeΛ]⟩ (by norm_num)]
  simp

-- The primitive criterion on the plane (`n = 1`): in degree `0`, `(1, 0)` is primitive, as it is
-- killed by `L ^ (1 - 0 + 1)`; in degree `2 > n` the exponent is `0`, so the nonzero `(0, 1)` is
-- not primitive.
example : (1, 0) ∈ lefschetzPrimitive planeΛ planeGrade 0 := by
  rw [isLefschetzPair.mem_lefschetzPrimitive_iff_pow_apply_eq_zero
    (mem_planeGrade.mpr (Or.inl ⟨rfl, rfl⟩))]
  norm_num [pow_succ, planeL]

example : (0, 1) ∉ lefschetzPrimitive planeΛ planeGrade 2 := by
  rw [isLefschetzPair.mem_lefschetzPrimitive_iff_pow_apply_eq_zero
    (mem_planeGrade.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
  norm_num

/-! ### General statements -/

attribute [local instance] LieRing.ofAssociativeRing in
-- For grades supported in `[0, 2n]`, an `sl₂`-triple with `H` acting by `k - n` on degree `k`,
-- `L` of degree `+2` and `Λ` of degree `-2` gives a Lefschetz pair.
example {K A : Type*} [Field K] [AddCommGroup A] [Module K A] {H L Λ : Module.End K A}
    (t : IsSl2Triple H L Λ) {grade : ℤ → Submodule K A} {n : ℕ}
    (hH : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → H x = ((k - n : ℤ) : K) • x)
    (hL : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → L x ∈ grade (k + 2))
    (hΛ : ∀ ⦃k : ℤ⦄ ⦃x : A⦄, x ∈ grade k → Λ x ∈ grade (k - 2))
    (hlt : ∀ ⦃k : ℤ⦄, k < 0 → grade k = ⊥) (hgt : ∀ ⦃k : ℤ⦄, 2 * (n : ℤ) < k → grade k = ⊥) :
    IsLefschetzPair L Λ grade n :=
  .of_lie_eq t.lie_e_f hH hL hΛ hlt hgt

-- `finrank` is symmetric about the middle degree, without any finiteness assumption.
example {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A]
    {L Λ : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ} (h : IsLefschetzPair L Λ grade n)
    (k : ℤ) (hk : k ≤ n) :
    Module.finrank K (grade k) = Module.finrank K (grade (2 * n - k)) :=
  h.finrank_grade_eq hk

-- The primitive criterion in every degree, with the truncated exponent `max(0, n - k + 1)`.
example {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A]
    {L Λ : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ} (h : IsLefschetzPair L Λ grade n)
    {k : ℤ} {x : A} (hx : x ∈ grade k) :
    x ∈ lefschetzPrimitive Λ grade k ↔ (L ^ (n - k + 1).toNat) x = 0 :=
  h.mem_lefschetzPrimitive_iff_pow_apply_eq_zero hx

-- The decomposition is direct, in every degree.
example {K A : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A]
    {L Λ : Module.End K A} {grade : ℤ → Submodule K A} {n : ℕ} (h : IsLefschetzPair L Λ grade n)
    (k : ℤ) : iSupIndep fun r : ℕ => (lefschetzPrimitive Λ grade (k - 2 * r)).map (L ^ r) :=
  h.iSupIndep_map_pow_lefschetzPrimitive k

end MathlibExtTest.Algebra.Lie.Sl2LefschetzDecomposition
