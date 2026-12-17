/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerBasic

/-!
# A Poincaré inequality on word balls

For a finite generating family `P` of a group `G` and `f : G → ℝ` with zero sum over the ball
`B(1, r)`, the sum of `f²` over `B(1, r)` is controlled by the energy `∑ |∇f|²` over `B(1, 3r)`:
`|B(r)| ∑_{B(r)} f² ≤ 2 r² |B(2r)| ∑_{B(3r)} |∇f|²`. Writing each `g ∈ B(1, 2r)` as a word of
length at most `2r`, telescoping along the word and applying the Cauchy–Schwarz inequality gives
the bound: a vertex form of B. Kleiner's Poincaré inequality (*A new proof of Gromov's theorem on
groups of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, Theorem 2.2), as stated and
proved in T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, §3.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Group

variable {G ι : Type*} [Group G]

/-- Weighted form of `(a + b)² ≤ 2a² + 2b²`, used to telescope along a word. -/
private theorem sq_add_le_weighted (a b m : ℝ) (hm : 0 < m) :
    (a + b) ^ 2 ≤ (m + 1) / m * a ^ 2 + (m + 1) * b ^ 2 := by
  rw [← sub_nonneg]
  have key : (m + 1) / m * a ^ 2 + (m + 1) * b ^ 2 - (a + b) ^ 2 = (a - m * b) ^ 2 / m := by
    field_simp
    ring
  rw [key]
  positivity

/-- Telescoping along a word `l`: for `B ⊆ B(1, ρ)`, the sum over `x ∈ B` of
`(f (x * w) - f x)²`, where `w` is the product of `l`, is at most `|l|²` times the energy of `f`
on `B(1, ρ + |l|)`. -/
private theorem sum_sq_sub_wordProd_le [Fintype ι] (P : Generators G ι) (f : G → ℝ)
    (l : List (ι × Bool)) :
    ∀ (B : Finset G) (ρ : ℕ), B ⊆ ball P ρ →
      ∑ x ∈ B, (f (x * P.wordProd l) - f x) ^ 2 ≤
        (l.length : ℝ) ^ 2 * ∑ y ∈ ball P (ρ + l.length), gradSq P f y := by
  classical
  induction l with
  | nil => intro B ρ _; simp [Generators.wordProd_nil]
  | cons s l ih =>
    intro B ρ hB
    have hw : P.wordProd (s :: l) = letter P s * P.wordProd l := by
      rw [show s :: l = [s] ++ l from rfl, Generators.wordProd_append,
        wordProd_singleton_eq_letter]
    have hb : ∑ x ∈ B, (f (x * letter P s) - f x) ^ 2 ≤
        ∑ y ∈ ball P (ρ + (l.length + 1)), gradSq P f y := by
      calc _ ≤ ∑ x ∈ B, gradSq P f x := Finset.sum_le_sum fun x _ => sq_sub_le_gradSq P f x s
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hB.trans (ball_mono (by omega)))
            fun _ _ _ => gradSq_nonneg P f _
    have ha : ∑ x ∈ B, (f (x * letter P s * P.wordProd l) - f (x * letter P s)) ^ 2 ≤
        (l.length : ℝ) ^ 2 * ∑ y ∈ ball P (ρ + (l.length + 1)), gradSq P f y := by
      have hB' : B.image (· * letter P s) ⊆ ball P (ρ + 1) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact mul_letter_mem_ball ρ (hB hx) s
      have h := ih _ _ hB'
      rw [Finset.sum_image (fun x _ y _ h => mul_right_cancel h)] at h
      rwa [show ρ + 1 + l.length = ρ + (l.length + 1) by omega] at h
    rw [hw]
    simp only [List.length_cons]
    push_cast
    rcases Nat.eq_zero_or_pos l.length with h0 | hpos
    · obtain rfl : l = [] := List.length_eq_zero_iff.1 h0
      simpa [Generators.wordProd_nil] using hb
    · have hm : (0 : ℝ) < l.length := Nat.cast_pos.2 hpos
      calc ∑ x ∈ B, (f (x * (letter P s * P.wordProd l)) - f x) ^ 2
          ≤ ∑ x ∈ B, ((l.length + 1) / l.length *
              (f (x * letter P s * P.wordProd l) - f (x * letter P s)) ^ 2 +
              (l.length + 1) * (f (x * letter P s) - f x) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := sq_add_le_weighted (f (x * letter P s * P.wordProd l) - f (x * letter P s))
              (f (x * letter P s) - f x) _ hm
            rw [← mul_assoc]
            convert this using 2
            ring
        _ = (l.length + 1) / l.length *
              ∑ x ∈ B, (f (x * letter P s * P.wordProd l) - f (x * letter P s)) ^ 2 +
            (l.length + 1) * ∑ x ∈ B, (f (x * letter P s) - f x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ (l.length + 1) / l.length *
              ((l.length : ℝ) ^ 2 * ∑ y ∈ ball P (ρ + (l.length + 1)), gradSq P f y) +
            (l.length + 1) * ∑ y ∈ ball P (ρ + (l.length + 1)), gradSq P f y := by
            gcongr
        _ = ((l.length : ℝ) + 1) ^ 2 * ∑ y ∈ ball P (ρ + (l.length + 1)), gradSq P f y := by
            field_simp

/-- **Poincaré inequality on word balls.** If `f : G → ℝ` has zero sum over the word ball
`B(1, r)` of a finite generating family `P`, then
`|B(r)| ∑_{x ∈ B(r)} f(x)² ≤ 2 r² |B(2r)| ∑_{x ∈ B(3r)} |∇f(x)|²`. -/
theorem poincare [Fintype ι] (P : Generators G ι) (f : G → ℝ) (r : ℕ)
    (hf : ∑ x ∈ ball P r, f x = 0) :
    (P.growth r : ℝ) * ∑ x ∈ ball P r, f x ^ 2 ≤
      2 * (r : ℝ) ^ 2 * P.growth (2 * r) * ∑ x ∈ ball P (3 * r), gradSq P f x := by
  classical
  set B := ball P r with hBdef
  set E := ∑ x ∈ ball P (3 * r), gradSq P f x with hEdef
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => gradSq_nonneg P f _
  have h1 : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 = 2 * (B.card : ℝ) * ∑ x ∈ B, f x ^ 2 := by
    have hxy : ∀ x y, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * f x * f y := fun x y => by ring
    simp only [hxy, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, hf, mul_zero, sub_zero]
    ring
  have h2 : ∑ x ∈ B, ∑ y ∈ B, (f x - f y) ^ 2 ≤
      ∑ g ∈ ball P (2 * r), ∑ x ∈ B, (f (x * g) - f x) ^ 2 := by
    rw [Finset.sum_comm (s := ball P (2 * r))]
    refine Finset.sum_le_sum fun x hx => ?_
    calc ∑ y ∈ B, (f x - f y) ^ 2 = ∑ y ∈ B, (f (x * (x⁻¹ * y)) - f x) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_inv_cancel_left]
          ring
      _ = ∑ g ∈ B.image (x⁻¹ * ·), (f (x * g) - f x) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel h)]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
          intro g hg
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
          rw [two_mul]
          exact mul_mem_ball (inv_mem_ball.2 hx) hy
  have h3 : ∀ g ∈ ball P (2 * r), ∑ x ∈ B, (f (x * g) - f x) ^ 2 ≤ (2 * r : ℝ) ^ 2 * E := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 (mem_ball.1 hg)
    refine (sum_sq_sub_wordProd_le P f l B r subset_rfl).trans ?_
    have hl' : (l.length : ℝ) ≤ 2 * r := by exact_mod_cast hl
    refine mul_le_mul (by gcongr) ?_ (Finset.sum_nonneg fun _ _ => gradSq_nonneg P f _)
      (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (ball_mono (by omega))
      fun _ _ _ => gradSq_nonneg P f _
  have h4 : ∑ g ∈ ball P (2 * r), ∑ x ∈ B, (f (x * g) - f x) ^ 2 ≤
      (P.growth (2 * r) : ℝ) * ((2 * r : ℝ) ^ 2 * E) := by
    calc _ ≤ ∑ g ∈ ball P (2 * r), (2 * r : ℝ) ^ 2 * E := Finset.sum_le_sum h3
      _ = _ := by rw [Finset.sum_const, card_ball, nsmul_eq_mul]
  have hV : (B.card : ℝ) = P.growth r := by rw [hBdef, card_ball]
  rw [← hV]
  nlinarith [h1, h2, h4]

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic
