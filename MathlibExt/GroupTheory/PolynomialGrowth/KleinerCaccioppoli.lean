/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerBasic

/-!
# A reverse Poincaré (Caccioppoli) inequality for harmonic functions

For a harmonic function `f` on a group with a finite generating family `P` and `r ≥ 1`, the
energy of `f` on the ball `B(1, r)` is controlled by the sum of `f²` on `B(1, 2r)`:
`r² ∑_{B(r)} |∇f|² ≤ 8 · |ι × Bool| · ∑_{B(2r)} f²`. The proof multiplies `Δf = 0` by `f φ²` for a
cutoff `φ` equal to `1` on `B(r)`, vanishing off `B(2r)` and changing by at most `1/r` along
each edge, and sums by parts over the edges of the Cayley graph (B. Kleiner, *A new proof of
Gromov's theorem on groups of polynomial growth*, J. Amer. Math. Soc. 23 (2010), 815–829, §3).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Kleiner

open Group

variable {G ι : Type*} [Group G]

private theorem wordLength_mul_letter_le (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength (x * letter P s) ≤ P.wordLength x + 1 :=
  (P.wordLength_mul_le _ _).trans (Nat.add_le_add_left (wordLength_letter_le P s) _)

private theorem wordLength_le_mul_letter (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength x ≤ P.wordLength (x * letter P s) + 1 := by
  have h := (P.wordLength_mul_le (x * letter P s) (letter P s)⁻¹)
  rw [mul_inv_cancel_right, P.wordLength_inv] at h
  exact h.trans (Nat.add_le_add_left (wordLength_letter_le P s) _)

private theorem letter_inv' (P : Generators G ι) (s : ι × Bool) :
    (letter P s)⁻¹ = letter P (s.1, !s.2) := by
  obtain ⟨i, b⟩ := s
  exact letter_inv P i b

/-- Summation by parts over the edges of the Cayley graph: if `f` is harmonic and `ψ` vanishes
off `A`, where every neighbour `y * s⁻¹` of a point `y ∈ A` lies in `Ω`, then
`∑_{x ∈ Ω} ∑ₛ (f (x s) - f x) (ψ (x s) - ψ x) = 0`. -/
private theorem sum_mul_sub_eq_zero [Fintype ι] (P : Generators G ι) {f : G → ℝ}
    (hf : IsHarmonic P f) (ψ : G → ℝ) (Ω A : Finset G) (hψ : ∀ y ∉ A, ψ y = 0)
    (hA : ∀ y ∈ A, ∀ s, y * (letter P s)⁻¹ ∈ Ω) :
    ∑ x ∈ Ω, ∑ s, (f (x * letter P s) - f x) * (ψ (x * letter P s) - ψ x) = 0 := by
  classical
  have e1 : ∀ x, ∑ s, (f (x * letter P s) - f x) * (ψ (x * letter P s) - ψ x) =
      ∑ s, (f (x * letter P s) - f (x * letter P s * (letter P s)⁻¹)) * ψ (x * letter P s) -
        ψ x * laplacian P f x := by
    intro x
    rw [laplacian, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_inv_cancel_right]
    ring
  simp only [e1, hf _, mul_zero, sub_zero]
  rw [Finset.sum_comm]
  have e2 : ∀ s, ∑ x ∈ Ω, (f (x * letter P s) - f (x * letter P s * (letter P s)⁻¹)) *
      ψ (x * letter P s) = ∑ y ∈ A, (f y - f (y * (letter P s)⁻¹)) * ψ y := by
    intro s
    rw [← Finset.sum_image (f := fun y => (f y - f (y * (letter P s)⁻¹)) * ψ y)
      (fun a _ b _ h => mul_right_cancel h)]
    symm
    refine Finset.sum_subset (fun y hy => Finset.mem_image.2 ⟨_, hA y hy s, ?_⟩) ?_
    · simp
    · intro y _ hy
      rw [hψ y hy, mul_zero]
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.sum_mul]
  have e3 : ∑ s : ι × Bool, (f y - f (y * (letter P s)⁻¹)) = -laplacian P f y := by
    rw [laplacian, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      (show Function.Involutive (fun s : ι × Bool => (s.1, !s.2)) from fun s => by simp).toPerm
      _ _ fun s => ?_
    simp [letter_inv']
  rw [e3, hf y, neg_zero, zero_mul]

/-- The cutoff `φ(x) = max 0 (min 1 (2 - |x| / r))`. -/
private noncomputable def cutoff (P : Generators G ι) (r : ℕ) (x : G) : ℝ :=
  max 0 (min 1 (2 - (P.wordLength x : ℝ) / r))

private theorem abs_clamp_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

private theorem cutoff_eq_one {P : Generators G ι} {r : ℕ} (hr : 0 < r) {x : G}
    (hx : P.wordLength x ≤ r) : cutoff P r x = 1 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h : (P.wordLength x : ℝ) / r ≤ 1 := by
    rw [div_le_one hr']
    exact_mod_cast hx
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_eq_zero {P : Generators G ι} {r : ℕ} (hr : 0 < r) {x : G}
    (hx : 2 * r ≤ P.wordLength x) : cutoff P r x = 0 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h : 2 ≤ (P.wordLength x : ℝ) / r := by
    rw [le_div_iff₀ hr']
    exact_mod_cast hx
  rw [cutoff, max_eq_left (min_le_right _ _ |>.trans (by linarith))]

private theorem abs_cutoff_mul_letter_sub_le (P : Generators G ι) {r : ℕ} (hr : 0 < r) (x : G)
    (s : ι × Bool) : |cutoff P r (x * letter P s) - cutoff P r x| ≤ 1 / r := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h1 : (P.wordLength (x * letter P s) : ℝ) ≤ P.wordLength x + 1 := by
    exact_mod_cast wordLength_mul_letter_le P x s
  have h2 : (P.wordLength x : ℝ) ≤ P.wordLength (x * letter P s) + 1 := by
    exact_mod_cast wordLength_le_mul_letter P x s
  refine (abs_clamp_sub_le _ _).trans ?_
  rw [show 2 - (P.wordLength (x * letter P s) : ℝ) / r - (2 - (P.wordLength x : ℝ) / r) =
      ((P.wordLength x : ℝ) - P.wordLength (x * letter P s)) / r by ring, abs_div,
    abs_of_pos hr']
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hr'.le

/-- **Reverse Poincaré inequality.** If `f : G → ℝ` is harmonic for a finite generating family
`P` and `0 < r`, then `r² ∑_{x ∈ B(r)} |∇f(x)|² ≤ 8 · |ι × Bool| · ∑_{x ∈ B(2r)} f(x)²`. -/
theorem caccioppoli [Fintype ι] (P : Generators G ι) {f : G → ℝ} (hf : IsHarmonic P f) {r : ℕ}
    (hr : 0 < r) :
    (r : ℝ) ^ 2 * ∑ x ∈ ball P r, gradSq P f x ≤
      8 * Fintype.card (ι × Bool) * ∑ x ∈ ball P (2 * r), f x ^ 2 := by
  classical
  set n : ℝ := (Fintype.card (ι × Bool) : ℝ) with hn
  set Ω := ball P (2 * r) with hΩ
  set φ := cutoff P r with hφ
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hparts : ∑ x ∈ Ω, ∑ s, (f (x * letter P s) - f x) *
      (f (x * letter P s) * φ (x * letter P s) ^ 2 - f x * φ x ^ 2) = 0 := by
    refine sum_mul_sub_eq_zero P hf (fun y => f y * φ y ^ 2) Ω (ball P (2 * r - 1)) ?_ ?_
    · intro y hy
      rw [mem_ball, not_le] at hy
      have : φ y = 0 := cutoff_eq_zero hr (by omega)
      simp [this]
    · intro y hy s
      refine mem_ball.2 ((P.wordLength_mul_le _ _).trans ?_)
      rw [P.wordLength_inv]
      have := wordLength_letter_le P s
      have := mem_ball.1 hy
      omega
  have key : ∀ a b p q : ℝ, (b - a) ^ 2 * (p ^ 2 + q ^ 2) / 4 ≤
      (a ^ 2 + b ^ 2) * (q - p) ^ 2 + (b - a) * (b * q ^ 2 - a * p ^ 2) := by
    intro a b p q
    nlinarith [sq_nonneg ((b - a) * (q + p) + 2 * ((b + a) * (q - p))),
      sq_nonneg ((b - a) * (q - p))]
  set F : G → ℝ := fun y => if y ∈ Ω then f y ^ 2 else 0 with hF
  have hR : ∀ x ∈ Ω, ∀ s, (f x ^ 2 + f (x * letter P s) ^ 2) *
      (φ (x * letter P s) - φ x) ^ 2 ≤ (1 / r) ^ 2 * (f x ^ 2 + F (x * letter P s)) := by
    intro x hx s
    by_cases hxs : x * letter P s ∈ Ω
    · have hFx : F (x * letter P s) = f (x * letter P s) ^ 2 := by simp [hF, hxs]
      rw [hFx]
      have h1 : (φ (x * letter P s) - φ x) ^ 2 ≤ (1 / r) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutoff_mul_letter_sub_le P hr x s) 2
      rw [mul_comm ((1 / (r : ℝ)) ^ 2)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [hΩ, mem_ball, not_le] at hxs
      have hq : φ (x * letter P s) = 0 := cutoff_eq_zero hr hxs.le
      have hp : φ x = 0 := cutoff_eq_zero hr (by
        have := wordLength_mul_letter_le P x s
        omega)
      rw [hp, hq, sub_zero, zero_pow two_ne_zero, mul_zero]
      have hF0 : 0 ≤ F (x * letter P s) := by
        simp only [hF]
        split_ifs <;> positivity
      positivity
  have hFsum : ∀ s, ∑ x ∈ Ω, F (x * letter P s) ≤ ∑ x ∈ Ω, f x ^ 2 := by
    intro s
    calc ∑ x ∈ Ω, F (x * letter P s) = ∑ y ∈ Ω.image (· * letter P s), F y :=
          (Finset.sum_image (fun a _ b _ h => mul_right_cancel h)).symm
      _ = ∑ y ∈ Ω.image (· * letter P s) ∩ Ω, f y ^ 2 := by
          simp only [hF]
          rw [Finset.sum_ite_mem]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ => sq_nonneg _
  have hRHS : ∑ x ∈ Ω, ∑ s, (f x ^ 2 + f (x * letter P s) ^ 2) *
      (φ (x * letter P s) - φ x) ^ 2 ≤ (1 / r) ^ 2 * (2 * n * ∑ x ∈ Ω, f x ^ 2) := by
    calc _ ≤ ∑ x ∈ Ω, ∑ s, (1 / (r : ℝ)) ^ 2 * (f x ^ 2 + F (x * letter P s)) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun s _ => hR x hx s
      _ = (1 / r) ^ 2 * ∑ x ∈ Ω, ∑ s, (f x ^ 2 + F (x * letter P s)) := by
          simp_rw [Finset.mul_sum]
      _ = (1 / r) ^ 2 * (n * ∑ x ∈ Ω, f x ^ 2 + ∑ s, ∑ x ∈ Ω, F (x * letter P s)) := by
          rw [hn, Finset.sum_comm (s := Finset.univ)]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ ≤ (1 / r) ^ 2 * (n * ∑ x ∈ Ω, f x ^ 2 + ∑ _s : ι × Bool, ∑ x ∈ Ω, f x ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun s _ => hFsum s))
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hLHS : (1 / 4) * ∑ x ∈ ball P r, gradSq P f x ≤
      ∑ x ∈ Ω, ∑ s, (f (x * letter P s) - f x) ^ 2 * (φ x ^ 2 + φ (x * letter P s) ^ 2) / 4 := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ x ∈ ball P r, ∑ s,
          (f (x * letter P s) - f x) ^ 2 * (φ x ^ 2 + φ (x * letter P s) ^ 2) / 4 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [gradSq, Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ => ?_
          have hp : φ x = 1 := cutoff_eq_one hr (mem_ball.1 hx)
          rw [hp]
          nlinarith [mul_nonneg (sq_nonneg (f (x * letter P s) - f x))
            (sq_nonneg (φ (x * letter P s)))]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (ball_mono (by omega)) fun x _ _ => ?_
          exact Finset.sum_nonneg fun s _ => by positivity
  have hmid : ∑ x ∈ Ω, ∑ s,
      (f (x * letter P s) - f x) ^ 2 * (φ x ^ 2 + φ (x * letter P s) ^ 2) / 4 ≤
      ∑ x ∈ Ω, ∑ s, (f x ^ 2 + f (x * letter P s) ^ 2) * (φ (x * letter P s) - φ x) ^ 2 := by
    calc _ ≤ ∑ x ∈ Ω, ∑ s, ((f x ^ 2 + f (x * letter P s) ^ 2) *
          (φ (x * letter P s) - φ x) ^ 2 + (f (x * letter P s) - f x) *
          (f (x * letter P s) * φ (x * letter P s) ^ 2 - f x * φ x ^ 2)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => key _ _ _ _
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [hparts, add_zero]
  have htot := hLHS.trans (hmid.trans hRHS)
  calc (r : ℝ) ^ 2 * ∑ x ∈ ball P r, gradSq P f x =
        4 * (r : ℝ) ^ 2 * ((1 / 4) * ∑ x ∈ ball P r, gradSq P f x) := by ring
    _ ≤ 4 * (r : ℝ) ^ 2 * ((1 / r) ^ 2 * (2 * n * ∑ x ∈ Ω, f x ^ 2)) := by gcongr
    _ = _ := by
        field_simp
        ring

end MathlibExt.GroupTheory.PolynomialGrowth.Kleiner
