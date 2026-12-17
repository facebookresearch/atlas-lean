/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerCaccioppoli
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerCovering
public import MathlibExt.GroupTheory.PolynomialGrowth.KleinerPoincare

/-!
# An elliptic estimate for harmonic functions

Let `f` be harmonic for a finite generating family `P` of a group `G`, let `Z ⊆ B(1, R)` be a
`2ρ`-separated set whose `2ρ`-balls cover `B(1, R)`, and suppose that `f` has zero sum over each
ball `B(z, 2ρ)`, `z ∈ Z`. If the local doubling bound `γ(8ρ) ≤ K γ(ρ)` holds and `6ρ ≤ R`, then
`R² ∑_{B(R)} f² ≤ 16 |ι × Bool| K² ρ² ∑_{B(4R)} f²`. The proof combines the Poincaré inequality on
each small ball, the bounded overlap of the enlarged balls, and the reverse Poincaré inequality on
`B(2R)` (B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*, J. Amer.
Math. Soc. 23 (2010), 815–829, §3; T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010).

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.elliptic`: the estimate above.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Group

variable {G ι : Type*} [Group G]

open scoped Classical in
/-- Summing `g` over the balls `B(z, s)`, `z ∈ Z`, counts each point `x` with the number of
centres `z` such that `|z⁻¹ x|_P ≤ s`. -/
theorem sum_sum_ball_mul_eq [Finite ι] (P : Generators G ι) (Z : Finset G) (s : ℕ)
    {T : Finset G} (hT : ∀ z ∈ Z, ballAt P z s ⊆ T) (g : G → ℝ) :
    ∑ z ∈ Z, ∑ y ∈ ball P s, g (z * y) =
      ∑ x ∈ T, ((Z.filter fun z => z⁻¹ * x ∈ ball P s).card : ℝ) * g x := by
  calc ∑ z ∈ Z, ∑ y ∈ ball P s, g (z * y)
      = ∑ z ∈ Z, ∑ x ∈ T, if z⁻¹ * x ∈ ball P s then g x else 0 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [← Finset.sum_filter]
        have : T.filter (fun x => z⁻¹ * x ∈ ball P s) = ballAt P z s := by
          ext x
          simp only [Finset.mem_filter, ← mem_ballAt, and_iff_right_iff_imp]
          exact fun h => hT z hz h
        rw [this, ballAt, Finset.sum_map]
        rfl
    _ = ∑ x ∈ T, ∑ z ∈ Z, if z⁻¹ * x ∈ ball P s then g x else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Elliptic estimate.** Let `f` be harmonic for a finite generating family `P`, let `0 < ρ`,
`6ρ ≤ R` and `γ(8ρ) ≤ K γ(ρ)`. Let `Z ⊆ B(1, R)` be `2ρ`-separated with
`B(1, R) ⊆ ⋃_{z ∈ Z} B(z, 2ρ)`, and suppose `∑_{y ∈ B(1, 2ρ)} f (z y) = 0` for every `z ∈ Z`.
Then `R² ∑_{x ∈ B(R)} f(x)² ≤ 16 |ι × Bool| K² ρ² ∑_{x ∈ B(4R)} f(x)²`. -/
theorem elliptic [Fintype ι] (P : Generators G ι) {f : G → ℝ} (hf : IsHarmonic P f)
    {ρ R : ℕ} (hρ : 0 < ρ) (hR : 6 * ρ ≤ R) {K : ℝ}
    (hK : (P.growth (8 * ρ) : ℝ) ≤ K * P.growth ρ) {Z : Finset G} (hZR : Z ⊆ ball P R)
    (hZ : IsSeparated P (2 * ρ) Z) (hcov : ∀ x ∈ ball P R, ∃ z ∈ Z, z⁻¹ * x ∈ ball P (2 * ρ))
    (hmean : ∀ z ∈ Z, ∑ y ∈ ball P (2 * ρ), f (z * y) = 0) :
    (R : ℝ) ^ 2 * ∑ x ∈ ball P R, f x ^ 2 ≤
      16 * Fintype.card (ι × Bool) * K ^ 2 * (ρ : ℝ) ^ 2 * ∑ x ∈ ball P (4 * R), f x ^ 2 := by
  classical
  have hV : ∀ r, (0 : ℝ) < P.growth r := fun r => by
    exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le r
  have hVm : ∀ {r s : ℕ}, r ≤ s → (P.growth r : ℝ) ≤ P.growth s := fun h => by
    exact_mod_cast P.growth_mono h
  have hK0 : 0 < K := by
    have := (hV (8 * ρ)).trans_le hK
    exact pos_of_mul_pos_left this (hV ρ).le
  -- Step 1: the Poincaré inequality on each small ball.
  have hloc : ∀ z ∈ Z, ∑ y ∈ ball P (2 * ρ), f (z * y) ^ 2 ≤
      8 * (ρ : ℝ) ^ 2 * K * ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) := by
    intro z hz
    have hp := poincare P (fun y => f (z * y)) (2 * ρ) (hmean z hz)
    simp only [gradSq_comp_mul_left] at hp
    rw [show 3 * (2 * ρ) = 6 * ρ by ring, show 2 * (2 * ρ) = 4 * ρ by ring] at hp
    have hE : 0 ≤ ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) :=
      Finset.sum_nonneg fun _ _ => gradSq_nonneg P f _
    have h4 : (P.growth (4 * ρ) : ℝ) ≤ K * P.growth (2 * ρ) :=
      (hVm (by omega)).trans (hK.trans (mul_le_mul_of_nonneg_left (hVm (by omega)) hK0.le))
    refine le_of_mul_le_mul_left ?_ (hV (2 * ρ))
    calc (P.growth (2 * ρ) : ℝ) * ∑ y ∈ ball P (2 * ρ), f (z * y) ^ 2
        ≤ 2 * ((2 * ρ : ℕ) : ℝ) ^ 2 * P.growth (4 * ρ) *
            ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) := hp
      _ ≤ 2 * ((2 * ρ : ℕ) : ℝ) ^ 2 * (K * P.growth (2 * ρ)) *
            ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) := by gcongr
      _ = _ := by push_cast; ring
  -- Step 2: the small balls cover `B(1, R)`.
  have hsub : ∀ s, s ≤ R → ∀ z ∈ Z, ballAt P z s ⊆ ball P (2 * R) := fun s hs z hz =>
    (ballAt_subset_ball (hZR hz) s).trans (ball_mono (by omega))
  have hcover : ∑ x ∈ ball P R, f x ^ 2 ≤ ∑ z ∈ Z, ∑ y ∈ ball P (2 * ρ), f (z * y) ^ 2 := by
    rw [sum_sum_ball_mul_eq P Z (2 * ρ) (hsub (2 * ρ) (by omega)) (fun x => f x ^ 2)]
    calc ∑ x ∈ ball P R, f x ^ 2
        ≤ ∑ x ∈ ball P R,
            ((Z.filter fun z => z⁻¹ * x ∈ ball P (2 * ρ)).card : ℝ) * f x ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨z, hz, hzx⟩ := hcov x hx
          have : (1 : ℝ) ≤ (Z.filter fun z => z⁻¹ * x ∈ ball P (2 * ρ)).card := by
            exact_mod_cast Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩
          nlinarith [sq_nonneg (f x)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (ball_mono (by omega))
          fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  -- Step 3: the enlarged balls overlap at most `K` times.
  have hoverlap : ∑ z ∈ Z, ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) ≤
      K * ∑ x ∈ ball P (2 * R), gradSq P f x := by
    rw [sum_sum_ball_mul_eq P Z (6 * ρ) (hsub (6 * ρ) hR), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (gradSq_nonneg P f x)
    have hc := card_filter_mul_growth_le hZ x (6 * ρ)
    have hc' : ((Z.filter fun z => z⁻¹ * x ∈ ball P (6 * ρ)).card : ℝ) * P.growth ρ ≤
        K * P.growth ρ := by
      calc _ ≤ (P.growth (6 * ρ + ρ) : ℝ) := by exact_mod_cast hc
        _ ≤ P.growth (8 * ρ) := hVm (by omega)
        _ ≤ _ := hK
    exact le_of_mul_le_mul_right hc' (hV ρ)
  -- Step 4: the reverse Poincaré inequality on `B(1, 2R)`.
  have hcac := caccioppoli P hf (r := 2 * R) (by omega)
  rw [show 2 * (2 * R) = 4 * R by ring] at hcac
  have hsumloc : ∑ z ∈ Z, ∑ y ∈ ball P (2 * ρ), f (z * y) ^ 2 ≤
      8 * (ρ : ℝ) ^ 2 * K * ∑ z ∈ Z, ∑ y ∈ ball P (6 * ρ), gradSq P f (z * y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hloc
  have hG : 0 ≤ ∑ x ∈ ball P (2 * R), gradSq P f x :=
    Finset.sum_nonneg fun _ _ => gradSq_nonneg P f _
  have hmain : ∑ x ∈ ball P R, f x ^ 2 ≤
      8 * (ρ : ℝ) ^ 2 * K ^ 2 * ∑ x ∈ ball P (2 * R), gradSq P f x := by
    calc _ ≤ _ := hcover
      _ ≤ _ := hsumloc
      _ ≤ 8 * (ρ : ℝ) ^ 2 * K * (K * ∑ x ∈ ball P (2 * R), gradSq P f x) := by
        gcongr
      _ = _ := by ring
  calc (R : ℝ) ^ 2 * ∑ x ∈ ball P R, f x ^ 2
      ≤ (R : ℝ) ^ 2 * (8 * (ρ : ℝ) ^ 2 * K ^ 2 * ∑ x ∈ ball P (2 * R), gradSq P f x) := by
        gcongr
    _ = 2 * (ρ : ℝ) ^ 2 * K ^ 2 *
          (((2 * R : ℕ) : ℝ) ^ 2 * ∑ x ∈ ball P (2 * R), gradSq P f x) := by
        push_cast; ring
    _ ≤ 2 * (ρ : ℝ) ^ 2 * K ^ 2 *
          (8 * Fintype.card (ι × Bool) * ∑ x ∈ ball P (4 * R), f x ^ 2) := by
        gcongr
    _ = _ := by ring

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic
