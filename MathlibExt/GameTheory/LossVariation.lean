/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A player's loss variation is bounded by the other players' movement

In a finite game with losses in `[0, 1]`, player `i`'s expected loss vector against the other
players' mixed strategies, `a ↦ expectedPayoff u (update x i (single a)) i`, moves by at most half
the total `ℓ₁` movement of the other players' strategies, coordinate by coordinate
(`lossVector_sub_le`). Changing one player's strategy at a time changes the expectation of a
`[0, 1]`-valued function under a product of distributions by at most half the `ℓ₁` distance of
the changed factor, and these changes add up. With Cauchy–Schwarz, the summed squared variation of
the loss vectors along any sequence of mixed profiles is at most `m - 1` times the summed squared
movement of the other players, `m` the number of players.

## Main results

* `lossVector_sub_le`: the two bounds.

## References

* V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning
  in Games*, NeurIPS 2015, arXiv:1507.00407v5, proof of Theorem 4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LossVariation

open Finset Convexity
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

-- The expectation of `f` under the product of the weight vectors `w j`.
private def expect (f : (∀ j, A j) → ℝ) (w : ∀ j, A j → ℝ) : ℝ :=
  ∑ s : (∀ j, A j), (∏ j, w j (s j)) * f s

private theorem sum_prod (g : ∀ j, A j → ℝ) :
    ∑ s : (∀ j, A j), ∏ j, g j (s j) = ∏ j, ∑ b, g j b :=
  (Fintype.prod_sum g).symm

omit [∀ i, Fintype (A i)] in
private theorem prod_update (h : ∀ j, A j → ℝ) (j : ι) (τ : A j → ℝ) (s : ∀ j, A j) :
    ∏ k, Function.update h j τ k (s k) = τ (s j) * ∏ k ∈ univ.erase j, h k (s k) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

-- Changing one factor changes the expectation by the expectation against the change.
private theorem expect_update_sub (f : (∀ j, A j) → ℝ) (h : ∀ j, A j → ℝ) (j : ι)
    (τ : A j → ℝ) :
    expect f (Function.update h j τ) - expect f h = expect f (Function.update h j (τ - h j)) := by
  unfold expect
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sub_mul, prod_update, prod_update, ← Finset.mul_prod_erase univ (fun k => h k (s k))
    (mem_univ j), Pi.sub_apply]
  ring

-- Against a change of total mass zero, a `[0, 1]`-valued function has expectation at most half
-- the `ℓ₁` norm of the change.
private theorem abs_expect_update_le (f : (∀ j, A j) → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (h : ∀ j, A j → ℝ) (hh0 : ∀ k b, 0 ≤ h k b) (hh1 : ∀ k, ∑ b, h k b = 1) (j : ι)
    (d : A j → ℝ) (hd : ∑ b, d b = 0) :
    |expect f (Function.update h j d)| ≤ 1 / 2 * ∑ b, |d b| := by
  set g := Function.update h j d
  have hsplit : ∀ F : ∀ k, A k → ℝ, (∀ k, k ≠ j → ∑ b, F k b = 1) →
      ∏ k, ∑ b, F k b = ∑ b, F j b := fun F hF => by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j),
      prod_eq_one fun k hk => hF k (ne_of_mem_erase hk), mul_one]
  have hsum : ∑ s : (∀ j, A j), ∏ k, g k (s k) = 0 := by
    rw [sum_prod, hsplit g fun k hk => by simp only [g, Function.update_of_ne hk, hh1]]
    simp only [g, Function.update_self, hd]
  have habs : ∑ s : (∀ j, A j), ∏ k, |g k (s k)| = ∑ b, |d b| := by
    rw [sum_prod (fun k b => |g k b|), hsplit (fun k b => |g k b|) fun k hk => by
      simp only [g, Function.update_of_ne hk]
      rw [← hh1 k]
      exact sum_congr rfl fun b _ => abs_of_nonneg (hh0 k b)]
    simp only [g, Function.update_self]
  have he : expect f g = ∑ s : (∀ j, A j), (∏ k, g k (s k)) * (f s - 1 / 2) := by
    unfold expect
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero]
  rw [he]
  calc |∑ s : (∀ j, A j), (∏ k, g k (s k)) * (f s - 1 / 2)|
      ≤ ∑ s : (∀ j, A j), |(∏ k, g k (s k)) * (f s - 1 / 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : (∀ j, A j), (∏ k, |g k (s k)|) * (1 / 2) := sum_le_sum fun s _ => by
        rw [abs_mul, abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith [hf s]
    _ = 1 / 2 * ∑ b, |d b| := by rw [← sum_mul, habs, mul_comm]

-- Changing all factors, one at a time.
private theorem abs_expect_sub_le (f : (∀ j, A j) → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (w v : ∀ j, A j → ℝ) (hw0 : ∀ k b, 0 ≤ w k b) (hw1 : ∀ k, ∑ b, w k b = 1)
    (hv0 : ∀ k b, 0 ≤ v k b) (hv1 : ∀ k, ∑ b, v k b = 1) :
    |expect f v - expect f w| ≤ 1 / 2 * ∑ k, ∑ b, |v k b - w k b| := by
  have key : ∀ S : Finset ι, |expect f (fun k => if k ∈ S then v k else w k) - expect f w| ≤
      1 / 2 * ∑ k ∈ S, ∑ b, |v k b - w k b| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      set h : ∀ k, A k → ℝ := fun k => if k ∈ S then v k else w k with hh
      have hupd : (fun k => if k ∈ insert j S then v k else w k) = Function.update h j (v j) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · rw [Function.update_of_ne hk]
          simp [hh, hk]
      have hhj : h j = w j := by simp [hh, hj]
      have hstep := expect_update_sub f h j (v j)
      rw [hhj] at hstep
      have hb := abs_expect_update_le f hf h (fun k b => by
          simp only [hh]; split_ifs
          · exact hv0 k b
          · exact hw0 k b)
        (fun k => by simp only [hh]; split_ifs
                     · exact hv1 k
                     · exact hw1 k) j (v j - w j)
        (by simp only [Pi.sub_apply, sum_sub_distrib, hv1, hw1, sub_self])
      rw [hupd, sum_insert hj, mul_add]
      calc |expect f (Function.update h j (v j)) - expect f w|
          = |(expect f (Function.update h j (v j)) - expect f h) + (expect f h - expect f w)| := by
            ring_nf
        _ ≤ |expect f (Function.update h j (v j)) - expect f h| + |expect f h - expect f w| :=
            abs_add_le _ _
        _ ≤ 1 / 2 * ∑ b, |v j b - w j b| + 1 / 2 * ∑ k ∈ S, ∑ b, |v k b - w k b| := by
            rw [hstep]
            exact add_le_add (by simpa only [Pi.sub_apply] using hb) ih
  simpa using key univ

-- The loss vectors through `expect`.
private theorem expectedPayoff_update_eq (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, StdSimplex ℝ (A j)) (i : ι) (a : A i) :
    expectedPayoff u (Function.update x i (StdSimplex.single a)) i =
      expect (u i) fun k => ⇑(Function.update x i (StdSimplex.single a) k).weights := rfl

private theorem lossVector_sub_le_half (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (hu : ∀ s, 0 ≤ u i s ∧ u i s ≤ 1) (x y : ∀ j, StdSimplex ℝ (A j)) (a : A i) :
    |expectedPayoff u (Function.update x i (StdSimplex.single a)) i -
      expectedPayoff u (Function.update y i (StdSimplex.single a)) i| ≤
      1 / 2 * ∑ j ∈ univ.erase i, ∑ b, |(x j).weights b - (y j).weights b| := by
  rw [expectedPayoff_update_eq, expectedPayoff_update_eq]
  refine (abs_expect_sub_le (u i) hu _ _ (fun k b => StdSimplex.nonneg _ b)
    (fun k => StdSimplex.total_of_fintype _) (fun k b => StdSimplex.nonneg _ b)
    (fun k => StdSimplex.total_of_fintype _)).trans (le_of_eq ?_)
  congr 1
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  simp only [Function.update_self, sub_self, abs_zero, sum_const_zero, zero_add]
  exact sum_congr rfl fun j hj => by simp only [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **A player's loss variation is bounded by the other players' movement.** In a finite game with
players `ι` and finite action sets `A j`, let player `i`'s losses `u i s` lie in `[0, 1]` for all
pure profiles `s`, and let player `i`'s expected loss vector against a mixed profile `x` be
`ℓᵢ(x)(a) = expectedPayoff u (update x i (single a)) i`, which depends only on the other players'
strategies. Then:
1. for any two mixed profiles `x` and `y` and every action `a` of player `i`,
   `|ℓᵢ(x)(a) - ℓᵢ(y)(a)| ≤ (1/2) ∑_{j ≠ i} ‖x_j - y_j‖₁` and
   `|ℓᵢ(x)(a) - ℓᵢ(y)(a)| ≤ ∑_{j ≠ i} ‖x_j - y_j‖₁`, where `‖x_j - y_j‖₁ = ∑_b |x_j(b) - y_j(b)|`;
2. for every sequence of mixed profiles `x⁰, x¹, …` and every `T`,
   `∑_{t < T} ‖ℓᵢ(x^{t+1}) - ℓᵢ(x^t)‖²_∞ ≤ (m - 1) ∑_{j ≠ i} ∑_{t < T} ‖x_j^{t+1} - x_j^t‖₁²`,
   where `m` is the number of players and `‖·‖_∞` is the largest absolute value of a coordinate.

Source: V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized
Learning in Games*, NeurIPS 2015, arXiv:1507.00407v5, proof of Theorem 4 (the bound by the sum of
the total variations of the marginals, and Jensen's inequality); the factor `1/2` is derived
here. -/
theorem lossVector_sub_le (u : ι → (∀ j, A j) → ℝ) (i : ι) (hu : ∀ s, 0 ≤ u i s ∧ u i s ≤ 1) :
    (∀ (x y : ∀ j, StdSimplex ℝ (A j)) (a : A i),
      |expectedPayoff u (Function.update x i (StdSimplex.single a)) i -
        expectedPayoff u (Function.update y i (StdSimplex.single a)) i| ≤
        1 / 2 * ∑ j ∈ univ.erase i, ∑ b, |(x j).weights b - (y j).weights b| ∧
      |expectedPayoff u (Function.update x i (StdSimplex.single a)) i -
        expectedPayoff u (Function.update y i (StdSimplex.single a)) i| ≤
        ∑ j ∈ univ.erase i, ∑ b, |(x j).weights b - (y j).weights b|) ∧
    ∀ (x : ℕ → ∀ j, StdSimplex ℝ (A j)) (T : ℕ),
      ∑ t ∈ range T, (⨆ a : A i,
          |expectedPayoff u (Function.update (x (t + 1)) i (StdSimplex.single a)) i -
            expectedPayoff u (Function.update (x t) i (StdSimplex.single a)) i|) ^ 2 ≤
        ((Fintype.card ι : ℝ) - 1) * ∑ j ∈ univ.erase i, ∑ t ∈ range T,
          (∑ b, |(x (t + 1) j).weights b - (x t j).weights b|) ^ 2 := by
  have hD0 : ∀ x y : ∀ j, StdSimplex ℝ (A j),
      0 ≤ ∑ j ∈ univ.erase i, ∑ b, |(x j).weights b - (y j).weights b| := fun x y =>
    sum_nonneg fun j _ => sum_nonneg fun b _ => abs_nonneg _
  have hfull : ∀ (x y : ∀ j, StdSimplex ℝ (A j)) (a : A i),
      |expectedPayoff u (Function.update x i (StdSimplex.single a)) i -
        expectedPayoff u (Function.update y i (StdSimplex.single a)) i| ≤
        ∑ j ∈ univ.erase i, ∑ b, |(x j).weights b - (y j).weights b| := fun x y a => by
    have := lossVector_sub_le_half u i hu x y a
    linarith [hD0 x y]
  refine ⟨fun x y a => ⟨lossVector_sub_le_half u i hu x y a, hfull x y a⟩, fun x T => ?_⟩
  have hcard : ((univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩)]
    simp
  calc ∑ t ∈ range T, (⨆ a : A i,
          |expectedPayoff u (Function.update (x (t + 1)) i (StdSimplex.single a)) i -
            expectedPayoff u (Function.update (x t) i (StdSimplex.single a)) i|) ^ 2
      ≤ ∑ t ∈ range T, (∑ j ∈ univ.erase i,
          ∑ b, |(x (t + 1) j).weights b - (x t j).weights b|) ^ 2 :=
        sum_le_sum fun t _ => pow_le_pow_left₀ (Real.iSup_nonneg fun _ => abs_nonneg _)
          (Real.iSup_le (fun a => hfull _ _ a) (hD0 _ _)) 2
    _ ≤ ∑ t ∈ range T, ((Fintype.card ι : ℝ) - 1) * ∑ j ∈ univ.erase i,
          (∑ b, |(x (t + 1) j).weights b - (x t j).weights b|) ^ 2 :=
        sum_le_sum fun t _ => by
          rw [← hcard]
          exact sq_sum_le_card_mul_sum_sq
    _ = ((Fintype.card ι : ℝ) - 1) * ∑ j ∈ univ.erase i, ∑ t ∈ range T,
          (∑ b, |(x (t + 1) j).weights b - (x t j).weights b|) ^ 2 := by
        rw [← mul_sum, sum_comm]

end MathlibExt.GameTheory.LossVariation
