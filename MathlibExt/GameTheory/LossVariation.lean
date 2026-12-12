/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
import MathlibExt.Probability.FiniteProductDistance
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
open MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

-- The expected value of a `[0, 1]`-valued function under two product laws.
private theorem abs_expect_sub_le (f : (∀ j, A j) → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (w v : ∀ j, A j → ℝ) (hw0 : ∀ k b, 0 ≤ w k b) (hw1 : ∀ k, ∑ b, w k b = 1)
    (hv0 : ∀ k b, 0 ≤ v k b) (hv1 : ∀ k, ∑ b, v k b = 1) :
    |∑ s, productMass v s * f s - ∑ s, productMass w s * f s| ≤
      1 / 2 * ∑ k, ∑ b, |v k b - w k b| := by
  have key := abs_score_difference_le (productMass v) (productMass w) (fun s => f s - 1 / 2)
    (B := 1 / 2) (fun s => by rw [abs_le]; constructor <;> linarith [hf s])
  have hsum : ∑ s, productMass v s * (f s - 1 / 2) - ∑ s, productMass w s * (f s - 1 / 2) =
      ∑ s, productMass v s * f s - ∑ s, productMass w s * f s := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_productMass_eq_one hv1,
      sum_productMass_eq_one hw1]
    ring
  rw [hsum] at key
  have htv := tvDist_productMass_le_sum v w hv0 hv1 hw0 hw1
  have hj : ∑ k, tvDist (v k) (w k) = 1 / 2 * ∑ k, ∑ b, |v k b - w k b| := by
    simp only [tvDist_eq_sum_abs_sub_div_two, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← mul_sum]; ring
  linarith

-- The loss vectors as expectations under product laws.
private theorem expectedPayoff_update_eq (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ j, StdSimplex ℝ (A j)) (i : ι) (a : A i) :
    expectedPayoff u (Function.update x i (StdSimplex.single a)) i =
      ∑ s, productMass (fun k => ⇑(Function.update x i (StdSimplex.single a) k).weights) s *
        u i s := rfl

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
players $\iota$ and finite action sets $A_j$, let the losses $u_i(s)$ of player $i$ lie in
$[0, 1]$ for all pure profiles $s$, and let the expected loss vector of player $i$ against a
mixed profile $x$ be $\ell_i(x)(a)$ = `expectedPayoff u (update x i (single a)) i`, which
depends only on the other players' strategies. Then:
1. for any two mixed profiles $x$ and $y$ and every action $a$ of player $i$,
   $|\ell_i(x)(a) - \ell_i(y)(a)| \le \frac{1}{2} \sum_{j \ne i} \lVert x_j - y_j \rVert_1$ and
   $|\ell_i(x)(a) - \ell_i(y)(a)| \le \sum_{j \ne i} \lVert x_j - y_j \rVert_1$, where
   $\lVert x_j - y_j \rVert_1 = \sum_b |x_j(b) - y_j(b)|$;
2. for every sequence of mixed profiles $x^0, x^1, \dots$ and every $T$,
   $\sum_{t < T} \lVert \ell_i(x^{t+1}) - \ell_i(x^t) \rVert_\infty^2 \le (m - 1) D_T$, where
   $D_T = \sum_{j \ne i} \sum_{t < T} \lVert x_j^{t+1} - x_j^t \rVert_1^2$, $m$ is the number of
   players and $\lVert \cdot \rVert_\infty$ is the largest absolute value of a coordinate.

Source's version: Syrgkanis et al. state it with every player's utilities in $[0, 1]$, action sets
of a common size and consecutive plays of the dynamics.

Source: V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized
Learning in Games*, NeurIPS 2015, arXiv:1507.00407v5, proof of Theorem 4 (the bound by the sum of
the total variations of the marginals, and Jensen's inequality); the factor $1/2$, and the
statement for any two profiles and any sequence of profiles, are derived here. -/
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
