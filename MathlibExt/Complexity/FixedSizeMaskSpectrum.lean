/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Fixed-size masks retain Walsh energy with hypergeometric weights.**
Let $m\le n$ and let $f$ be a real function on the cube $\{-1,1\}^n$ with Walsh coefficients
$\hat f(S)$. For an $m$-subset $T$ of the coordinates, let $h_T=\sum_{S\subseteq T}\hat f(S)\chi_S$
keep the Walsh terms supported in $T$. Let $p(k)=\binom{n-k}{m-k}/\binom nm$ for $k\le m$ and
$p(k)=0$ otherwise. Averaging uniformly over all $m$-subsets $T$, the mean of $\|h_T\|_2^2$ is
$\sum_S p(|S|)\,\hat f(S)^2$ and the mean of $\|f-h_T\|_2^2$ is $\sum_S (1-p(|S|))\,\hat f(S)^2$,
where $\|g\|_2^2$ is the mean of $g^2$ over the cube.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.19, pp. 212–213, gives the Fourier projection for a fixed
observed coordinate set. The exact average retained and discarded mean-square energies for
uniform masks of fixed size on the binary cube are proved here; no symmetry of the score is
assumed. -/
theorem fixed_size_mask_spectrum {n : ℕ} (m : ℕ) (hm : m ≤ n) (f : BoolCube n → ℝ) :
    let masks := (univ : Finset (Fin n)).powersetCard m
    let c := boolFourierCoeff n f
    let h := fun (T : Finset (Fin n)) x => ∑ S : Finset (Fin n),
      (if S ⊆ T then c S else 0) * cubeChi n S x
    let p := fun k => if k ≤ m then ((n-k).choose (m-k) : ℝ) / n.choose m else 0
    (𝔼 T ∈ masks, 𝔼 x, (h T x)^2) = ∑ S, p S.card * c S^2 ∧
      (𝔼 T ∈ masks, 𝔼 x, (f x-h T x)^2) = ∑ S, (1-p S.card) * c S^2 := by
  classical
  intro masks c h p
  have count : (masks.card : ℝ) = n.choose m := by simp [masks]
  have den : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
  have prob (S : Finset (Fin n)) : (𝔼 T ∈ masks, if S ⊆ T then (1:ℝ) else 0) = p S.card := by
    rw [expect_eq_sum_div_card,count]; dsimp [p]; split_ifs with le
    · rw [sum_boole]; norm_cast
      simp [masks,card_filter_powersetCard_subset S univ m (subset_univ _) le]
    · have no (T) (ht : T ∈ masks) : ¬S ⊆ T := fun inc =>
        le ((card_le_card inc).trans (mem_powersetCard.mp ht).2.le)
      rw [sum_eq_zero (fun T ht => by simp [no T ht]),zero_div]
  have cf T S : boolFourierCoeff n (h T) S = if S ⊆ T then c S else 0 :=
    boolFourierCoeff_sum_mul_cubeChi _ _
  have captured T : (𝔼 x, (h T x)^2) = ∑ S, (if S ⊆ T then (1:ℝ) else 0) * c S^2 := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]; apply sum_congr rfl; intro S _; rw [cf]
    split_ifs <;> simp
  have lost T : (𝔼 x, (f x-h T x)^2) = (𝔼 x, f x^2) - 𝔼 x, (h T x)^2 := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq,expect_sq_eq_sum_boolFourierCoeff_sq,captured,
      ← sum_sub_distrib]; apply sum_congr rfl; intro S _; rw [boolFourierCoeff_sub,cf]
    dsimp only [c]; split_ifs <;> simp
  have mean : (𝔼 T ∈ masks, 𝔼 x, (h T x)^2) = ∑ S, p S.card*c S^2 := by
    simp_rw [captured]; rw [expect_sum_comm]; simp_rw [← expect_mul,prob]
  refine ⟨mean, ?_⟩; simp_rw [lost]; rw [expect_sub_distrib,mean,
    expect_const (by exact card_pos.mp (by simpa [masks] using Nat.choose_pos hm)),
    expect_sq_eq_sum_boolFourierCoeff_sq, ← sum_sub_distrib]
  apply sum_congr rfl; intro S _; dsimp only [c]; ring

end BooleanCube
