/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Euclidean projection onto a probability simplex by a common threshold -/

@[expose] public section

open Finset Set

namespace EuclideanSpace

/-- For a finite real vector of total mass one (negative entries are allowed), there is a
nonnegative threshold `c` at which the positive parts of `x i - c` sum to one.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (threshold formulation derived here). -/
theorem exists_simplex_threshold {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∑ i, max (x i - c) 0 = 1 := by
  let b := ∑ i, |x i|
  let F := fun c : ℝ => ∑ i, max (x i - c) 0
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : 1 ≤ F 0 := by
    rw [← hx]
    exact sum_le_sum fun i _ => by simp
  have hB : F b = 0 := sum_eq_zero fun i _ => max_eq_right <| sub_nonpos.mpr <|
    (le_abs_self _).trans (single_le_sum (f := fun j => |x j|)
      (fun j _ => abs_nonneg _) (mem_univ i))
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hb hF.continuousOn
    (show (1 : ℝ) ∈ Icc (F b) (F 0) from ⟨by rw [hB]; norm_num, h0⟩)
  exact ⟨c, hc.1, he⟩

/-- For a finite real vector, take the maximum of `(sum_{i∈S} xᵢ - 1) / |S|` over all
coordinate subsets `S`, including the empty set, whose quotient in Lean is zero.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (finite maximum formula derived here). -/
noncomputable def simplexThreshold {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := by
  classical
  exact univ.sup' univ_nonempty (fun s : Finset ι => ((∑ i ∈ s, x i) - 1) / s.card)

/-- For a finite signed row of total mass one, the finite subset maximum `simplexThreshold x`
is nonnegative, and clipping `x i - simplexThreshold x` at zero gives total mass one.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (explicit formula derived here). -/
theorem simplexThreshold_spec {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    0 ≤ simplexThreshold x ∧ ∑ i, max (x i - simplexThreshold x) 0 = 1 := by
  classical
  obtain ⟨c, hc, hsum⟩ := exists_simplex_threshold x hx
  suffices h : simplexThreshold x = c by simpa only [h] using And.intro hc hsum
  let a := univ.filter fun i => c < x i
  have ha : (∑ i ∈ a, (x i - c)) = 1 := calc
    _ = ∑ i ∈ a, max (x i - c) 0 := sum_congr rfl fun i hi =>
      (max_eq_left (sub_nonneg.mpr (mem_filter.mp hi).2.le)).symm
    _ = ∑ i, max (x i - c) 0 := sum_subset (subset_univ _) fun i _ hi =>
      max_eq_right (sub_nonpos.mpr (le_of_not_gt (by simpa [a] using hi)))
    _ = 1 := hsum
  have hane : a.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at ha
  apply le_antisymm
  · apply sup'_le
    intro s _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hc
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos : (0:ℝ) < s.card)).mpr
      have hb : ∑ i ∈ s, (x i - c) ≤ 1 := calc
        _ ≤ ∑ i ∈ s, max (x i - c) 0 := sum_le_sum fun _ _ => le_max_left _ _
        _ ≤ ∑ i, max (x i - c) 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => le_max_right _ _)
        _ = 1 := hsum
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
      nlinarith
  · calc
      c = ((∑ i ∈ a, x i) - 1) / a.card := by
        apply (eq_div_iff (Nat.cast_ne_zero.mpr hane.card_pos.ne' : (a.card:ℝ) ≠ 0)).mpr
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at ha
        nlinarith
      _ ≤ simplexThreshold x := le_sup' (fun s : Finset ι => ((∑ i ∈ s, x i)-1)/s.card)
        (mem_univ a)

/-- If clipping `x i - c` at zero gives a vector `y` of total mass one, then for every
probability vector `z`, the squared Euclidean distance from `x` to `z` dominates the sum of
the squared distances from `x` to `y` and from `y` to `z`. In particular `y` is the unique
closest probability vector. There is no sign or normalization hypothesis on `x` or `c`.
Sources:
- Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (squared-distance bound derived here). -/
theorem dist_sq_add_le_of_simplex_threshold {ι : Type*} [Fintype ι]
    (x y z : EuclideanSpace ℝ ι) (c : ℝ) (hy : ∀ i, y i = max (x i - c) 0)
    (hys : ∑ i, y i = 1) (hz : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have hzs : ∑ i, z i = 1 := hz.2
  have hpoint (i : ι) : (x i - y i)^2 + (y i - z i)^2 ≤
      (x i - z i)^2 + (2 * c) * (z i - y i) := by
    have hzi : 0 ≤ z i := hz.1 i
    rcases le_total (x i - c) 0 with h | h
    · rw [hy i, max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show x i ≤ c by linarith)) hzi]
    · rw [hy i, max_eq_left h]
      linarith only [show (x i - (x i - c))^2 + (x i - c - z i)^2 =
        (x i - z i)^2 + 2*c*(z i - (x i - c)) by ring]
  have h := sum_le_sum (s := univ) (fun i _ => hpoint i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hys, hzs, sub_self, mul_zero,
    add_zero] at h
  simpa only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs] using h

end EuclideanSpace
