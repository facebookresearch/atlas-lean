/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Normal contractions decrease graph Dirichlet energies

Let `b x y ≥ 0` be edge weights and `c x ≥ 0` a potential on a vertex set, and let `C : ℝ → ℝ`
be a normal contraction (`C 0 = 0`, `|C s - C t| ≤ |s - t|`). For `u` of finite energy,
`∑ b (C u x - C u y)² + 2 ∑ c (C u x)² ≤ ∑ b (u x - u y)² + 2 ∑ c (u x)²`
(the Markov property of graph Dirichlet forms).

## Main declarations

* `tsum_graphEnergy_comp_le_of_lipschitz`
-/

@[expose] public section

/-- For nonnegative weights `b`, `c` and a normal contraction `C` (`C 0 = 0`, `1`-Lipschitz), the graph energy
`∑' b (u x - u y)² + 2 ∑' c (u x)²` does not increase when `u` is replaced by `C ∘ u`, provided
both the edge-square family and the potential-square family are summable. -/
theorem tsum_graphEnergy_comp_le_of_lipschitz
  {V : Type*}
  (b : V → V → ℝ) (c : V → ℝ) (C : ℝ → ℝ) (u : V → ℝ)
  (hb_nonneg : ∀ x y, 0 ≤ b x y)
  (hc_nonneg : ∀ x, 0 ≤ c x)
  (hC0 : C 0 = 0)
  (hC_lip : ∀ x y : ℝ, |C x - C y| ≤ |x - y|)
  (hsum_edges : Summable (fun p : V × V => b p.1 p.2 * (u p.1 - u p.2) ^ 2))
  (hsum_potential : Summable (fun x : V => c x * (u x) ^ 2)) :
  ∑' p : V × V, b p.1 p.2 * (C (u p.1) - C (u p.2)) ^ 2 +
      2 * ∑' x : V, c x * (C (u x)) ^ 2 ≤
    ∑' p : V × V, b p.1 p.2 * (u p.1 - u p.2) ^ 2 +
      2 * ∑' x : V, c x * (u x) ^ 2 := by
  have hC_sq : ∀ a b : ℝ, (C a - C b) ^ 2 ≤ (a - b) ^ 2 := by
    intro a b
    rw [sq_le_sq]
    exact hC_lip a b
  have hC_sq0 : ∀ a : ℝ, (C a) ^ 2 ≤ a ^ 2 := by
    intro a
    have h1 := hC_lip a 0
    rw [hC0, sub_zero, sub_zero] at h1
    rw [sq_le_sq]
    exact h1
  have hedge : ∀ p : V × V, b p.1 p.2 * (C (u p.1) - C (u p.2)) ^ 2 ≤
      b p.1 p.2 * (u p.1 - u p.2) ^ 2 := by
    intro p
    exact mul_le_mul_of_nonneg_left (hC_sq _ _) (hb_nonneg _ _)
  have hpot : ∀ x : V, c x * (C (u x)) ^ 2 ≤ c x * (u x) ^ 2 := by
    intro x
    exact mul_le_mul_of_nonneg_left (hC_sq0 _) (hc_nonneg _)
  have hedge_nonneg : ∀ p : V × V, 0 ≤ b p.1 p.2 * (C (u p.1) - C (u p.2)) ^ 2 := by
    intro p
    exact mul_nonneg (hb_nonneg _ _) (sq_nonneg _)
  have hpot_nonneg : ∀ x : V, 0 ≤ c x * (C (u x)) ^ 2 := by
    intro x
    exact mul_nonneg (hc_nonneg _) (sq_nonneg _)
  have hsum_edges_C : Summable (fun p : V × V => b p.1 p.2 * (C (u p.1) - C (u p.2)) ^ 2) :=
    Summable.of_nonneg_of_le hedge_nonneg hedge hsum_edges
  have hsum_pot_C : Summable (fun x : V => c x * (C (u x)) ^ 2) :=
    Summable.of_nonneg_of_le hpot_nonneg hpot hsum_potential
  have h1 : ∑' p : V × V, b p.1 p.2 * (C (u p.1) - C (u p.2)) ^ 2 ≤
      ∑' p : V × V, b p.1 p.2 * (u p.1 - u p.2) ^ 2 :=
    hsum_edges_C.tsum_le_tsum hedge hsum_edges
  have h2 : ∑' x : V, c x * (C (u x)) ^ 2 ≤ ∑' x : V, c x * (u x) ^ 2 :=
    hsum_pot_C.tsum_le_tsum hpot hsum_potential
  have h3 : 2 * ∑' x : V, c x * (C (u x)) ^ 2 ≤ 2 * ∑' x : V, c x * (u x) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  exact add_le_add h1 h3
