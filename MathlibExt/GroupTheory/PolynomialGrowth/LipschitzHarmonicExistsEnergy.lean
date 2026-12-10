/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.LipschitzHarmonicExistsFolner

/-!
# Square-summable functions of small Laplacian and large energy

test
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Group Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {G ι : Type*} [Group G]

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_pow_apply_pow_apply {A : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    {m n p : ℕ} (h : m + n = p + p) (u : E) : ⟪(A ^ m) u, (A ^ n) u⟫ = ‖(A ^ p) u‖ ^ 2 := by
  rw [inner_pow_apply_left hA, ← real_inner_self_eq_norm_sq, inner_pow_apply_left hA]
  congr 1
  have h1 : (A ^ m) ((A ^ n) u) = (A ^ (m + n)) u := by rw [pow_add]; rfl
  have h2 : (A ^ p) ((A ^ p) u) = (A ^ (p + p)) u := by rw [pow_add]; rfl
  rw [h1, h2, h]

end Operator

variable [Fintype ι] (P : Generators G ι)

/-- **Energy from slow decay.** Let `T` be the lazy random walk operator. If `F` is a unit vector
with `K ‖F - M F‖ ≤ 1/4` and `‖T^N F‖² ≤ 1/4` for some `N ≥ K`, then `u = ∑_{j < N} T^{2j} F`
satisfies `‖u - M u‖ ≤ 4` while its energy `⟪u - M u, u⟫` is at least `K / 2`. -/
theorem exists_energy_ge {F : L2 G} (hF : ‖F‖ = 1) {K N : ℕ} (hKN : K ≤ N)
    (hδ : K * ‖F - avgOp P F‖ ≤ 1 / 4) (hN : ‖(lazyOp P ^ N) F‖ ^ 2 ≤ 1 / 4) :
    ∃ u : L2 G, ‖u - avgOp P u‖ ≤ 4 ∧ (K : ℝ) / 2 ≤ ⟪u - avgOp P u, u⟫ := by
  set T := lazyOp P with hTdef
  set δ := ‖F - avgOp P F‖ with hδdef
  have hT1 : ∀ u, ‖T u‖ ≤ ‖u‖ := norm_lazyOp_apply_le P
  have hsymm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := inner_lazyOp_left P
  set a : ℕ → ℝ := fun j => ‖(T ^ j) F‖ ^ 2 with hadef
  have ha_anti : ∀ {i j}, i ≤ j → a j ≤ a i := fun hij => by
    simp only [hadef]
    gcongr
    exact norm_pow_apply_le_of_le hT1 hij F
  have ha_le : ∀ j, a j ≤ 1 := fun j => by
    simp only [hadef]
    have := norm_pow_apply_le hT1 j F
    rw [hF] at this
    have := norm_nonneg ((T ^ j) F)
    nlinarith
  -- consecutive terms differ by at most `δ`
  have hstep : ∀ j, a j - a (j + 1) ≤ δ := by
    intro j
    have hx := norm_pow_apply_le hT1 j F
    have hy := norm_pow_apply_le hT1 (j + 1) F
    rw [hF] at hx hy
    have hdiff : ‖(T ^ j) F‖ - ‖(T ^ (j + 1)) F‖ ≤ δ / 2 := by
      have h1 : (T ^ (j + 1)) F = (T ^ j) (T F) := by rw [pow_succ]; rfl
      have h2 : (T ^ j) F - (T ^ (j + 1)) F = (T ^ j) (F - T F) := by rw [h1, map_sub]
      have h3 : ‖F - T F‖ = δ / 2 := by
        rw [sub_lazyOp_apply, norm_smul, hδdef]; norm_num; ring
      calc ‖(T ^ j) F‖ - ‖(T ^ (j + 1)) F‖ ≤ ‖(T ^ j) F - (T ^ (j + 1)) F‖ :=
            norm_sub_norm_le _ _
        _ = ‖(T ^ j) (F - T F)‖ := by rw [h2]
        _ ≤ ‖F - T F‖ := norm_pow_apply_le hT1 j _
        _ = δ / 2 := h3
    have hmono := ha_anti (Nat.le_succ j)
    simp only [hadef] at hmono ⊢
    have hx0 := norm_nonneg ((T ^ j) F)
    have hy0 := norm_nonneg ((T ^ (j + 1)) F)
    have hδ0 : 0 ≤ δ := norm_nonneg _
    nlinarith
  have hlow : ∀ j, 1 - j * δ ≤ a j := by
    intro j
    induction j with
    | zero => simp [hadef, hF]
    | succ j ih =>
      have := hstep j
      push_cast
      linarith
  -- the vector `u`
  set Q := T ^ 2 with hQdef
  set u := ∑ j ∈ Finset.range N, (Q ^ j) F with hudef
  have hQpow : ∀ j, Q ^ j = T ^ (2 * j) := fun j => by rw [hQdef, ← pow_mul]
  have hQu : u - Q u = F - (Q ^ N) F := by
    have : Q u = ∑ j ∈ Finset.range N, (Q ^ (j + 1)) F := by
      rw [hudef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      rfl
    rw [this, hudef, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub' (fun j => (Q ^ j) F) N]
    simp
  -- energy of `u` for `Q`
  have hEQ : ⟪u - Q u, u⟫ = ∑ j ∈ Finset.range N, (a j - a (N + j)) := by
    rw [hQu, hudef, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_left, hQpow, hQpow]
    have e1 : ⟪F, (T ^ (2 * j)) F⟫ = a j := by
      have := inner_pow_apply_pow_apply hsymm (m := 0) (n := 2 * j) (p := j) (by ring) F
      simpa using this
    have e2 : ⟪(T ^ (2 * N)) F, (T ^ (2 * j)) F⟫ = a (N + j) :=
      inner_pow_apply_pow_apply hsymm (by ring) F
    rw [e1, e2]
  have hEQ_ge : (K : ℝ) / 2 ≤ ⟪u - Q u, u⟫ := by
    rw [hEQ]
    have hnn : ∀ j ∈ Finset.range N, 0 ≤ a j - a (N + j) := fun j _ => by
      have := ha_anti (show j ≤ N + j by omega); linarith
    calc (K : ℝ) / 2 = ∑ _j ∈ Finset.range K, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range K, (a j - a (N + j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : (j : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hj).le
          have h1 := hlow j
          have h2 := ha_anti (show N ≤ N + j by omega)
          have hδ0 : 0 ≤ δ := norm_nonneg _
          have : (j : ℝ) * δ ≤ K * δ := mul_le_mul_of_nonneg_right hjK hδ0
          linarith
      _ ≤ ∑ j ∈ Finset.range N, (a j - a (N + j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKN)
            fun j hj _ => hnn j hj
  -- comparison of the energies for `Q` and for `M`
  set M := avgOp P with hMdef
  have hTu : T u = (2⁻¹ : ℝ) • (u + M u) := lazyOp_apply P u
  have hQu' : Q u = T (T u) := by rw [hQdef, pow_two]; rfl
  have hEcomp : ⟪u - Q u, u⟫ ≤ ⟪u - M u, u⟫ := by
    have e : ⟪u - Q u, u⟫ = ‖u‖ ^ 2 - ‖T u‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hQu', hsymm (T u) u,
        real_inner_self_eq_norm_sq]
    rw [e, hTu, norm_smul, mul_pow, norm_add_sq_real, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm]
    have h2 : ‖(2⁻¹ : ℝ)‖ ^ 2 = 4⁻¹ := by norm_num
    rw [h2]
    have := norm_sub_sq_real u (M u)
    have := sq_nonneg ‖u - M u‖
    have := real_inner_comm u (M u)
    linarith
  -- the norm bound
  set w := u - T u with hwdef
  have hw2 : u - M u = (2 : ℝ) • w := by
    rw [hwdef, sub_lazyOp_apply, smul_smul, hMdef]; norm_num
  have hwTw : u - Q u = w + T w := by
    rw [hQu', hwdef, map_sub]; abel
  have hwle : ‖w‖ ≤ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ ‖w + T w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
      have := inner_lazyOp_self_nonneg P w
      have := sq_nonneg ‖T w‖
      linarith
    have h2 : ‖w + T w‖ ≤ 2 := by
      rw [← hwTw, hQu]
      have := norm_pow_apply_le hT1 (2 * N) F
      rw [← hQpow] at this
      calc ‖F - (Q ^ N) F‖ ≤ ‖F‖ + ‖(Q ^ N) F‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [hF] at this ⊢; linarith
    have := norm_nonneg (w + T w)
    nlinarith [norm_nonneg w]
  refine ⟨u, ?_, hEQ_ge.trans hEcomp⟩
  rw [hw2, norm_smul]
  norm_num
  linarith

end MathlibExt.GroupTheory.PolynomialGrowth
