/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# Stationarity with one accessible closed class

A finite Markov chain with a closed, strongly connected class accessible from every state has
exactly one stationary distribution, supported on that class. No aperiodicity is required.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Probability.FiniteMarkovChainConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}

private theorem eq_zero_of_reaches_zero (hP : P ∈ rowStochastic ℝ ι)
    {π : ι → ℝ} (hπ : ∀ v, 0 ≤ π v) (hstat : π ᵥ* P = π) {v w : ι}
    (h : Relation.ReflTransGen (fun i j => 0 < P i j) v w) (hw : π w = 0) : π v = 0 := by
  induction h with
  | refl => exact hw
  | @tail u t _ hedge ih =>
    apply ih
    have hi : ∑ i, π i * P i t = π t := congrFun hstat t
    rw [hw] at hi
    have hle := Finset.single_le_sum (f := fun i => π i * P i t)
      (fun i _ => mul_nonneg (hπ i) (nonneg_of_mem_rowStochastic hP)) (Finset.mem_univ u)
    rw [hi] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hedge) (hπ u)

/-- If a nonempty closed set `S` is internally communicating and every state can reach some
state of `S`, there is exactly one stationary probability vector, and it vanishes off `S`.
Reachability is along transitions of positive probability. -/
theorem exists_unique_stationary_of_closed (hP : P ∈ rowStochastic ℝ ι) {S : Set ι}
    (hne : S.Nonempty) (hclosed : ∀ i ∈ S, ∀ j ∉ S, P i j = 0)
    (hcomm : ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (fun a b => 0 < P a b) i j)
    (hreach : ∀ i, ∃ j ∈ S, Relation.ReflTransGen (fun a b => 0 < P a b) i j) :
    ∃ π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ π ᵥ* P = π ∧
      (∀ i ∉ S, π i = 0) ∧
      ∀ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) → (∑ i, ρ i) = 1 → ρ ᵥ* P = ρ → ρ = π := by
  classical
  have hall (i : ι) {j : ι} (hj : j ∈ S) :
      Relation.ReflTransGen (fun a b => 0 < P a b) i j := by
    obtain ⟨k, hk, hik⟩ := hreach i
    exact hik.trans (hcomm k hk j hj)
  let Q : Matrix S S ℝ := P.submatrix Subtype.val Subtype.val
  let : Nonempty S := hne.to_subtype
  have sum_on_S (f : ι → ℝ) (hf : ∀ j ∉ S, f j = 0) : (∑ j : S, f j) = ∑ j, f j := by
    calc
      (∑ j : S, f j) = ∑ j ∈ Finset.univ.filter (· ∈ S), f j :=
        (Finset.sum_subtype (p := (· ∈ S)) _ (by simp) f).symm
      _ = ∑ j, f j := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ S
          · simp [hj]
          · simp [hj, hf j hj]
  have hQ : Q ∈ rowStochastic ℝ S := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => nonneg_of_mem_rowStochastic hP, fun i => ?_⟩
    change ∑ j : S, P i j = 1
    rw [sum_on_S (P i) (hclosed i i.2), sum_row_of_mem_rowStochastic hP]
  obtain ⟨q, hq, hqsum, hqstat⟩ := exists_stationary hQ
  let π : ι → ℝ := fun i => if hi : i ∈ S then q ⟨i, hi⟩ else 0
  have hπ (i : ι) : 0 ≤ π i := by by_cases hi : i ∈ S <;> simp [π, hi, hq]
  have hπout (i : ι) (hi : i ∉ S) : π i = 0 := by simp [π, hi]
  have hπsum : (∑ i, π i) = 1 := by
    rw [← hqsum, ← sum_on_S π hπout]
    exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [π, hi]
  have hπstat : π ᵥ* P = π := by
    funext j
    by_cases hj : j ∈ S
    · have h := congrFun hqstat (⟨j, hj⟩ : S)
      change ∑ i : S, q i * P i j = q ⟨j, hj⟩ at h
      change ∑ i, π i * P i j = π j
      rw [show π j = q ⟨j, hj⟩ by simp [π, hj], ← h]
      rw [← sum_on_S (fun i => π i * P i j) (by intro i hi; simp [hπout i hi])]
      exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [π, hi]
    · change ∑ i, π i * P i j = π j
      rw [hπout j hj]
      exact Finset.sum_eq_zero fun i _ => by
        by_cases hi : i ∈ S
        · simp [hclosed i hi j hj]
        · simp [hπout i hi]
  have hpos (w : S) : 0 < π w := by
    refine lt_of_le_of_ne (hπ w) (fun h => ?_)
    have hz (i : ι) := eq_zero_of_reaches_zero hP hπ hπstat (hall i w.2) h.symm
    simp [hz] at hπsum
  refine ⟨π, hπ, hπsum, hπstat, hπout, fun ρ hρ hρsum hρstat => ?_⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image (Finset.univ : Finset S)
    (fun i => ρ i / π i) Finset.univ_nonempty
  let c := ρ w / π w
  have hc : 0 ≤ c := div_nonneg (hρ _) (hπ _)
  let d := fun i => ρ i - c * π i
  have hd (i : ι) : 0 ≤ d i := by
    by_cases hi : i ∈ S
    · exact sub_nonneg.mpr ((le_div_iff₀ (hpos ⟨i, hi⟩)).mp (hw ⟨i, hi⟩ (Finset.mem_univ _)))
    · simpa [d, hπout i hi] using hρ i
  have hdstat : d ᵥ* P = d := by
    funext j
    change (∑ i, (ρ i - c * π i) * P i j) = ρ j - c * π j
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ i, ρ i * P i j) = ρ j from congrFun hρstat j,
      show (∑ i, π i * P i j) = π j from congrFun hπstat j]
  have hdw : d w = 0 := by
    dsimp [d, c]
    rw [div_mul_cancel₀ _ (hpos w).ne', sub_self]
  have heq (i : ι) : ρ i = c * π i :=
    sub_eq_zero.mp (eq_zero_of_reaches_zero hP hd hdstat (hall i w.2) hdw)
  have hc' : c = 1 := by simpa [heq, ← Finset.mul_sum, hπsum] using hρsum
  funext i
  simpa [hc'] using heq i

end MathlibExt.Probability.FiniteMarkovChainConvergence
