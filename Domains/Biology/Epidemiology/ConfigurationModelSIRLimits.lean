/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRFinalState
public import Domains.Biology.Epidemiology.ConfigurationModelSIRSubcritical

/-!
# Limits of the initial counts under the degree conditions

Under the degree conditions (D1)–(D6) (`Conditions`): the number of half-edges `X₀ = ∑ d_i`
satisfies `X₀ / n → μ`; the initially susceptible vertices of degree `k` satisfy
`n_{S,k} / n → α_S p_k`; the initially recovered half-edges satisfy `n_R-half-edges / n → μ_R`;
and the largest degree of an initially susceptible or infective vertex is `o(n)`
(`tendsto_maxDeg_div`).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology

variable {d : (n : ℕ) → Fin n → ℕ} {x₀ : (n : ℕ) → Fin n → Fin 3} {p : ℕ → ℝ}
  {αS αI αR lam μ μS μI μR ρ : ℝ}

theorem card_halfEdge {n : ℕ} (d : Fin n → ℕ) : Fintype.card (HalfEdge d) = ∑ i, d i := by
  simp [HalfEdge, Fintype.card_sigma]

theorem Conditions.tendsto_card_div (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ) / n) atTop (𝓝 μ) := by
  refine h.d4.congr fun n => ?_
  rw [card_halfEdge]; push_cast; rfl

theorem Conditions.tendsto_card (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ)) atTop atTop := by
  have h1 := h.tendsto_card_div
  have h2 : Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ) / n * n) atTop atTop :=
    h1.pos_mul_atTop h.μ_pos tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

private theorem susc_start {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (k : ℕ) :
    susc k (d := d) (x₀, univ) = numSDeg d x₀ k := rfl

theorem Conditions.tendsto_susc_div (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) (k : ℕ) :
    Tendsto (fun n : ℕ => (susc k (d := d n) (x₀ n, univ) : ℝ) / n) atTop (𝓝 (αS * p k)) := by
  have hev : ∀ᶠ n : ℕ in atTop, (count 0 (x₀ n) : ℝ) ≠ 0 := by
    filter_upwards [h.d1S.eventually (lt_mem_nhds h.αS_pos)] with n hn h0
    rw [h0, zero_div] at hn
    exact lt_irrefl _ hn
  have h1 := (h.d2 k).mul h.d1S
  rw [mul_comm] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with n hn
  rw [susc_start, div_mul_div_comm, mul_comm (numSDeg (d n) (x₀ n) k : ℝ),
    mul_div_mul_left _ _ hn]

private theorem r0Count_start {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) :
    r0Count (d := d) x₀ (x₀, univ) = degreeSum d x₀ 2 := by
  rw [r0Count, degreeSum, ← card_filter_halfEdge (fun i => x₀ i = 2)]

theorem Conditions.tendsto_r0_div (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (r0Count (d := d n) (x₀ n) (x₀ n, univ) : ℝ) / n) atTop (𝓝 μR) := by
  refine h.d4R.congr fun n => ?_
  rw [r0Count_start]

/-! ### The largest degree that can recover is `o(n)` -/

/-- **Largest degree of an initially susceptible vertex.** For a degree sequence `d` and initial
vertex states `x₀`, the largest `d i` over the vertices `i` with `x₀ i = 0`, or `0` if there is
none.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def maxSuscDegree {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) : ℕ :=
  (univ.filter fun i => x₀ i = 0).sup d

private theorem sum_mul_numSDeg {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) * numSDeg d x₀ k =
      ∑ i ∈ (univ.filter fun i => x₀ i = 0).filter (fun i => d i < K), (d i : ℝ) := by
  have h1 : ∀ k, (numSDeg d x₀ k : ℝ) = ∑ i, (if x₀ i = 0 ∧ d i = k then (1 : ℝ) else 0) := by
    intro k; rw [numSDeg, card_filter]; push_cast; rfl
  simp_rw [h1, mul_sum]
  rw [sum_comm, filter_filter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h0 : x₀ i = 0
  · simp only [h0, true_and, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range K) (d i) (fun k => (k : ℝ))]
    simp [mem_range]
  · simp [h0]

/-- The total degree of the susceptible vertices bounds the degrees below `K` plus the largest
degree when it is at least `K`. -/
private theorem degreeSum_ge {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) (K : ℕ)
    (hK : K ≤ maxSuscDegree d x₀) :
    (∑ k ∈ range K, (k : ℝ) * numSDeg d x₀ k) + maxSuscDegree d x₀ ≤ degreeSum d x₀ 0 := by
  set S := univ.filter fun i => x₀ i = 0
  rw [sum_mul_numSDeg]
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := exists_mem_eq_sup S hS d
    have hmax' : maxSuscDegree d x₀ = d i₀ := hmax
    have hnot : i₀ ∉ S.filter (fun i => d i < K) := by
      simp only [mem_filter, not_and, not_lt]; intro _; omega
    have hsub : insert i₀ (S.filter fun i => d i < K) ⊆ S := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hi₀
      · exact (mem_filter.mp hi).1
    have := sum_le_sum_of_subset_of_nonneg (f := fun i => (d i : ℝ)) hsub
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_insert hnot] at this
    rw [hmax', degreeSum]
    push_cast
    linarith
  · rw [not_nonempty_iff_eq_empty] at hS
    have hS' : (univ.filter fun i => x₀ i = 0) = ∅ := hS
    simp [hS', maxSuscDegree, degreeSum]

private theorem Conditions.tendsto_maxSusc_div (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (maxSuscDegree (d n) (x₀ n) : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- choose `K` with `∑_{k < K} k p_k` close to `λ`
  have hpart := h.hasSum_mean.tendsto_sum_nat
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpart) (η / 3) (by positivity)
  have hKK := hK K le_rfl
  -- the partial sums of the empirical laws converge
  have hfin : Tendsto (fun n : ℕ => ∑ k ∈ range K, (k : ℝ) *
      ((numSDeg (d n) (x₀ n) k : ℝ) / count 0 (x₀ n))) atTop
      (𝓝 (∑ k ∈ range K, (k : ℝ) * p k)) :=
    tendsto_finsetSum _ fun k _ => (h.d2 k).const_mul _
  have ev1 := (Metric.tendsto_atTop.mp hfin) (η / 3) (by positivity)
  have ev2 := (Metric.tendsto_atTop.mp h.d3) (η / 3) (by positivity)
  have hcnt : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < count 0 (x₀ n) := by
    filter_upwards [h.d1S.eventually (lt_mem_nhds h.αS_pos)] with n hn
    by_contra hle; push Not at hle
    have : (count 0 (x₀ n) : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
    linarith
  obtain ⟨N1, hN1⟩ := ev1
  obtain ⟨N2, hN2⟩ := ev2
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp hcnt
  obtain ⟨N4, hN4⟩ : ∃ N4 : ℕ, (K : ℝ) < η * N4 := by
    obtain ⟨N4, hN4⟩ := exists_nat_gt (K / η)
    exact ⟨N4, by rwa [div_lt_iff₀ hη, mul_comm] at hN4⟩
  refine ⟨max (max N1 N2) (max N3 (max N4 1)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc := hN3 n h3
  have hcn : (count 0 (x₀ n) : ℝ) ≤ n := by exact_mod_cast count_le 0 (x₀ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
  by_cases hKm : K ≤ maxSuscDegree (d n) (x₀ n)
  · have hge := degreeSum_ge (d n) (x₀ n) K hKm
    have e1 := hN1 n h1
    have e2 := hN2 n h2
    rw [Real.dist_eq, abs_lt] at e1 e2 hKK
    have hsum : ∑ k ∈ range K, (k : ℝ) * ((numSDeg (d n) (x₀ n) k : ℝ) / count 0 (x₀ n)) =
        (∑ k ∈ range K, (k : ℝ) * numSDeg (d n) (x₀ n) k) / count 0 (x₀ n) := by
      rw [sum_div]; exact sum_congr rfl fun k _ => by ring
    rw [hsum] at e1
    have hdiv : (maxSuscDegree (d n) (x₀ n) : ℝ) / count 0 (x₀ n) < η := by
      have : (degreeSum (d n) (x₀ n) 0 : ℝ) / count 0 (x₀ n) -
          (∑ k ∈ range K, (k : ℝ) * numSDeg (d n) (x₀ n) k) / count 0 (x₀ n) ≥
          (maxSuscDegree (d n) (x₀ n) : ℝ) / count 0 (x₀ n) := by
        rw [← sub_div, ge_iff_le, div_le_div_iff_of_pos_right hc]; linarith
      linarith
    rw [div_lt_iff₀ hc] at hdiv
    nlinarith
  · push Not at hKm
    have hKn : (K : ℝ) ≤ η * n := by
      have : (N4 : ℝ) ≤ n := by exact_mod_cast h4
      nlinarith
    have : (maxSuscDegree (d n) (x₀ n) : ℝ) < K := by exact_mod_cast hKm
    linarith

/-- **Largest degree of a vertex that is not initially recovered.** For a degree sequence `d` and
initial vertex states `x₀`, the larger of the largest degree of an initially susceptible vertex
(`maxSuscDegree`) and the largest degree of an initially infective vertex
(`maxInfectiveDegree`); it is `0` if every vertex is initially recovered.

Source: introduced here, for the proof of the small-outbreak theorem. -/
def maxDeg {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) : ℕ :=
  max (maxSuscDegree d x₀) (maxInfectiveDegree d x₀)

theorem sum_sq_le_maxDeg {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) :
    ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v : ℝ) ^ 2 ≤
      (maxDeg d x₀ : ℝ) * Fintype.card (HalfEdge d) := by
  rw [card_halfEdge, Nat.cast_sum, mul_sum]
  calc ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (d v : ℝ) ^ 2
      ≤ ∑ v ∈ univ.filter (fun v => x₀ v ≠ 2), (maxDeg d x₀ : ℝ) * d v := by
        refine sum_le_sum fun v hv => ?_
        have hv2 := (mem_filter.mp hv).2
        have hle : d v ≤ maxDeg d x₀ := by
          unfold maxDeg
          have : x₀ v = 0 ∨ x₀ v = 1 := by
            revert hv2; generalize x₀ v = c; fin_cases c <;> simp
          rcases this with h0 | h1
          · exact le_max_of_le_left (le_sup (f := d) (by simp [h0]))
          · exact le_max_of_le_right (le_sup (f := d) (by simp [h1]))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
    _ ≤ ∑ v, (maxDeg d x₀ : ℝ) * d v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

theorem Conditions.tendsto_maxDeg_div (h : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (maxDeg (d n) (x₀ n) : ℝ) / n) atTop (𝓝 0) := by
  have h1 := h.tendsto_maxSusc_div
  have h2 := h.d5
  have h3 : Tendsto (fun n : ℕ => (maxSuscDegree (d n) (x₀ n) : ℝ) / n +
      (maxInfectiveDegree (d n) (x₀ n) : ℝ) / n) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h3
  unfold maxDeg
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  rcases le_total (maxSuscDegree (d n) (x₀ n)) (maxInfectiveDegree (d n) (x₀ n)) with hle | hle
  · rw [max_eq_right (by exact_mod_cast hle)]
    linarith [(Nat.cast_nonneg (maxSuscDegree (d n) (x₀ n)) : (0 : ℝ) ≤ _)]
  · rw [max_eq_left (by exact_mod_cast hle)]
    linarith [(Nat.cast_nonneg (maxInfectiveDegree (d n) (x₀ n)) : (0 : ℝ) ≤ _)]

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
