/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Closure
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed

/-!
# The Mach cone of a supersonic point source

For a point source moving at speed `v` in a medium with wave speed `c`, the wavefronts are
spheres centred on the x-axis. When `c < v`, they lie in a closed solid cone with half-angle
`α` satisfying `sin α = c / v`, meet its boundary in contact circles, and the boundary minus
its vertex is the union of those circles. When `v ≤ c`, the spheres are nested, strictly
inside for `v < c` and meeting only at the origin for `v = c`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`.
-/

open Set

private lemma rho_continuous :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt (p 1 ^ 2 + p 2 ^ 2)) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.add
  · exact ((EuclideanSpace.proj 1).continuous.pow 2)
  · exact ((EuclideanSpace.proj 2).continuous.pow 2)

private lemma sphere_eq (p : EuclideanSpace ℝ (Fin 3)) (c v s : ℝ) (hcs : 0 ≤ c * s) :
    p ∈ Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) ↔
    (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s) ^ 2 := by
  rw [Metric.mem_sphere]
  have h1 : dist p (WithLp.toLp 2 ![-v * s, 0, 0]) ^ 2
      = (p 0 - (-v * s)) ^ 2 + (p 1 - 0) ^ 2 + (p 2 - 0) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp [dist_eq_norm, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
  have hdist : 0 ≤ dist p (WithLp.toLp 2 ![-v * s, 0, 0]) := dist_nonneg
  constructor
  · intro h
    have h2 : dist p (WithLp.toLp 2 ![-v * s, 0, 0]) ^ 2 = (c * s) ^ 2 := by rw [h]
    rw [h1] at h2
    have h3 : (p 0 - (-v * s)) ^ 2 + (p 1 - 0) ^ 2 + (p 2 - 0) ^ 2
        = (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by ring
    rw [h3] at h2
    exact h2
  · intro h
    have h3 : (p 0 - (-v * s)) ^ 2 + (p 1 - 0) ^ 2 + (p 2 - 0) ^ 2
        = (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by ring
    have h2 : dist p (WithLp.toLp 2 ![-v * s, 0, 0]) ^ 2 = (c * s) ^ 2 := by
      rw [h1, h3]
      exact h
    exact (pow_left_inj₀ hdist hcs two_ne_zero).mp h2

private lemma dist_centres (v s' s : ℝ) (hv : 0 < v) (hle : s' ≤ s) :
    dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) = v * (s - s') := by
  have h1 : dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) ^ 2 = (v * (s - s')) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp [dist_eq_norm, Real.norm_eq_abs, sq_abs]
    ring
  have hdist : 0 ≤ dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) := dist_nonneg
  have hr : 0 ≤ v * (s - s') := mul_nonneg hv.le (sub_nonneg.mpr hle)
  exact (pow_left_inj₀ hdist hr two_ne_zero).mp h1

private lemma eq_zero_of_rho (p : EuclideanSpace ℝ (Fin 3)) (h0 : p 0 = 0)
    (hρ : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 0) : p = 0 := by
  have hnn : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hsum : p 1 ^ 2 + p 2 ^ 2 = 0 := by
    have hsq := Real.sq_sqrt hnn
    rw [hρ] at hsq
    simpa using hsq.symm
  obtain ⟨h1, h2⟩ := sq_add_sq_eq_zero.mp hsum
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private lemma tan_vals (α c v : ℝ) (hc : 0 < c) (hv : 0 < v) (hcv : c < v)
    (hα : α ∈ Ioo 0 (Real.pi / 2)) (hsin : Real.sin α = c / v) :
    0 < Real.cos α ∧ 0 < Real.tan α ∧
    Real.tan α = c / Real.sqrt (v ^ 2 - c ^ 2) ∧
    Real.tan α ^ 2 = c ^ 2 / (v ^ 2 - c ^ 2) := by
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have htan_pos : 0 < Real.tan α :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  rw [hsin] at hsc
  have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
  have hcos2 : Real.cos α ^ 2 = (v ^ 2 - c ^ 2) / v ^ 2 := by
    field_simp at hsc ⊢
    nlinarith [hsc]
  have hcos_eq : Real.cos α = Real.sqrt (v ^ 2 - c ^ 2) / v := by
    have h1 : Real.cos α ^ 2 = (Real.sqrt (v ^ 2 - c ^ 2) / v) ^ 2 := by
      rw [hcos2, div_pow, Real.sq_sqrt hvc.le]
    have h2 : 0 ≤ Real.cos α := hcos.le
    have h3 : 0 ≤ Real.sqrt (v ^ 2 - c ^ 2) / v := by positivity
    exact (pow_left_inj₀ h2 h3 two_ne_zero).mp h1
  have htan_eq : Real.tan α = c / Real.sqrt (v ^ 2 - c ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos_eq]
    field_simp
  refine ⟨hcos, htan_pos, htan_eq, ?_⟩
  rw [htan_eq, div_pow, Real.sq_sqrt hvc.le]

private lemma isClosed_cone (t : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} :=
    isClosed_le (EuclideanSpace.proj 0).continuous continuous_const
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
    apply isClosed_le rho_continuous
    apply Continuous.mul
    · exact ((EuclideanSpace.proj 0).continuous.neg)
    · exact continuous_const
  have heq : {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t}
      = {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0} ∩
        {p : EuclideanSpace ℝ (Fin 3) | Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
  rw [heq]
  exact h1.inter h2

private lemma exists_outside_of_vertex (ε : ℝ) (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin 3), 0 < q 0 ∧ dist q 0 < ε := by
  refine ⟨WithLp.toLp 2 ![ε / 2, 0, 0], ?_, ?_⟩
  · have hq : (WithLp.toLp 2 ![ε / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = ε / 2 := rfl
    rw [hq]
    linarith
  · rw [← Metric.mem_ball]
    have hmem : (WithLp.toLp 2 ![ε / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball 0 ε ↔
        ∑ i, ((WithLp.toLp 2 ![ε / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) i) ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.ball_zero_eq _ hε.le]
      rfl
    rw [hmem, Fin.sum_univ_three]
    simp only [show (![ε / 2, 0, 0] : Fin 3 → ℝ) 0 = ε / 2 from rfl,
      show (![ε / 2, 0, 0] : Fin 3 → ℝ) 1 = 0 from rfl,
      show (![ε / 2, 0, 0] : Fin 3 → ℝ) 2 = 0 from rfl]
    nlinarith [hε, sq_nonneg ε]

private lemma exists_outside_of_cone (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : 0 < t)
    (hx : p 0 < 0) (hρ : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : EuclideanSpace ℝ (Fin 3),
      -q 0 * t < Real.sqrt (q 1 ^ 2 + q 2 ^ 2) ∧ dist q p < ε := by
  have hρpos : 0 < Real.sqrt (p 1 ^ 2 + p 2 ^ 2) := by
    rw [hρ]
    apply mul_pos (by linarith) ht
  set ρ := Real.sqrt (p 1 ^ 2 + p 2 ^ 2) with hρdef
  set δ := ε / (2 * ρ) with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    apply div_pos hε
    apply mul_pos (by norm_num) hρpos
  refine ⟨WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2], ?_, ?_⟩
  · have hq0 : (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) 0 = p 0 := rfl
    have hq1 : (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) 1 = (1 + δ) * p 1 := rfl
    have hq2 : (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) 2 = (1 + δ) * p 2 := rfl
    rw [hq0, hq1, hq2]
    have hscale : ((1 + δ) * p 1) ^ 2 + ((1 + δ) * p 2) ^ 2
        = (1 + δ) ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by ring
    rw [hscale, Real.sqrt_mul (sq_nonneg (1 + δ)), Real.sqrt_sq_eq_abs,
      abs_of_pos (by linarith : 0 < 1 + δ)]
    rw [← hρdef, hρ]
    nlinarith [hδ, hρpos]
  · have hρ2 : ρ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
      rw [hρdef, Real.sq_sqrt (show 0 ≤ p 1 ^ 2 + p 2 ^ 2 by positivity)]
    have hdist2 : dist (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) p ^ 2 = (δ * ρ) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs]
      have e0 : (![p 0, (1 + δ) * p 1, (1 + δ) * p 2] : Fin 3 → ℝ) 0 - p 0 = 0 := by simp
      have e1 : (![p 0, (1 + δ) * p 1, (1 + δ) * p 2] : Fin 3 → ℝ) 1 - p 1 = δ * p 1 := by
        simp
        ring
      have e2 : (![p 0, (1 + δ) * p 1, (1 + δ) * p 2] : Fin 3 → ℝ) 2 - p 2 = δ * p 2 := by
        simp
        ring
      rw [e0, e1, e2]
      have hrw : (δ * ρ) ^ 2 = δ ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by rw [mul_pow, hρ2]
      rw [hrw]
      ring
    have hdist : 0 ≤ dist (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) p := dist_nonneg
    have hr : 0 ≤ δ * ρ := by positivity
    have heq : dist (WithLp.toLp 2 ![p 0, (1 + δ) * p 1, (1 + δ) * p 2] :
        EuclideanSpace ℝ (Fin 3)) p = δ * ρ :=
      (pow_left_inj₀ hdist hr two_ne_zero).mp hdist2
    rw [heq, hδdef]
    have hρne : ρ ≠ 0 := ne_of_gt hρpos
    field_simp
    linarith [hε, hρpos]

private lemma frontier_cone (t : ℝ) (ht : 0 < t) :
    frontier {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t}
    = {p | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * t} := by
  have hClosed := isClosed_cone t
  have h0c : Continuous (fun p : EuclideanSpace ℝ (Fin 3) => p 0) :=
    (EuclideanSpace.proj 0).continuous
  have hUopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
      p 0 < 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t} := by
    have e1 : {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t}
        = {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0} ∩
          {p : EuclideanSpace ℝ (Fin 3) | Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff]
    rw [e1]
    apply IsOpen.inter
    · exact isOpen_lt h0c continuous_const
    · apply isOpen_lt rho_continuous
      apply Continuous.mul
      · exact h0c.neg
      · exact continuous_const
  have hUsub : {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t}
      ⊆ {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} := by
    intro p hp
    exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hUint : {p : EuclideanSpace ℝ (Fin 3) | p 0 < 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t}
      ⊆ interior {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t} :=
    interior_maximal hUsub hUopen
  rw [hClosed.frontier_eq]
  ext p
  constructor
  · intro hp
    obtain ⟨hpK, hpNint⟩ := hp
    obtain ⟨hp0le, hpρle⟩ := hpK
    refine ⟨hp0le, ?_⟩
    apply le_antisymm hpρle
    apply le_of_not_gt
    intro hlt
    have hρnn : 0 ≤ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) := Real.sqrt_nonneg _
    by_cases hx0 : p 0 = 0
    · rw [hx0, neg_zero, zero_mul] at hlt
      linarith [hρnn, hlt]
    · have hlt0 : p 0 < 0 := lt_of_le_of_ne hp0le hx0
      have hUmem : p ∈ {p : EuclideanSpace ℝ (Fin 3) |
          p 0 < 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) < -p 0 * t} := ⟨hlt0, hlt⟩
      exact hpNint (hUint hUmem)
  · intro hp
    obtain ⟨hp0le, hpρeq⟩ := hp
    rw [← hClosed.frontier_eq, frontier_eq_closure_inter_closure, hClosed.closure_eq]
    constructor
    · exact ⟨hp0le, le_of_eq hpρeq⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hx0 : p 0 = 0
      · have hρ0 : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 0 := by
          rw [hpρeq, hx0, neg_zero, zero_mul]
        have hp0 : p = 0 := eq_zero_of_rho p hx0 hρ0
        obtain ⟨q, hq0pos, hqdist⟩ := exists_outside_of_vertex ε hε
        refine ⟨q, ?_, ?_⟩
        · rw [mem_compl_iff]
          intro hqmem
          obtain ⟨hqle, -⟩ := hqmem
          linarith [hqle, hq0pos]
        · rw [hp0, dist_comm]
          exact hqdist
      · have hlt0 : p 0 < 0 := lt_of_le_of_ne hp0le hx0
        obtain ⟨q, hqlt, hqdist⟩ := exists_outside_of_cone p t ht hlt0 hpρeq ε hε
        refine ⟨q, ?_, ?_⟩
        · rw [mem_compl_iff]
          intro hqmem
          obtain ⟨-, hqle⟩ := hqmem
          linarith [hqle, hqlt]
        · rw [dist_comm]
          exact hqdist

private lemma sphere_subset_cone (c v s t : ℝ) (hc : 0 < c) (hv : 0 < v) (hcv : c < v)
    (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = c ^ 2 / (v ^ 2 - c ^ 2))
    (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s)) :
    p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ≤ -p 0 * t := by
  have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
  have hcs : 0 ≤ c * s := by positivity
  have hsph : (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s) ^ 2 :=
    (sphere_eq p c v s hcs).mp hp
  have hρ2 : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hcsq : (p 0 + v * s) ^ 2 ≤ (c * s) ^ 2 := by nlinarith [hsph, hρ2]
  have habs : |p 0 + v * s| ≤ c * s := abs_le_of_sq_le_sq hcsq (by positivity)
  have hp0 : p 0 ≤ 0 := by
    have h1 : p 0 + v * s ≤ c * s := le_trans (le_abs_self _) habs
    nlinarith [h1, hc, hv, hcv, hs]
  refine ⟨hp0, ?_⟩
  have hsq : 0 ≤ (p 0 * v + s * (v ^ 2 - c ^ 2)) ^ 2 := sq_nonneg _
  have ht2' : t ^ 2 * (v ^ 2 - c ^ 2) = c ^ 2 := by
    rw [ht2]
    field_simp
  have hle : p 1 ^ 2 + p 2 ^ 2 ≤ (-p 0 * t) ^ 2 := by
    nlinarith [hsph, hsq, ht2', hvc, hvc.ne', hc, hv, hs, sq_nonneg (p 0), sq_nonneg t,
      sq_nonneg s]
  have hnn : 0 ≤ -p 0 * t := mul_nonneg (by linarith) ht.le
  exact (Real.sqrt_le_left hnn).mpr hle

private lemma cone_circle_eq (c v s t : ℝ) (hc : 0 < c) (hv : 0 < v) (hcv : c < v)
    (hs : 0 < s) (ht_eq : t = c / Real.sqrt (v ^ 2 - c ^ 2)) :
    -(-(v ^ 2 - c ^ 2) * s / v) * t = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := by
  have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
  have hsq_eq : Real.sqrt (v ^ 2 - c ^ 2) ^ 2 = v ^ 2 - c ^ 2 := Real.sq_sqrt hvc.le
  have hsqrt_ne : Real.sqrt (v ^ 2 - c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hvc)
  have hv_ne : v ≠ 0 := ne_of_gt hv
  rw [ht_eq]
  field_simp
  nlinarith [hsq_eq, hsqrt_ne, hv_ne, hc, hv, hs, hvc]

private lemma contact_forward (p0 ρ c v s t : ℝ) (hc : 0 < c) (hv : 0 < v) (hcv : c < v)
    (hs : 0 < s) (ht_eq : t = c / Real.sqrt (v ^ 2 - c ^ 2))
    (hsph : (p0 + v * s) ^ 2 + ρ ^ 2 = (c * s) ^ 2)
    (hfront : ρ = -p0 * t) :
    p0 = -(v ^ 2 - c ^ 2) * s / v ∧ ρ = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := by
  have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
  rw [hfront] at hsph
  have ht2 : t ^ 2 = c ^ 2 / (v ^ 2 - c ^ 2) := by
    rw [ht_eq, div_pow, Real.sq_sqrt hvc.le]
  have ht2' : t ^ 2 * (v ^ 2 - c ^ 2) = c ^ 2 := by
    rw [ht2]
    field_simp
  have hkey : (p0 * v + s * (v ^ 2 - c ^ 2)) ^ 2 = 0 := by
    nlinarith [hsph, ht2', hvc, hvc.ne', hc, hv, hs, sq_nonneg p0, sq_nonneg t, sq_nonneg s,
      sq_nonneg (p0 * v + s * (v ^ 2 - c ^ 2))]
  have hlin : p0 * v + s * (v ^ 2 - c ^ 2) = 0 := sq_eq_zero_iff.mp hkey
  have hp0 : p0 = -(v ^ 2 - c ^ 2) * s / v := by
    field_simp
    linarith [hlin]
  refine ⟨hp0, ?_⟩
  rw [hfront, hp0]
  exact cone_circle_eq c v s t hc hv hcv hs ht_eq

private lemma contact_backward_sphere (p0 ρ c v s : ℝ) (hc : 0 < c) (hv : 0 < v) (hcv : c < v)
    (hs : 0 < s) (hp0 : p0 = -(v ^ 2 - c ^ 2) * s / v)
    (hρ : ρ = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v) :
    (p0 + v * s) ^ 2 + ρ ^ 2 = (c * s) ^ 2 := by
  have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
  have hsq_eq : Real.sqrt (v ^ 2 - c ^ 2) ^ 2 = v ^ 2 - c ^ 2 := Real.sq_sqrt hvc.le
  have hv_ne : v ≠ 0 := ne_of_gt hv
  rw [hp0, hρ]
  field_simp
  nlinarith [hsq_eq, hc, hv, hs, hvc, sq_nonneg (Real.sqrt (v ^ 2 - c ^ 2)), sq_nonneg c,
    sq_nonneg v, sq_nonneg s]

private lemma nested_closed (c v s' s : ℝ) (hv : 0 < v) (hvc : v ≤ c)
    (hss : s' < s) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ Metric.sphere (WithLp.toLp 2 ![-v * s', 0, 0]) (c * s')) :
    p ∈ Metric.closedBall (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) := by
  have hdist : dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) = v * (s - s') :=
    dist_centres v s' s hv (le_of_lt hss)
  have hle : c * s' + dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) ≤ c * s := by
    rw [hdist]
    have hnn : 0 ≤ (c - v) * (s - s') := mul_nonneg (by linarith) (by linarith)
    nlinarith [hnn]
  exact Metric.closedBall_subset_closedBall' hle (Metric.sphere_subset_closedBall hp)

private lemma nested_open (c v s' s : ℝ) (hv : 0 < v) (hvc : v < c)
    (hss : s' < s) (p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ Metric.sphere (WithLp.toLp 2 ![-v * s', 0, 0]) (c * s')) :
    p ∈ Metric.ball (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) := by
  have hdist : dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) = v * (s - s') :=
    dist_centres v s' s hv (le_of_lt hss)
  have hlt : c * s' + dist (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![-v * s, 0, 0]) < c * s := by
    rw [hdist]
    have hpos : 0 < (c - v) * (s - s') := mul_pos (by linarith) (by linarith)
    nlinarith [hpos]
  exact Metric.closedBall_subset_ball' hlt (Metric.sphere_subset_closedBall hp)

private lemma sonic_inter (c v s' s : ℝ) (hc : 0 < c)
    (hs' : 0 < s') (hss : s' < s) (hv_eq : v = c) :
    Metric.sphere (WithLp.toLp 2 ![-v * s', 0, 0] : EuclideanSpace ℝ (Fin 3)) (c * s') ∩
      Metric.sphere (WithLp.toLp 2 ![-v * s, 0, 0]) (c * s) = ({0} : Set _) := by
  have hs : 0 < s := lt_trans hs' hss
  have hcs1 : 0 ≤ c * s' := by positivity
  have hcs2 : 0 ≤ c * s := by positivity
  ext p
  constructor
  · intro hp
    rw [mem_inter_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h1 : (p 0 + v * s') ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s') ^ 2 :=
      (sphere_eq p c v s' hcs1).mp hp1
    have h2 : (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s) ^ 2 :=
      (sphere_eq p c v s hcs2).mp hp2
    rw [hv_eq] at h1 h2
    have hsub : (p 0 + c * s) ^ 2 - (p 0 + c * s') ^ 2 = (c * s) ^ 2 - (c * s') ^ 2 := by
      linarith [h1, h2]
    have hlin : p 0 * (2 * c * (s - s')) = 0 := by linear_combination hsub
    have hne : 2 * c * (s - s') ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero (by norm_num) (ne_of_gt hc)
      · exact ne_of_gt (sub_pos.mpr hss)
    have hp0 : p 0 = 0 := by
      rcases mul_eq_zero.mp hlin with h | h
      · exact h
      · exact absurd h hne
    have hX : p 1 ^ 2 + p 2 ^ 2 = 0 := by
      rw [hp0] at h1
      linear_combination h1
    have hρ0 : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 0 := by
      rw [hX, Real.sqrt_zero]
    have hpz : p = 0 := eq_zero_of_rho p hp0 hρ0
    rw [mem_singleton_iff]
    exact hpz
  · intro hp
    rw [mem_singleton_iff] at hp
    rw [hp, mem_inter_iff]
    constructor
    · apply (sphere_eq 0 c v s' hcs1).mpr
      simp only [show (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 from rfl,
        show (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 from rfl,
        show (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl]
      rw [hv_eq]
      ring
    · apply (sphere_eq 0 c v s hcs2).mpr
      simp only [show (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 from rfl,
        show (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 from rfl,
        show (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl]
      rw [hv_eq]
      ring

namespace MathlibExt.Physics

/-- A point source moves at constant speed `v > 0` in a medium with wave speed `c > 0`.
At time `-s`, for `s > 0`, its position is `(-v * s, 0, 0)`, so its wavefront at time zero
is the Euclidean sphere `S s` with that centre and radius `c * s`.
For a point `p = (x, y, z)`, write `ρ p = sqrt (y² + z²)` for its distance from the x-axis.

If `c < v` and `0 < α < π / 2` with `sin α = c / v`, every wavefront lies in the closed
solid cone `K = {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * tan α}`. Each wavefront meets its boundary
in precisely the circle `C s`, in the plane `x = -(v² - c²) * s / v` and with positive
radius `c * s * sqrt (v² - c²) / v`. The boundary of `K` excluding its vertex is the
envelope of the family: exactly the union of these contact circles for `s > 0`.

If `v ≤ c`, then for `0 < s' < s` the sphere `S s'` lies in the closed ball bounded by
`S s`. It lies in the open ball when `v < c`; when `v = c`, the two spheres intersect
exactly at the origin.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 51-1 and 51-2,
https://www.feynmanlectures.caltech.edu/I_51.html. Figure 51–1 and Eq. (51.1) give the supersonic
cone and its half-angle. The source does not prove the contact-circle coordinate formulas or the
nesting and single-point intersection for `v ≤ c`. -/
public theorem machCone_of_pointSource {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    let centre : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s => WithLp.toLp 2 ![-v * s, 0, 0]
    let S : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun s => Metric.sphere (centre s) (c * s)
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p => Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
    (c < v → ∀ α : ℝ, α ∈ Ioo 0 (Real.pi / 2) → Real.sin α = c / v →
      let K : Set (EuclideanSpace ℝ (Fin 3)) :=
        {p | p 0 ≤ 0 ∧ ρ p ≤ -p 0 * Real.tan α}
      let R : ℝ → ℝ := fun s => c * s * Real.sqrt (v ^ 2 - c ^ 2) / v
      let C : ℝ → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun s => {p | p 0 = -(v ^ 2 - c ^ 2) * s / v ∧ ρ p = R s}
      IsClosed K ∧
      frontier K = {p | p 0 ≤ 0 ∧ ρ p = -p 0 * Real.tan α} ∧
      (∀ s : ℝ, 0 < s → S s ⊆ K ∧ 0 < R s ∧ S s ∩ frontier K = C s) ∧
      frontier K \ {0} = ⋃ (s : ℝ) (_hs : 0 < s), C s) ∧
    (v ≤ c → ∀ s' s : ℝ, 0 < s' → s' < s →
      S s' ⊆ Metric.closedBall (centre s) (c * s) ∧
      (v < c → S s' ⊆ Metric.ball (centre s) (c * s)) ∧
      (v = c → S s' ∩ S s = {0}))
    := by
  intro centre S ρ
  constructor
  · intro hcv α hα hsin K R C
    obtain ⟨-, htan_pos, htan_eq, htan_sq⟩ := tan_vals α c v hc hv hcv hα hsin
    have hvc : 0 < v ^ 2 - c ^ 2 := by nlinarith [hc, hv, hcv, sq_nonneg c, sq_nonneg v]
    have hfront : frontier K = {p : EuclideanSpace ℝ (Fin 3) |
        p 0 ≤ 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * Real.tan α} :=
      frontier_cone (Real.tan α) htan_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isClosed_cone (Real.tan α)
    · exact hfront
    · intro s hs
      have hRpos : 0 < R s := by
        have hsqrt : 0 < Real.sqrt (v ^ 2 - c ^ 2) := Real.sqrt_pos.mpr hvc
        have heq : R s = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := rfl
        rw [heq]
        exact div_pos (mul_pos (mul_pos hc hs) hsqrt) hv
      refine ⟨?_, hRpos, ?_⟩
      · intro p hp
        exact sphere_subset_cone c v s (Real.tan α) hc hv hcv hs htan_pos htan_sq p hp
      · ext p
        constructor
        · intro hp
          rw [mem_inter_iff] at hp
          obtain ⟨hpS, hpF⟩ := hp
          rw [hfront] at hpF
          obtain ⟨hp0le, hpρeq⟩ := hpF
          have hcs : 0 ≤ c * s := by positivity
          have hsph : (p 0 + v * s) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) = (c * s) ^ 2 :=
            (sphere_eq p c v s hcs).mp hpS
          have hρ2 : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ^ 2 = p 1 ^ 2 + p 2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hsphρ : (p 0 + v * s) ^ 2 + Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ^ 2
              = (c * s) ^ 2 := by rw [hρ2]; exact hsph
          obtain ⟨hp0eq, hpρR⟩ := contact_forward (p 0) (Real.sqrt (p 1 ^ 2 + p 2 ^ 2))
            c v s (Real.tan α) hc hv hcv hs htan_eq hsphρ hpρeq
          exact ⟨hp0eq, hpρR⟩
        · intro hp
          obtain ⟨hp0eq, hpρR⟩ := hp
          have hρeq : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = R s := hpρR
          have heqR : R s = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := rfl
          rw [heqR] at hρeq
          have hp0le : p 0 ≤ 0 := by
            rw [hp0eq]
            apply div_nonpos_of_nonpos_of_nonneg _ hv.le
            apply mul_nonpos_of_nonpos_of_nonneg _ hs.le
            linarith [hvc]
          have hρfront : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * Real.tan α := by
            rw [hρeq, hp0eq]
            have hcc := cone_circle_eq c v s (Real.tan α) hc hv hcv hs htan_eq
            exact hcc.symm
          have hcs : 0 ≤ c * s := by positivity
          have hsphρ : (p 0 + v * s) ^ 2 + Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ^ 2
              = (c * s) ^ 2 :=
            contact_backward_sphere (p 0) (Real.sqrt (p 1 ^ 2 + p 2 ^ 2)) c v s hc hv hcv hs
              hp0eq hρeq
          have hρ2 : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) ^ 2 = p 1 ^ 2 + p 2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          rw [hρ2] at hsphρ
          have hpS : p ∈ S s := (sphere_eq p c v s hcs).mpr hsphρ
          have hpF : p ∈ frontier K := by
            rw [hfront]
            exact ⟨hp0le, hρfront⟩
          exact ⟨hpS, hpF⟩
    · ext p
      constructor
      · intro hp
        rw [mem_sdiff, mem_singleton_iff] at hp
        obtain ⟨hpF, hpne⟩ := hp
        rw [hfront] at hpF
        obtain ⟨hp0le, hpρeq⟩ := hpF
        have hlt0 : p 0 < 0 := by
          by_contra hcon
          have hge : 0 ≤ p 0 := le_of_not_gt hcon
          have heq0 : p 0 = 0 := le_antisymm hp0le hge
          have hρ0 : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 0 := by
            rw [hpρeq, heq0, neg_zero, zero_mul]
          have hpz : p = 0 := eq_zero_of_rho p heq0 hρ0
          exact hpne hpz
        set s := -p 0 * v / (v ^ 2 - c ^ 2) with hsdef
        have hspos : 0 < s := by
          rw [hsdef]
          apply div_pos _ hvc
          apply mul_pos (by linarith) hv
        have hp0eq : p 0 = -(v ^ 2 - c ^ 2) * s / v := by
          rw [hsdef]
          field_simp
        have hρR : Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
            = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := by
          rw [hpρeq, hp0eq]
          exact cone_circle_eq c v s (Real.tan α) hc hv hcv hspos htan_eq
        have hmem : p ∈ C s := ⟨hp0eq, hρR⟩
        exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hspos, hmem⟩⟩
      · intro hp
        rw [mem_iUnion] at hp
        obtain ⟨s, hs_mem⟩ := hp
        rw [mem_iUnion] at hs_mem
        obtain ⟨hspos, hpmem⟩ := hs_mem
        obtain ⟨hp0eq, hpρR⟩ := hpmem
        have heqR : R s = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v := rfl
        have hρeq : Real.sqrt (p 1 ^ 2 + p 2 ^ 2)
            = c * s * Real.sqrt (v ^ 2 - c ^ 2) / v :=
          hpρR.trans heqR
        have hp0le : p 0 ≤ 0 := by
          rw [hp0eq]
          apply div_nonpos_of_nonpos_of_nonneg _ hv.le
          apply mul_nonpos_of_nonpos_of_nonneg _ hspos.le
          linarith [hvc]
        have hρfront : Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = -p 0 * Real.tan α := by
          rw [hρeq, hp0eq]
          have hcc := cone_circle_eq c v s (Real.tan α) hc hv hcv hspos htan_eq
          exact hcc.symm
        have hpF : p ∈ frontier K := by
          rw [hfront]
          exact ⟨hp0le, hρfront⟩
        have hpne : p ≠ 0 := by
          have hp0ne : p 0 ≠ 0 := by
            rw [hp0eq]
            apply div_ne_zero _ (ne_of_gt hv)
            apply mul_ne_zero _ (ne_of_gt hspos)
            linarith [hvc]
          intro hcon
          apply hp0ne
          rw [hcon]
          rfl
        rw [mem_sdiff, mem_singleton_iff]
        exact ⟨hpF, hpne⟩
  · intro hvc s' s hs' hss
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact nested_closed c v s' s hv hvc hss p hp
    · intro hlt p hp
      exact nested_open c v s' s hv hlt hss p hp
    · intro heq
      exact sonic_inter c v s' s hc hs' hss heq

end MathlibExt.Physics
