/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.HurwitzQuaternionGreedy


/-!
# Bounds for progression-free Hurwitz sets

The interval construction avoids geometric progressions, and the density estimates
give bounds for the supremum of upper densities.

Source: Megumi Asada, Bruce Fang, Eva Fourakis, Sarah Manski, Nathan McNew, Steven J. Miller,
Gwyneth Moreland, Ajmain Yamin, and Sindy Xin Zhang, *Avoiding 3-Term Geometric Progressions
in Hurwitz Quaternions*, Journal of Integer Sequences 27 (2024), Article 24.7.7
(arXiv:1807.07605).
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
set_option quotPrecheck false in
/-- `A ⊆ Q_Hur` contains no triple `(a, ar, ar²)` with `a, r ≠ 0` and `r` a non-unit. -/
local notation "GPFree" A:max => A ⊆ 𝐇 ∧ ∀ a ∈ 𝐇, ∀ r ∈ 𝐇, a ≠ 0 → r ≠ 0 →
  Quaternion.normSq r ≠ 1 → ¬ (a ∈ A ∧ a * r ∈ A ∧ a * r ^ 2 ∈ A)
open Module

set_option quotPrecheck false in
local notation "𝒯(" M ", " x ")" =>
  (M / 48 < x ∧ x ≤ M / 45) ∨ (M / 40 < x ∧ x ≤ M / 36) ∨
    (M / 32 < x ∧ x ≤ M / 27) ∨ (M / 24 < x ∧ x ≤ M / 12) ∨
    (M / 9 < x ∧ x ≤ M / 8) ∨ (M / 4 < x ∧ x ≤ M)
set_option quotPrecheck false in
local notation "𝐋" => Set.ofPred fun n : ℕ => 0 < n ∧
  ∃ i : ℕ, 1 ≤ i ∧ 𝒯((48 : ℚ) ^ (2 ^ i), (n : ℚ))

private abbrev E := EuclideanSpace ℝ (Fin 4)

private noncomputable def hurwitzEquiv : E ≃ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 fun i => if i = 0 then x 0 / 2 else x 0 / 2 + x i
  invFun x := WithLp.toLp 2 fun i => if i = 0 then 2 * x 0 else x i - x 0
  map_add' x y := by
    ext i
    by_cases hi : i = 0 <;> simp [hi] <;> ring
  map_smul' r x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi] <;> ring
  left_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
    ring
  right_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]

private noncomputable def hurwitzBasis : Basis (Fin 4) ℝ E :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map hurwitzEquiv

private noncomputable abbrev hurwitzLattice : Submodule ℤ E :=
  Submodule.span ℤ (Set.range hurwitzBasis)

private theorem lattice_mem_iff (x : E) : x ∈ hurwitzLattice ↔
    ∀ i : Fin 4, ∃ z : ℤ, (z : ℝ) = hurwitzEquiv.symm x i := by
  rw [hurwitzLattice, hurwitzBasis, Basis.mem_span_iff_repr_mem]
  simp [Basis.map_repr, EuclideanSpace.basisFun_toBasis]

private theorem fourth_power_ball :
    {x : E | x ∈ Set.univ ∧ ‖x‖ ^ 4 ≤ 1} = Metric.closedBall 0 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Metric.mem_closedBall,
    dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ ^ 2 - 1), sq_nonneg (‖x‖ - 1)]
  · intro h
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg (‖x‖ ^ 2)]

private theorem lattice_count_limit :
    Filter.Tendsto
      (fun t : ℝ => (Nat.card (({x : E | ‖x‖ ^ 4 ≤ t} ∩ hurwitzLattice) : Set E) : ℝ) / t)
      Filter.atTop
      (nhds ((MeasureTheory.volume.real (Metric.closedBall (0 : E) 1)) /
        ZLattice.covolume hurwitzLattice)) := by
  have h := ZLattice.covolume.tendsto_card_le_div' hurwitzLattice
    (X := Set.univ) (F := fun x : E => ‖x‖ ^ 4)
    (fun _ _ _ _ => Set.mem_univ _) (by
      intro x r hr
      simp [norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (by rw [fourth_power_ball]; exact Metric.isBounded_closedBall)
    (by rw [fourth_power_ball]; exact measurableSet_closedBall)
    (by
      rw [fourth_power_ball, frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact MeasureTheory.Measure.addHaar_sphere _ _ _)
  have hball : {x : E | ‖x‖ ^ 4 ≤ 1} = Metric.closedBall 0 1 := by
    simpa only [Set.mem_univ, true_and] using fourth_power_ball
  simpa only [Set.mem_univ, true_and, hball] using h

private noncomputable def quaternionVector (q : Quaternion ℚ) : E :=
  !₂[(q.re : ℝ), (q.imI : ℝ), (q.imJ : ℝ), (q.imK : ℝ)]

private theorem quaternionVector_injective : Function.Injective quaternionVector := by
  intro q r h
  apply Quaternion.ext
  · exact_mod_cast (show (q.re : ℝ) = (r.re : ℝ) by
      simpa [quaternionVector] using congrArg (fun x : E => x 0) h)
  · exact_mod_cast (show (q.imI : ℝ) = (r.imI : ℝ) by
      simpa [quaternionVector] using congrArg (fun x : E => x 1) h)
  · exact_mod_cast (show (q.imJ : ℝ) = (r.imJ : ℝ) by
      simpa [quaternionVector] using congrArg (fun x : E => x 2) h)
  · exact_mod_cast (show (q.imK : ℝ) = (r.imK : ℝ) by
      simpa [quaternionVector] using congrArg (fun x : E => x 3) h)

private theorem vector_mem_lattice (q : Quaternion ℚ) : quaternionVector q ∈ hurwitzLattice ↔
    q ∈ 𝐇 := by
  rw [lattice_mem_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    obtain ⟨c, hc⟩ := h 2
    obtain ⟨d, hd⟩ := h 3
    have ha' : (a : ℚ) = 2 * q.re := by
      exact_mod_cast (show (a : ℝ) = 2 * (q.re : ℝ) by
        simpa [quaternionVector, hurwitzEquiv] using ha)
    have hb' : (b : ℚ) = q.imI - q.re := by
      exact_mod_cast (show (b : ℝ) = (q.imI : ℝ) - (q.re : ℝ) by
        simpa [quaternionVector, hurwitzEquiv] using hb)
    have hc' : (c : ℚ) = q.imJ - q.re := by
      exact_mod_cast (show (c : ℝ) = (q.imJ : ℝ) - (q.re : ℝ) by
        simpa [quaternionVector, hurwitzEquiv] using hc)
    have hd' : (d : ℚ) = q.imK - q.re := by
      exact_mod_cast (show (d : ℝ) = (q.imK : ℝ) - (q.re : ℝ) by
        simpa [quaternionVector, hurwitzEquiv] using hd)
    rcases Int.even_or_odd a with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [hz] at ha'
      push_cast at ha'
      refine Or.inl ⟨z, z + b, z + c, z + d, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
    · rw [hz] at ha'
      push_cast at ha'
      refine Or.inr ⟨z, z + b, z + c, z + d, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro (⟨a, b, c, d, ha, hb, hc, hd⟩ | ⟨a, b, c, d, ha, hb, hc, hd⟩) i
    · fin_cases i
      · exact ⟨2 * a, by simp [quaternionVector, hurwitzEquiv, ha]⟩
      · exact ⟨b - a, by simp [quaternionVector, hurwitzEquiv, ha, hb]⟩
      · exact ⟨c - a, by simp [quaternionVector, hurwitzEquiv, ha, hc]⟩
      · exact ⟨d - a, by simp [quaternionVector, hurwitzEquiv, ha, hd]⟩
    · fin_cases i
      · refine ⟨2 * a + 1, ?_⟩
        simp [quaternionVector, hurwitzEquiv, ha]
        ring
      · exact ⟨b - a, by simp [quaternionVector, hurwitzEquiv, ha, hb]⟩
      · exact ⟨c - a, by simp [quaternionVector, hurwitzEquiv, ha, hc]⟩
      · exact ⟨d - a, by simp [quaternionVector, hurwitzEquiv, ha, hd]⟩

private theorem quaternionVector_surjOn : Set.SurjOn quaternionVector 𝐇 hurwitzLattice := by
  intro x hx
  obtain ⟨a, ha⟩ := (lattice_mem_iff x).mp hx 0
  obtain ⟨b, hb⟩ := (lattice_mem_iff x).mp hx 1
  obtain ⟨c, hc⟩ := (lattice_mem_iff x).mp hx 2
  obtain ⟨d, hd⟩ := (lattice_mem_iff x).mp hx 3
  let q : Quaternion ℚ := ⟨(a : ℚ) / 2, (a : ℚ) / 2 + b,
    (a : ℚ) / 2 + c, (a : ℚ) / 2 + d⟩
  have heq : quaternionVector q = x := by
    ext i
    fin_cases i <;> simp [quaternionVector, q, hurwitzEquiv] at ha hb hc hd ⊢ <;> linarith
  refine ⟨q, (vector_mem_lattice q).mp ?_, heq⟩
  rwa [heq]

private theorem vector_norm_sq (q : Quaternion ℚ) :
    ‖quaternionVector q‖ ^ 2 = ((Quaternion.normSq q : ℚ) : ℝ) := by
  simp [PiLp.norm_sq_eq_of_L2, quaternionVector, Quaternion.normSq_def', Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  ring

private abbrev hurwitzBall (t : ℝ) : Set (Quaternion ℚ) :=
  {q | q ∈ 𝐇 ∧ ((Quaternion.normSq q : ℚ) : ℝ) ≤ t}

private theorem ball_bij (t : ℝ) (ht : 0 ≤ t) : Set.BijOn quaternionVector (hurwitzBall t)
    ({x : E | ‖x‖ ^ 4 ≤ t ^ 2} ∩ hurwitzLattice) := by
  refine ⟨?_, quaternionVector_injective.injOn, ?_⟩
  · intro q hq
    refine ⟨?_, (vector_mem_lattice q).mpr hq.1⟩
    change ‖quaternionVector q‖ ^ 4 ≤ t ^ 2
    rw [show ‖quaternionVector q‖ ^ 4 = (‖quaternionVector q‖ ^ 2) ^ 2 by ring,
      vector_norm_sq]
    have hn : 0 ≤ ((Quaternion.normSq q : ℚ) : ℝ) := by
      exact_mod_cast Quaternion.normSq_nonneg (a := q)
    exact (sq_le_sq₀ hn ht).mpr hq.2
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := quaternionVector_surjOn hx.2
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    have hs := hx.1
    change ‖quaternionVector q‖ ^ 4 ≤ t ^ 2 at hs
    rw [show ‖quaternionVector q‖ ^ 4 = (‖quaternionVector q‖ ^ 2) ^ 2 by ring,
      vector_norm_sq] at hs
    have hn : 0 ≤ ((Quaternion.normSq q : ℚ) : ℝ) := by
      exact_mod_cast Quaternion.normSq_nonneg (a := q)
    exact (sq_le_sq₀ hn ht).mp hs

private theorem hurwitz_ball_finite (t : ℝ) (ht : 0 ≤ t) : (hurwitzBall t).Finite := by
  have hf := ZSpan.setFinite_inter hurwitzBasis
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t + 1))
  apply (hf.preimage quaternionVector_injective.injOn).subset
  intro q hq
  refine ⟨?_, (vector_mem_lattice q).mpr hq.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖quaternionVector q‖ ^ 2 ≤ t := by rw [vector_norm_sq]; exact hq.2
  nlinarith [norm_nonneg (quaternionVector q), sq_nonneg (‖quaternionVector q‖ - 1)]

private theorem hurwitz_count_limit :
    Filter.Tendsto (fun t : ℝ => ((hurwitzBall t).ncard : ℝ) / t ^ 2) Filter.atTop
      (nhds ((MeasureTheory.volume.real (Metric.closedBall (0 : E) 1)) /
        ZLattice.covolume hurwitzLattice)) := by
  have h := lattice_count_limit.comp (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  symm
  congr 1
  exact_mod_cast (ball_bij t ht).ncard_eq

local notation "κ" => (MeasureTheory.volume.real (Metric.closedBall (0 : E) 1)) /
  ZLattice.covolume hurwitzLattice

private theorem count_coefficient_pos : 0 < κ := by
  refine div_pos ?_ (ZLattice.covolume_pos hurwitzLattice)
  exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_closedBall_pos
    MeasureTheory.volume (0 : E) (by norm_num : (0 : ℝ) < 1)))
    (ne_of_lt (isCompact_closedBall (0 : E) 1).measure_lt_top)

private abbrev hurwitzNonzeroBall (t : ℝ) : Set (Quaternion ℚ) := hurwitzBall t \ {0}

private theorem nonzero_ball_card (t : ℝ) (ht : 0 ≤ t) :
    (hurwitzNonzeroBall t).ncard + 1 = (hurwitzBall t).ncard := by
  have h0 : ({0} : Set (Quaternion ℚ)) ⊆ hurwitzBall t := by
    intro q hq
    have hq0 : q = 0 := Set.mem_singleton_iff.mp hq
    subst q
    exact ⟨Or.inl ⟨0, 0, 0, 0, by simp⟩, by simpa using ht⟩
  simpa using Set.ncard_sdiff_add_ncard_of_subset h0 (hurwitz_ball_finite t ht)

private theorem hurwitz_nonzero_count_limit :
    Filter.Tendsto (fun t : ℝ => ((hurwitzNonzeroBall t).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds κ) := by
  have hi : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h := hurwitz_count_limit.sub hi
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hc : ((hurwitzNonzeroBall t).ncard : ℝ) + 1 = (hurwitzBall t).ncard := by
    exact_mod_cast nonzero_ball_card t ht
  simp only [hc.symm, add_div, one_div]
  ring

private theorem hurwitz_scaled_count_limit (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => ((hurwitzBall (c * t)).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds (κ * c ^ 2)) := by
  have h := (hurwitz_count_limit.comp
    ((Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id)).mul_const (c ^ 2)
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  field_simp

private abbrev hurwitzShell (a b t : ℝ) : Set (Quaternion ℚ) :=
  hurwitzBall (b * t) \ hurwitzBall (a * t)

private theorem shell_card (a b t : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ((hurwitzShell a b t).ncard : ℝ) =
      (hurwitzBall (b * t)).ncard - (hurwitzBall (a * t)).ncard := by
  have hsubset : hurwitzBall (a * t) ⊆ hurwitzBall (b * t) := by
    intro q hq
    exact ⟨hq.1, hq.2.trans (mul_le_mul_of_nonneg_right hab ht)⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsubset
    (hurwitz_ball_finite _ (mul_nonneg (ha.trans hab) ht))
  have hcast : ((hurwitzShell a b t).ncard : ℝ) + (hurwitzBall (a * t)).ncard =
      (hurwitzBall (b * t)).ncard := by exact_mod_cast hcard
  linarith

private theorem shell_count_limit (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun t : ℝ => ((hurwitzShell a b t).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds (κ * (b ^ 2 - a ^ 2))) := by
  have h := (hurwitz_scaled_count_limit b (ha.trans_le hab)).sub
    (hurwitz_scaled_count_limit a ha)
  rw [← mul_sub] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [shell_card a b t hab ha.le ht, sub_div]

private noncomputable def lowerEndpoint : Fin 6 → ℝ := ![1 / 48, 1 / 40, 1 / 32,
  1 / 24, 1 / 9, 1 / 4]
private noncomputable def upperEndpoint : Fin 6 → ℝ := ![1 / 45, 1 / 36, 1 / 27,
  1 / 12, 1 / 8, 1]
private noncomputable abbrev intervalQuaternions (t : ℝ) : Set (Quaternion ℚ) :=
  ⋃ i : Fin 6, hurwitzShell (lowerEndpoint i) (upperEndpoint i) t

private theorem endpoint_bounds (i : Fin 6) :
    0 < lowerEndpoint i ∧ lowerEndpoint i ≤ upperEndpoint i ∧ upperEndpoint i ≤ 1 := by
  fin_cases i <;> norm_num [lowerEndpoint, upperEndpoint]

private theorem mem_shell (a b t : ℝ) (q : Quaternion ℚ) : q ∈ hurwitzShell a b t ↔
    q ∈ 𝐇 ∧ a * t < ((Quaternion.normSq q : ℚ) : ℝ) ∧
      ((Quaternion.normSq q : ℚ) : ℝ) ≤ b * t := by
  constructor
  · rintro ⟨⟨hq, hb⟩, hn⟩
    exact ⟨hq, lt_of_not_ge (fun ha => hn ⟨hq, ha⟩), hb⟩
  · rintro ⟨hq, ha, hb⟩
    exact ⟨⟨hq, hb⟩, fun h => (not_le_of_gt ha) h.2⟩

private theorem interval_shell_disjoint (t : ℝ) (ht : 0 < t) :
    Pairwise (fun i j : Fin 6 => Disjoint
      (hurwitzShell (lowerEndpoint i) (upperEndpoint i) t)
      (hurwitzShell (lowerEndpoint j) (upperEndpoint j) t)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨_, hqa, hqb⟩ := (mem_shell _ _ _ q).mp hq
  obtain ⟨_, hqa', hqb'⟩ := (mem_shell _ _ _ q).mp hq'
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    norm_num [lowerEndpoint, upperEndpoint] at hqa hqb hqa' hqb' <;>
    linarith only [ht, hqa, hqb, hqa', hqb']

private theorem interval_card_sum (t : ℝ) (ht : 0 < t) :
    (intervalQuaternions t).ncard =
      ∑ i : Fin 6, (hurwitzShell (lowerEndpoint i) (upperEndpoint i) t).ncard := by
  simpa only [finsum_eq_sum_of_fintype] using Set.ncard_iUnion_of_finite (fun i =>
    (hurwitz_ball_finite _ (mul_nonneg
      ((endpoint_bounds i).1.le.trans (endpoint_bounds i).2.1) ht.le)).subset Set.sdiff_subset)
    (interval_shell_disjoint t ht)

private theorem interval_count_limit :
    Filter.Tendsto (fun t : ℝ => ((intervalQuaternions t).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds (κ * (17665627 / 18662400))) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    shell_count_limit (lowerEndpoint i) (upperEndpoint i)
      (endpoint_bounds i).1 (endpoint_bounds i).2.1)
  have hconstant : (∑ i : Fin 6, κ * (upperEndpoint i ^ 2 - lowerEndpoint i ^ 2)) =
      κ * (17665627 / 18662400) := by
    norm_num [Fin.sum_univ_succ, lowerEndpoint, upperEndpoint]
    ring
  rw [hconstant] at hsum
  apply hsum.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [interval_card_sum t ht, Nat.cast_sum, Finset.sum_div]

private theorem interval_density_limit :
    Filter.Tendsto (fun t : ℝ => ((intervalQuaternions t).ncard : ℝ) /
      (hurwitzNonzeroBall t).ncard) Filter.atTop (nhds (17665627 / 18662400)) := by
  have h := interval_count_limit.div hurwitz_nonzero_count_limit count_coefficient_pos.ne'
  have heq : κ * (17665627 / 18662400) / κ = 17665627 / 18662400 := by
    exact mul_div_cancel_left₀ _ count_coefficient_pos.ne'
  rw [heq] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 ht.ne')]

private theorem interval_union_bounds (M x : ℚ) (hM : 0 < M) (hx : 𝒯(M, x)) :
    M / 48 < x ∧ x ≤ M := by
  rcases hx with h | h | h | h | h | h <;> constructor <;> linarith

private theorem interval_union_no_gp (M x : ℚ) (n : ℕ) (hM : 0 < M) (hn : 2 ≤ n)
    (hx : 𝒯(M, x)) (hy : 𝒯(M, x * (n : ℚ))) (hz : 𝒯(M, x * (n : ℚ) ^ 2)) : False := by
  have hx' := (interval_union_bounds M x hM hx).1
  have hz' := (interval_union_bounds M (x * (n : ℚ) ^ 2) hM hz).2
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn6 : n ≤ 6 := by
    by_contra h
    have hn7 : (7 : ℚ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
    have hsq : (49 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
    have hx0 : 0 < x := by linarith
    nlinarith
  interval_cases n <;> norm_num at hx hy hz <;>
    rcases hx with h | h | h | h | h | h <;>
    rcases hy with h' | h' | h' | h' | h' | h' <;>
    first | linarith | rcases hz with h'' | h'' | h'' | h'' | h'' | h'' <;> linarith

private theorem scale_succ (i : ℕ) :
    (48 : ℚ) ^ (2 ^ (i + 1)) = ((48 : ℚ) ^ (2 ^ i)) ^ 2 := by
  rw [pow_succ, pow_mul]

private theorem scale_mono (i j : ℕ) (hij : i ≤ j) :
    (48 : ℚ) ^ (2 ^ i) ≤ (48 : ℚ) ^ (2 ^ j) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hij)

private theorem scale_ge (i : ℕ) (hi : 1 ≤ i) :
    (2304 : ℚ) ≤ (48 : ℚ) ^ (2 ^ i) := by
  convert scale_mono 1 i hi using 1
  norm_num

private theorem scales_no_cross (i j k : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (a b c : ℚ) (ha : 𝒯((48 : ℚ) ^ (2 ^ i), a))
    (hb : 𝒯((48 : ℚ) ^ (2 ^ j), b)) (hc : 𝒯((48 : ℚ) ^ (2 ^ k), c))
    (hab : a < b) (hbc : b < c) (hgp : b ^ 2 = a * c) : i = j ∧ j = k := by
  have hMi := scale_ge i hi
  have hMj := scale_ge j hj
  have hMk := scale_ge k hk
  have ha' := interval_union_bounds _ _ (by positivity) ha
  have hb' := interval_union_bounds _ _ (by positivity) hb
  have hc' := interval_union_bounds _ _ (by positivity) hc
  have hstep (u v : ℕ) (huv : u < v) :
      ((48 : ℚ) ^ (2 ^ u)) ^ 2 ≤ (48 : ℚ) ^ (2 ^ v) := by
    rw [← scale_succ]
    exact scale_mono _ _ huv
  have hij : i ≤ j := by
    by_contra h
    have hs := hstep j i (by omega)
    nlinarith
  have hjk : j ≤ k := by
    by_contra h
    have hs := hstep k j (by omega)
    nlinarith
  have hjk' : j = k := by
    by_contra h
    have hs := hstep j k (by omega)
    have ha48 : 48 < a := by linarith
    have hc0 : 0 < c := by linarith
    have hbsq : b ^ 2 ≤ ((48 : ℚ) ^ (2 ^ j)) ^ 2 := by
      nlinarith
    nlinarith
  subst k
  have hij' : i = j := by
    by_contra h
    have hs := hstep i j (by omega)
    have hb0 : 0 < b := by linarith
    have hc0 : 0 < c := by linarith
    have hac : a * c ≤ (48 : ℚ) ^ (2 ^ i) * (48 : ℚ) ^ (2 ^ j) :=
      mul_le_mul ha'.2 hc'.2 (by linarith) (by positivity)
    have hbM : (48 : ℚ) ^ (2 ^ j) < 48 * b := by linarith
    have hMib : (48 : ℚ) ^ (2 ^ i) < b := by nlinarith
    nlinarith
  exact ⟨hij', rfl⟩

private theorem interval_union_gpFree : GPFree (𝐒ᴳ 𝐋) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro a ha r hr ha0 hr0 hr1 h
  obtain ⟨m, hm, ham⟩ := h.1.2
  obtain ⟨n, hn⟩ := hurwitz_normSq_nat hr
  have hn0 : n ≠ 0 := by
    intro hzero
    exact hr0 (Quaternion.normSq_eq_zero.mp (by simpa [hzero] using hn))
  have hn1 : n ≠ 1 := by
    intro hone
    exact hr1 (by simpa [hone] using hn)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨i, hi, hmi⟩ := hm.2
  obtain ⟨m', hm', harm'⟩ := h.2.1.2
  obtain ⟨j, hj, hmj⟩ := hm'.2
  obtain ⟨m'', hm'', harrm''⟩ := h.2.2.2
  obtain ⟨k, hk, hmk⟩ := hm''.2
  have hm'cast : (m' : ℚ) = (m : ℚ) * n := by
    rw [← harm', map_mul, ham, hn]
  have hm''cast : (m'' : ℚ) = (m : ℚ) * (n : ℚ) ^ 2 := by
    rw [← harrm'', map_mul, map_pow, ham, hn]
  have hmpos : (0 : ℚ) < m := by exact_mod_cast hm.1
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hab : (m : ℚ) < m' := by rw [hm'cast]; nlinarith
  have hbc : (m' : ℚ) < m'' := by rw [hm'cast, hm''cast]; nlinarith
  have hgp : (m' : ℚ) ^ 2 = (m : ℚ) * m'' := by rw [hm'cast, hm''cast]; ring
  obtain ⟨rfl, rfl⟩ := scales_no_cross i j k hi hj hk _ _ _ hmi hmj hmk hab hbc hgp
  rw [hm'cast] at hmj
  rw [hm''cast] at hmk
  exact interval_union_no_gp _ _ n (by positivity) hn2 hmi hmj hmk

private theorem supremum_bounds_of_density_estimates
    (hu : ∀ A : Set (Quaternion ℚ), GPFree A →
      Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop ≤ (20 / 21 : ℝ))
    (hl : ∃ A : Set (Quaternion ℚ), GPFree A ∧
      (17665627 / 18662400 : ℝ) ≤ Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop) :
    let m : ℝ := sSup (Set.ofPred fun x : ℝ => ∃ A : Set (Quaternion ℚ), (GPFree A) ∧
      Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop = x)
    17665627 / 18662400 ≤ m ∧ m ≤ 20 / 21 := by
  obtain ⟨A, hA, hl⟩ := hl
  have hbounded : BddAbove (Set.ofPred fun x : ℝ => ∃ B : Set (Quaternion ℚ), GPFree B ∧
      Filter.limsup (fun N : ℕ => ρ B N) Filter.atTop = x) := by
    refine ⟨20 / 21, ?_⟩
    rintro x ⟨B, hB, rfl⟩
    exact hu B hB
  exact ⟨le_csSup_of_le hbounded ⟨A, hA, rfl⟩ hl,
    csSup_le ⟨_, A, hA, rfl⟩ (by rintro x ⟨B, hB, rfl⟩; exact hu B hB)⟩


private theorem hurwitz_cutoff_eq (N : ℕ) : 𝐒 N = hurwitzNonzeroBall (N : ℝ) := by
  ext q
  constructor
  · rintro ⟨hq, hq0, hn⟩
    exact ⟨⟨hq, by exact_mod_cast hn⟩, by simpa using hq0⟩
  · rintro ⟨⟨hq, hn⟩, hq0⟩
    exact ⟨hq, by simpa using hq0, by exact_mod_cast hn⟩

private theorem hurwitz_cutoff_finite (N : ℕ) : (𝐒 N).Finite := by
  rw [hurwitz_cutoff_eq]
  exact (hurwitz_ball_finite N (Nat.cast_nonneg _)).sdiff

private theorem density_ratio_bounds (A : Set (Quaternion ℚ)) (N : ℕ) :
    0 ≤ ρ A N ∧ ρ A N ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  by_cases hzero : ((𝐒 N).ncard : ℝ) = 0
  · simp only [hzero, div_zero, zero_le_one]
  · have hpos : 0 < ((𝐒 N).ncard : ℝ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hzero)
    apply (div_le_iff₀ hpos).mpr
    have hcard : ((A ∩ 𝐒 N).ncard : ℝ) ≤ (𝐒 N).ncard := by
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (hurwitz_cutoff_finite N)
    simpa using hcard

private theorem interval_membership (q : Quaternion ℚ) (t : ℝ) :
    q ∈ intervalQuaternions t ↔ q ∈ 𝐇 ∧ 𝒯(t, ((Quaternion.normSq q : ℚ) : ℝ)) := by
  simp only [intervalQuaternions, Set.mem_iUnion, Fin.exists_fin_succ, mem_shell]
  norm_num [lowerEndpoint, upperEndpoint, and_or_left, div_eq_mul_inv, mul_comm]

private theorem scales_tendsto :
    Filter.Tendsto (fun i : ℕ => (48 : ℕ) ^ (2 ^ i)) Filter.atTop Filter.atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 48)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))

private theorem interval_union_density_lower :
    (17665627 / 18662400 : ℝ) ≤
      Filter.limsup (fun N : ℕ => ρ (𝐒ᴳ 𝐋) N) Filter.atTop := by
  let v : ℕ → ℕ := fun i => (48 : ℕ) ^ (2 ^ i)
  have hv : Filter.Tendsto v Filter.atTop Filter.atTop := scales_tendsto
  have hreal : Filter.Tendsto (fun i => (v i : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hv
  have hlim := interval_density_limit.comp hreal
  have hle : ∀ᶠ i : ℕ in Filter.atTop,
      ((intervalQuaternions (v i)).ncard : ℝ) / (hurwitzNonzeroBall (v i)).ncard ≤
        ρ (𝐒ᴳ 𝐋) (v i) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    rw [← hurwitz_cutoff_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((hurwitz_cutoff_finite _).inter_of_right _)
    intro q hq
    obtain ⟨hqH, hqt⟩ := (interval_membership q (v i)).mp hq
    obtain ⟨n, hn⟩ := hurwitz_normSq_nat hqH
    have hqn : 𝒯((v i : ℚ), Quaternion.normSq q) := by
      have hcast : 𝒯(((v i : ℚ) : ℝ), ((Quaternion.normSq q : ℚ) : ℝ)) := by
        simpa only [Rat.cast_natCast] using hqt
      norm_cast at hcast
    have hbound := interval_union_bounds (v i : ℚ) (Quaternion.normSq q)
      (by positivity) hqn
    have hnpos : 0 < n := by
      have hnorm : (0 : ℚ) < Quaternion.normSq q := by linarith [show (0 : ℚ) < v i by positivity]
      exact_mod_cast hn ▸ hnorm
    refine ⟨⟨hqH, n, ⟨hnpos, i, hi, ?_⟩, hn⟩, hqH, ?_, hbound.2⟩
    · simpa [v, Nat.cast_pow, hn] using hqn
    · exact Quaternion.normSq_ne_zero.mp (by rw [hn]; exact_mod_cast hnpos.ne')
  have hleft : Filter.atTop.IsCoboundedUnder (· ≤ ·)
      (fun i : ℕ => ((intervalQuaternions (v i)).ncard : ℝ) /
        (hurwitzNonzeroBall (v i)).ncard) :=
    Filter.isCoboundedUnder_le_of_le _ (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hright : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun i : ℕ => ρ (𝐒ᴳ 𝐋) (v i)) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall (fun i => (density_ratio_bounds (𝐒ᴳ 𝐋) (v i)).2)
  have hmono := Filter.limsup_le_limsup hle hleft hright
  have heqlim : Filter.limsup (fun i : ℕ =>
      ((intervalQuaternions (v i)).ncard : ℝ) / (hurwitzNonzeroBall (v i)).ncard)
        Filter.atTop = (17665627 / 18662400 : ℝ) := hlim.limsup_eq
  rw [heqlim] at hmono
  have hbounded : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun N : ℕ => ρ (𝐒ᴳ 𝐋) N) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall (fun N => (density_ratio_bounds (𝐒ᴳ 𝐋) N).2)
  have hcob : (Filter.map v Filter.atTop).IsCoboundedUnder (· ≤ ·)
      (fun N : ℕ => ρ (𝐒ᴳ 𝐋) N) :=
    Filter.isCoboundedUnder_le_of_le _ (fun N => (density_ratio_bounds (𝐒ᴳ 𝐋) N).1)
  exact hmono.trans (by
    simpa only [Function.comp_def] using hv.limsup_comp_le_limsup hcob hbounded)

private abbrev progressionRatio : Quaternion ℚ := ⟨1, 1, 0, 0⟩

private theorem progressionRatio_norm : Quaternion.normSq progressionRatio = 2 := by
  norm_num [progressionRatio, Quaternion.normSq_def']

private theorem progressionRatio_ne_zero : progressionRatio ≠ 0 := by
  intro h
  have hn := congrArg Quaternion.normSq h
  rw [progressionRatio_norm, map_zero] at hn
  norm_num at hn

private theorem progressionRatio_hurwitz : progressionRatio ∈ 𝐇 :=
  Or.inl ⟨1, 1, 0, 0, by simp⟩

private theorem mul_progressionRatio_hurwitz (q : Quaternion ℚ) (hq : q ∈ 𝐇) :
    q * progressionRatio ∈ 𝐇 := by
  rcases hq with ⟨a, b, c, d, ha, hb, hc, hd⟩ | ⟨a, b, c, d, ha, hb, hc, hd⟩
  · refine Or.inl ⟨a - b, a + b, c + d, d - c, ?_, ?_, ?_, ?_⟩ <;>
      simp [progressionRatio, ha, hb, hc, hd]
    ring
  · refine Or.inl ⟨a - b, a + b + 1, c + d + 1, d - c, ?_, ?_, ?_, ?_⟩ <;>
      simp [progressionRatio, ha, hb, hc, hd] <;> ring

private theorem mul_progressionRatio_pow_hurwitz (q : Quaternion ℚ) (hq : q ∈ 𝐇) (n : ℕ) :
    q * progressionRatio ^ n ∈ 𝐇 := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul_progressionRatio_hurwitz _ ih

private theorem mul_progressionRatio_norm (q : Quaternion ℚ) :
    ((Quaternion.normSq (q * progressionRatio) : ℚ) : ℝ) =
      2 * ((Quaternion.normSq q : ℚ) : ℝ) := by
  rw [map_mul, progressionRatio_norm]
  push_cast
  ring

private abbrev primitiveHurwitzBall (t : ℝ) : Set (Quaternion ℚ) :=
  {q | q ∈ 𝐇 ∧ q ≠ 0 ∧ ((Quaternion.normSq q : ℚ) : ℝ) ≤ t ∧
    ¬ ∃ b ∈ 𝐇, b ≠ 0 ∧ q = b * progressionRatio}

private theorem primitive_ball_eq (t : ℝ) : primitiveHurwitzBall t =
    hurwitzNonzeroBall t \ (fun q => q * progressionRatio) '' hurwitzNonzeroBall (t / 2) := by
  ext q
  constructor
  · rintro ⟨hq, hq0, hn, hprim⟩
    refine ⟨⟨⟨hq, hn⟩, by simpa using hq0⟩, ?_⟩
    rintro ⟨b, ⟨⟨hb, _⟩, hb0⟩, hbeq⟩
    exact hprim ⟨b, hb, by simpa using hb0, hbeq.symm⟩
  · rintro ⟨⟨⟨hq, hn⟩, hq0⟩, hnot⟩
    refine ⟨hq, by simpa using hq0, hn, ?_⟩
    rintro ⟨b, hb, hb0, rfl⟩
    apply hnot
    refine ⟨b, ⟨⟨hb, ?_⟩, by simpa using hb0⟩, rfl⟩
    rw [mul_progressionRatio_norm] at hn
    linarith

private theorem primitive_ball_finite (t : ℝ) (ht : 0 ≤ t) :
    (primitiveHurwitzBall t).Finite := by
  rw [primitive_ball_eq]
  exact ((hurwitz_ball_finite t ht).sdiff).sdiff

private theorem primitive_ball_card (t : ℝ) (ht : 0 ≤ t) :
    ((primitiveHurwitzBall t).ncard : ℝ) =
      (hurwitzNonzeroBall t).ncard - (hurwitzNonzeroBall (t / 2)).ncard := by
  have hsub : (fun q => q * progressionRatio) '' hurwitzNonzeroBall (t / 2) ⊆
      hurwitzNonzeroBall t := by
    rintro q ⟨b, ⟨⟨hb, hbn⟩, hb0⟩, rfl⟩
    refine ⟨⟨mul_progressionRatio_hurwitz b hb, ?_⟩, ?_⟩
    · rw [mul_progressionRatio_norm]
      linarith
    · simpa using mul_ne_zero (by simpa using hb0) progressionRatio_ne_zero
  have hi : Function.Injective (fun q : Quaternion ℚ => q * progressionRatio) :=
    fun _ _ h => mul_right_cancel₀ progressionRatio_ne_zero h
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub ((hurwitz_ball_finite t ht).sdiff)
  rw [← primitive_ball_eq, Set.ncard_image_of_injective _ hi] at hcard
  have hcast : ((primitiveHurwitzBall t).ncard : ℝ) + (hurwitzNonzeroBall (t / 2)).ncard =
      (hurwitzNonzeroBall t).ncard := by exact_mod_cast hcard
  linarith

private theorem primitive_pow_unique (s t : ℝ) (b c : Quaternion ℚ)
    (hb : b ∈ primitiveHurwitzBall s) (hc : c ∈ primitiveHurwitzBall t) (m n : ℕ)
    (heq : b * progressionRatio ^ m = c * progressionRatio ^ n) : m = n ∧ b = c := by
  have hnotlt (r : ℝ) (u v : Quaternion ℚ) (hu : u ∈ primitiveHurwitzBall r)
      (hv : v ∈ 𝐇) (hv0 : v ≠ 0) (i j : ℕ)
      (h : u * progressionRatio ^ i = v * progressionRatio ^ j) : ¬ i < j := by
    intro hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hij
    have hh : u = (v * progressionRatio ^ k) * progressionRatio := by
      have hj : j = (k + 1) + i := by omega
      rw [hj, pow_add, ← mul_assoc] at h
      have huEq := mul_right_cancel₀ (pow_ne_zero i progressionRatio_ne_zero) h
      simpa only [pow_succ, mul_assoc] using huEq
    exact hu.2.2.2 ⟨v * progressionRatio ^ k,
      mul_progressionRatio_pow_hurwitz v hv k,
      mul_ne_zero hv0 (pow_ne_zero k progressionRatio_ne_zero), hh⟩
  have hmn : m = n := by
    have h1 := hnotlt s b c hb hc.1 hc.2.1 m n heq
    have h2 := hnotlt t c b hc hb.1 hb.2.1 n m heq.symm
    omega
  refine ⟨hmn, ?_⟩
  subst n
  exact mul_right_cancel₀ (pow_ne_zero m progressionRatio_ne_zero) heq

private theorem mul_progressionRatio_pow_norm (q : Quaternion ℚ) (n : ℕ) :
    ((Quaternion.normSq (q * progressionRatio ^ n) : ℚ) : ℝ) =
      ((Quaternion.normSq q : ℚ) : ℝ) * 2 ^ n := by
  rw [map_mul, map_pow, progressionRatio_norm]
  push_cast
  rfl

private theorem missing_progression_index (A : Set (Quaternion ℚ)) (hA : GPFree A)
    (b : Quaternion ℚ) (hb : b ∈ 𝐇) (hb0 : b ≠ 0) (n : ℕ) :
    ∃ k : Fin 3, b * progressionRatio ^ (3 * n + k.val) ∉ A := by
  by_cases h0 : b * progressionRatio ^ (3 * n) ∈ A
  · by_cases h1 : b * progressionRatio ^ (3 * n + 1) ∈ A
    · refine ⟨2, ?_⟩
      intro h2
      change b * progressionRatio ^ (3 * n + 2) ∈ A at h2
      apply hA.2 (b * progressionRatio ^ (3 * n))
        (mul_progressionRatio_pow_hurwitz b hb _) progressionRatio progressionRatio_hurwitz
        (mul_ne_zero hb0 (pow_ne_zero _ progressionRatio_ne_zero)) progressionRatio_ne_zero
        (by rw [progressionRatio_norm]; norm_num)
      exact ⟨h0, by simpa only [pow_succ, mul_assoc] using h1,
        by simpa only [pow_add, mul_assoc] using h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, by simpa using h0⟩

private theorem progression_entry_mem (t : ℝ) (b : Quaternion ℚ) (n : ℕ)
    (hb : b ∈ primitiveHurwitzBall (t / 2 ^ (3 * n + 2))) (k : Fin 3) :
    b * progressionRatio ^ (3 * n + k.val) ∈ hurwitzNonzeroBall t := by
  refine ⟨⟨mul_progressionRatio_pow_hurwitz b hb.1 _, ?_⟩,
    by
      simpa only [Set.mem_singleton_iff] using
        mul_ne_zero hb.2.1 (pow_ne_zero (3 * n + k.val) progressionRatio_ne_zero)⟩
  rw [mul_progressionRatio_pow_norm]
  have hpow : (2 : ℝ) ^ (3 * n + k.val) ≤ 2 ^ (3 * n + 2) :=
    pow_le_pow_right₀ (by norm_num) (by have hk := k.isLt; omega)
  have hn : 0 ≤ ((Quaternion.normSq b : ℚ) : ℝ) := by
    exact_mod_cast Quaternion.normSq_nonneg (a := b)
  have hle := mul_le_mul_of_nonneg_left hpow hn
  have hbnd := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (3 * n + 2))).mp hb.2.2.1
  exact hle.trans hbnd

private theorem progression_packing (A : Set (Quaternion ℚ)) (hA : GPFree A)
    (t : ℝ) (ht : 0 ≤ t) (K : ℕ) :
    (∑ i : Fin K, (primitiveHurwitzBall (t / 2 ^ (3 * i.val + 2))).ncard) ≤
      (hurwitzNonzeroBall t \ A).ncard := by
  classical
  let : ∀ i : Fin K, Fintype (primitiveHurwitzBall (t / 2 ^ (3 * i.val + 2))) := fun i =>
    (primitive_ball_finite _ (div_nonneg ht (by positivity))).fintype
  let D := Σ i : Fin K, primitiveHurwitzBall (t / 2 ^ (3 * i.val + 2))
  let k (d : D) : Fin 3 := Classical.choose
    (missing_progression_index A hA d.2.val d.2.property.1 d.2.property.2.1 d.1.val)
  have hk (d : D) : d.2.val * progressionRatio ^ (3 * d.1.val + (k d).val) ∉ A :=
    Classical.choose_spec (missing_progression_index A hA d.2.val d.2.property.1
      d.2.property.2.1 d.1.val)
  let f (d : D) : ↥(hurwitzNonzeroBall t \ A) :=
    ⟨d.2.val * progressionRatio ^ (3 * d.1.val + (k d).val),
      progression_entry_mem t d.2.val d.1.val d.2.property (k d), hk d⟩
  have hf : Function.Injective f := by
    intro d e heq
    have hq := congrArg Subtype.val heq
    obtain ⟨hexp, hbase⟩ := primitive_pow_unique _ _ d.2.val e.2.val d.2.property e.2.property
      (3 * d.1.val + (k d).val) (3 * e.1.val + (k e).val) hq
    have hi : d.1 = e.1 := by
      apply Fin.ext
      have hd := (k d).isLt
      have he := (k e).isLt
      omega
    rcases d with ⟨i, b⟩
    rcases e with ⟨j, c⟩
    dsimp only at hi hbase ⊢
    subst j
    congr 1
    exact Subtype.ext hbase
  let : Fintype ↥(hurwitzNonzeroBall t \ A) := ((hurwitz_ball_finite t ht).sdiff.sdiff).fintype
  have hcard : Nat.card D ≤ Nat.card ↥(hurwitzNonzeroBall t \ A) :=
    Nat.card_le_card_of_injective f hf
  simpa only [D, Nat.card_sigma, Nat.card_coe_set_eq] using hcard

private theorem nonzero_scaled_count_limit (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => ((hurwitzNonzeroBall (c * t)).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds (κ * c ^ 2)) := by
  have h := (hurwitz_nonzero_count_limit.comp
    ((Filter.tendsto_const_mul_atTop_of_pos hc).mpr Filter.tendsto_id)).mul_const (c ^ 2)
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  field_simp

private theorem primitive_scaled_count_limit (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => ((primitiveHurwitzBall (c * t)).ncard : ℝ) / t ^ 2)
      Filter.atTop (nhds (κ * ((3 / 4) * c ^ 2))) := by
  have h := (nonzero_scaled_count_limit c hc).sub (nonzero_scaled_count_limit (c / 2)
    (by positivity))
  have hconstant : κ * c ^ 2 - κ * (c / 2) ^ 2 = κ * ((3 / 4) * c ^ 2) := by ring
  rw [hconstant] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [primitive_ball_card _ (mul_nonneg hc.le ht), show (c * t) / 2 = (c / 2) * t by ring,
    sub_div]

private noncomputable def packingCoefficient (K : ℕ) : ℝ :=
  ∑ i : Fin K, (3 / 4) * (1 / (2 : ℝ) ^ (3 * i.val + 2)) ^ 2

private theorem packing_density_limit (K : ℕ) :
    Filter.Tendsto (fun t : ℝ =>
      (∑ i : Fin K, ((primitiveHurwitzBall (t / 2 ^ (3 * i.val + 2))).ncard : ℝ)) /
        (hurwitzNonzeroBall t).ncard) Filter.atTop (nhds (packingCoefficient K)) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => primitive_scaled_count_limit
    (1 / (2 : ℝ) ^ (3 * (i : Fin K).val + 2)) (by positivity))
  simp only [← Finset.mul_sum] at hsum
  have h := hsum.div hurwitz_nonzero_count_limit count_coefficient_pos.ne'
  rw [mul_div_cancel_left₀ _ count_coefficient_pos.ne'] at h
  rw [packingCoefficient, ← Finset.mul_sum]
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [one_div, inv_mul_eq_div, ← Finset.sum_div, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 ht.ne')]

private theorem packing_coefficient_eq (K : ℕ) :
    packingCoefficient K = (1 / 21) * (1 - (1 / 64 : ℝ) ^ K) := by
  have hterm (n : ℕ) : (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ (3 * n + 2)) ^ 2 =
      (3 / 64) * (1 / 64 : ℝ) ^ n := by
    have hpow : (2 : ℝ) ^ (3 * n + 2) = (8 : ℝ) ^ n * 4 := by
      rw [pow_add, pow_mul]
      norm_num
    have hpow2 : ((8 : ℝ) ^ n) ^ 2 = (64 : ℝ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      norm_num
    rw [hpow]
    simp only [div_pow, one_pow, mul_pow, hpow2]
    norm_num
    field_simp
    norm_num
  unfold packingCoefficient
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (1 / 64 : ℝ) ≠ 1)]
  ring

private theorem packing_coefficient_limit : Filter.Tendsto packingCoefficient Filter.atTop
    (nhds (1 / 21)) := by
  have hpow : Filter.Tendsto (fun K : ℕ => (1 / 64 : ℝ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have h := (hconst.sub hpow).const_mul (1 / 21 : ℝ)
  simp only [sub_zero, mul_one] at h
  exact h.congr' (Filter.Eventually.of_forall (fun K => (packing_coefficient_eq K).symm))

private theorem cutoff_card_pos (N : ℕ) (hN : 1 ≤ N) : 0 < ((𝐒 N).ncard : ℝ) := by
  have h1 : (1 : Quaternion ℚ) ∈ 𝐒 N :=
    ⟨Or.inl ⟨1, 0, 0, 0, by simp⟩, one_ne_zero, by
      simpa using (show (1 : ℚ) ≤ N by exact_mod_cast hN)⟩
  have hcard := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr h1) (hurwitz_cutoff_finite N)
  have hc : (1 : ℝ) ≤ (𝐒 N).ncard := by exact_mod_cast (by simpa using hcard : 1 ≤ (𝐒 N).ncard)
  linarith

private theorem density_le_packing (A : Set (Quaternion ℚ)) (hA : GPFree A) (K : ℕ) :
    Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop ≤ 1 - packingCoefficient K := by
  have hp := (packing_density_limit K).comp
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ))
      Filter.atTop Filter.atTop)
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hlim := hconst.sub hp
  have hle : ∀ᶠ N : ℕ in Filter.atTop, ρ A N ≤
      1 - (∑ i : Fin K, ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) /
        (hurwitzNonzeroBall N).ncard := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hpack := progression_packing A hA N (Nat.cast_nonneg _) K
    rw [← hurwitz_cutoff_eq] at hpack ⊢
    have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (𝐒 N) A (hurwitz_cutoff_finite N)
    rw [Set.inter_comm (𝐒 N) A] at hpart
    have hp : (∑ i : Fin K,
        ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) ≤
          (𝐒 N \ A).ncard := by exact_mod_cast hpack
    have htot : ((A ∩ 𝐒 N).ncard : ℝ) + (𝐒 N \ A).ncard = (𝐒 N).ncard := by
      exact_mod_cast hpart
    change ρ A N ≤ 1 - (∑ i : Fin K,
      ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) / (𝐒 N).ncard
    rw [div_le_iff₀ (cutoff_card_pos N hN), sub_mul, one_mul,
      div_mul_cancel₀ _ (cutoff_card_pos N hN).ne']
    linarith
  have hcob : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun N : ℕ => ρ A N) :=
    Filter.isCoboundedUnder_le_of_le _ (fun N => (density_ratio_bounds A N).1)
  have hbounded : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ =>
      1 - (∑ i : Fin K, ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) /
        (hurwitzNonzeroBall N).ncard) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    apply Filter.Eventually.of_forall
    intro N
    have hnonneg : 0 ≤ (∑ i : Fin K,
        ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) /
          (hurwitzNonzeroBall N).ncard :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have h := Filter.limsup_le_limsup hle hcob hbounded
  have hlimsup : Filter.limsup (fun N : ℕ =>
      1 - (∑ i : Fin K, ((primitiveHurwitzBall ((N : ℝ) / 2 ^ (3 * i.val + 2))).ncard : ℝ)) /
        (hurwitzNonzeroBall N).ncard) Filter.atTop = 1 - packingCoefficient K := hlim.limsup_eq
  rwa [hlimsup] at h

private theorem upper_density_bound (A : Set (Quaternion ℚ)) (hA : GPFree A) :
    Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop ≤ 20 / 21 := by
  have hlim : Filter.Tendsto (fun K : ℕ => 1 - packingCoefficient K) Filter.atTop
      (nhds (20 / 21 : ℝ)) := by
    convert tendsto_const_nhds.sub packing_coefficient_limit using 1
    norm_num
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (density_le_packing A hA))

/-- **Upper bound for geometric-progression-free Hurwitz sets.** Let $Q_{\mathrm{Hur}}$ be the
set of Hurwitz quaternions, the rational quaternions whose four coordinates are all integers or
all lie in $\mathbb{Z} + \tfrac12$, and let $\mathrm{Nm}(q)$ be the sum of the squares of the
coordinates of $q$. For $N \in \mathbb{N}$ let $S(N)$ be the set of nonzero
$q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \le N$. Let $A \subseteq Q_{\mathrm{Hur}}$ be free
of 3-term geometric progressions: there are no $a, r \in Q_{\mathrm{Hur}}$ with $a \ne 0$,
$r \ne 0$ and $\mathrm{Nm}(r) \ne 1$ such that $a$, $ar$ and $ar^2$ all lie in $A$. Then the
upper density $\limsup_{N \to \infty} |A \cap S(N)| / |S(N)|$ of $A$ is at most $20/21$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 13. -/
public theorem upperDensity_le_of_hurwitz_gpFree (A : Set (Quaternion ℚ))
    (hA : GPFree A) :
    Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop ≤ 20 / 21 :=
  upper_density_bound A hA

/-- **Bounds on the supremum of upper densities of geometric-progression-free Hurwitz sets.** Let
$Q_{\mathrm{Hur}}$ be the set of Hurwitz quaternions, the rational quaternions whose four
coordinates are all integers or all lie in $\mathbb{Z} + \tfrac12$, and let $\mathrm{Nm}(q)$ be
the sum of the squares of the coordinates of $q$. For $N \in \mathbb{N}$ let $S(N)$ be the set of
nonzero $q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \le N$, and define the upper density of a
set $A$ of quaternions as $\limsup_{N \to \infty} |A \cap S(N)| / |S(N)|$. Call
$A \subseteq Q_{\mathrm{Hur}}$ free of 3-term geometric progressions if there are no
$a, r \in Q_{\mathrm{Hur}}$ with $a \ne 0$, $r \ne 0$ and $\mathrm{Nm}(r) \ne 1$ such that $a$,
$ar$ and $ar^2$ all lie in $A$. Let $\bar m_{\mathrm{Hur}}$ be the supremum of the upper
densities of such sets. Then $17665627/18662400 \le \bar m_{\mathrm{Hur}} \le 20/21$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Theorem 14 (restated as the unnumbered theorem of the introduction). -/
public theorem sSup_upperDensity_hurwitz_gpFree_bounds :
    let m : ℝ := sSup (Set.ofPred fun x : ℝ => ∃ A : Set (Quaternion ℚ), (GPFree A) ∧
      Filter.limsup (fun N : ℕ => ρ A N) Filter.atTop = x)
    17665627 / 18662400 ≤ m ∧ m ≤ 20 / 21 := by
  apply supremum_bounds_of_density_estimates
  · exact upper_density_bound
  · exact ⟨𝐒ᴳ 𝐋, interval_union_gpFree, interval_union_density_lower⟩

end

end MetaMathlibExt
