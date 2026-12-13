/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Exact radius of linear independence under columnwise perturbations

A finite real vector family can be made dependent by moving each member by at most $r$
exactly when a linear combination of norm at most $r$ has coefficient absolute sum one.
The least such radius is attained. In particular, this distance is positive exactly when
deleting any one member strictly decreases the span.
-/

public section

open Set Metric Submodule

namespace IndependenceRadius

variable {ι : Type*}

/-- **Deleting a member strictly decreases the span exactly for independent families.**
Let $(v_i)_{i\in I}$ be a family in a left vector space over a division ring. The family is
linearly independent if and only if, for every $i\in I$, the span of the members with index
other than $i$ is properly contained in the span of the full family.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.3, p. 18, poses this criterion for a finite family. The arbitrary-index version follows
from the criterion for a vector not to belong to the span of the others. -/
theorem deletion_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (v : ι → V) :
    LinearIndependent K v ↔ ∀ i, span K (v '' (univ \ {i})) < span K (range v) := by
  rw [linearIndependent_iff_notMem_span]; apply forall_congr'; intro i
  have hle : span K (v '' (univ \ {i})) ≤ span K (range v) := span_mono (image_subset_range ..)
  constructor
  · intro h; exact lt_of_le_of_ne hle (fun he => h (he ▸ subset_span (mem_range_self i)))
  · intro h hi; apply h.not_ge; apply span_le.mpr; rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · simpa [hj] using hi
    · exact subset_span ⟨j, ⟨trivial, hj⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

private theorem normalized_iff (v : ι → E) : ¬ LinearIndependent ℝ v ↔
    ∃ c : ι → ℝ, (∑ i, |c i|) = 1 ∧ ∑ i, c i • v i = 0 := by
  classical
  rw [Fintype.not_linearIndependent_iff]; constructor
  · rintro ⟨b, hb, i, hi⟩; let M := ∑ j, |b j|
    have hM : 0 < M := (Finset.sum_pos_iff_of_nonneg (fun j _ => abs_nonneg (b j))).mpr
      ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩
    refine ⟨fun j => M⁻¹ * b j, ?_, ?_⟩
    · simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hM)]; rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hM.ne'
    · simp_rw [mul_smul]; rw [← Finset.smul_sum, hb, smul_zero]
  · rintro ⟨c, hc, hv⟩; refine ⟨c, hv, ?_⟩; by_contra! h; simp [h] at hc

/-- **Certificate for destroying independence with bounded columnwise errors.**
Let $(v_i)_{i\in I}$ be a finite family in a real normed space and let $r\in\mathbb R$. There exists
a dependent family $(w_i)$ with $\|v_i-w_i\|\le r$ for every $i$ if and only if there are
real coefficients $c_i$ with $\sum_i |c_i|=1$ and $\|\sum_i c_i v_i\|\le r$.

Source: proved here. -/
theorem perturbation_iff (v : ι → E) (r : ℝ) :
    (∃ w : ι → E, ¬ LinearIndependent ℝ w ∧ ∀ i, ‖v i - w i‖ ≤ r) ↔
      ∃ c : ι → ℝ, (∑ i, |c i|) = 1 ∧ ‖∑ i, c i • v i‖ ≤ r := by
  classical
  constructor
  · rintro ⟨w, hw, hdist⟩; obtain ⟨c, hc, hzero⟩ := (normalized_iff w).mp hw
    refine ⟨c, hc, ?_⟩
    calc
      ‖∑ i, c i • v i‖ = ‖∑ i, c i • (v i - w i)‖ := by
        simp only [smul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
      _ ≤ ∑ i, |c i| * r := norm_sum_le_of_le _ fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hdist i
      _ = r := by rw [← Finset.sum_mul, hc, one_mul]
  · rintro ⟨c, hc, hb⟩
    let z := ∑ i, c i • v i
    let s := fun i => if 0 ≤ c i then (1 : ℝ) else -1
    have hs (i) : c i * s i = |c i| := by
      dsimp [s]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    refine ⟨fun i => v i - s i • z, (normalized_iff _).mpr ⟨c, hc, ?_⟩, ?_⟩
    · simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, hs, ← Finset.sum_smul, hc, one_smul]
      exact sub_self z
    · intro i; simp only [sub_sub_cancel, norm_smul, Real.norm_eq_abs]
      dsimp [s]; split_ifs <;> simpa using hb

/-- **The smallest columnwise perturbation making a finite family dependent is attained.**
Let $(v_i)_{i\in I}$ be a nonempty finite family in a real normed space. Some real coefficients
$c_i$ with $\sum_i|c_i|=1$ minimize $\|\sum_i c_i v_i\|$ among all such normalized choices.
Their minimum $R$ is also the least nonnegative radius for which moving each $v_i$ by at most
$R$ can produce a dependent family. Moreover $R>0$ exactly when the original family is
linearly independent.

Source: proved here. -/
theorem least_radius [Nonempty ι] (v : ι → E) :
    ∃ c : ι → ℝ, (∑ i, |c i|) = 1 ∧
      (∀ b : ι → ℝ, (∑ i, |b i|) = 1 → ‖∑ i, c i • v i‖ ≤ ‖∑ i, b i • v i‖) ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ w : ι → E, ¬ LinearIndependent ℝ w ∧ ∀ i, ‖v i - w i‖ ≤ r}
        ‖∑ i, c i • v i‖ ∧ (0 < ‖∑ i, c i • v i‖ ↔ LinearIndependent ℝ v) := by
  classical
  let B := {c : ι → ℝ | (∑ i, |c i|) = 1}
  have hcomp : IsCompact B := by
    apply (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset
    · apply isClosed_eq _ continuous_const
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs
    · intro c hc; rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
      rw [Real.norm_eq_abs, ← show (∑ j, |c j|) = 1 from hc]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
  have hne : B.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    refine ⟨Pi.single j 1, ?_⟩; change (∑ i, |Pi.single j (1 : ℝ) i|) = 1
    simp [Pi.single_apply, abs_ite]
  obtain ⟨c, hc, hmin⟩ := hcomp.exists_isMinOn hne (f := fun b => ‖∑ i, b i • v i‖)
    (by apply Continuous.continuousOn; fun_prop)
  let R := ‖∑ i, c i • v i‖
  have hR : 0 ≤ R := norm_nonneg _
  refine ⟨c, hc, fun b hb => hmin hb, ⟨⟨hR, (perturbation_iff v R).mpr ⟨c, hc, le_rfl⟩⟩, ?_⟩, ?_⟩
  · rintro r ⟨-, h⟩; obtain ⟨b, hb, hle⟩ := (perturbation_iff v r).mp h
    exact (hmin hb).trans hle
  · constructor
    · intro hpos; by_contra h; obtain ⟨b, hb, hz⟩ := (normalized_iff _).mp h
      have hle : R ≤ ‖∑ i, b i • v i‖ := hmin hb
      rw [hz, norm_zero] at hle; exact hpos.not_ge hle
    · intro hi; apply norm_pos_iff.mpr; intro hz; exact ((normalized_iff v).mpr ⟨c, hc, hz⟩) hi

/-- **Exact dependence threshold for the standard coordinate vectors in the sup norm.**
In $\mathbb R^n$ with its sup norm, let $e_i$ be the standard coordinate vectors. For real
$r\ge0$, one can move each $e_i$ by distance at most $r$ so that the resulting family is
linearly dependent if and only if $n r\ge1$. In dimension zero no such perturbation exists.

Source: proved here. -/
theorem coordinate_threshold (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ w : Fin n → Fin n → ℝ, ¬ LinearIndependent ℝ w ∧
      ∀ i, ‖Pi.single i 1 - w i‖ ≤ r) ↔ 1 ≤ (n : ℝ) * r := by
  rw [perturbation_iff]
  have he (c : Fin n → ℝ) : ∑ i, c i • Pi.single i (1 : ℝ) = c := by
    ext j; simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  simp_rw [he]; constructor
  · rintro ⟨c, hc, hb⟩; rw [← hc]
    calc
      _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ =>
        (pi_norm_le_iff_of_nonneg hr).mp hb i
      _ = _ := by simp
  · intro h; have hn : 0 < (n : ℝ) := by
      by_contra! h0
      rw [le_antisymm h0 (Nat.cast_nonneg n), zero_mul] at h; linarith
    refine ⟨fun _ => (n : ℝ)⁻¹, ?_, (pi_norm_le_iff_of_nonneg hr).mpr fun _ => ?_⟩
    · simp [abs_of_pos (inv_pos.mpr hn), hn.ne']
    · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_eq_one_div]
      exact (div_le_iff₀ hn).mpr (by rwa [mul_comm])

end IndependenceRadius
