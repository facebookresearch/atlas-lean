/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ankeny and Rivlin's growth inequality outside the unit circle -/

public noncomputable section
namespace Polynomial
open Real Metric
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
namespace AnkenyRivlin

private lemma at_angle (p : ℂ[X]) (x : AddCircle (2 * π)) :
    p.toAddCircle x = p.eval (x.toCircle : ℂ) := by
  simp [toAddCircle, aeval_continuousMap_apply]

private lemma disk (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖p.eval u‖ ≤ ‖p.toAddCircle‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    p.differentiable.diffContOnCl
  · intro v hv
    have unit : ‖v‖ = 1 := by simpa [frontier_ball _ one_ne_zero] using hv
    let c : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr unit⟩
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne').surjective c
    rw [AddCircle.homeomorphCircle_apply] at hx
    have e : (x.toCircle : ℂ) = v := congrArg (fun z : Circle ↦ (z : ℂ)) hx
    simpa only [at_angle, e] using p.toAddCircle.norm_coe_le_norm x
  · simpa [closure_ball _ one_ne_zero] using hu

-- Compare a root's distance to a point and to its reflection in the unit circle.
private lemma factor {R : ℝ} (hR : 1 ≤ R) {z a : ℂ} (hz : ‖z‖ = 1) (ha : 1 ≤ ‖a‖) :
    ‖(R : ℂ) * z - a‖ ≤ R * ‖z / R - a‖ := by
  have rp : 0 < R := by linarith
  have id : ‖z - (R : ℂ) * a‖ ^ 2 - ‖(R : ℂ) * z - a‖ ^ 2 =
      (R ^ 2 - 1) * (‖a‖ ^ 2 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have e : z - (R : ℂ) * a = (R : ℂ) * (z / R - a) := by
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
  have h : 0 ≤ (R ^ 2 - 1) * (‖a‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [hz, one_pow]; apply mul_nonneg <;> nlinarith
  have le := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp (id ▸ h))
  simpa only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp] using le

private lemma compare (p : ℂ[X]) (free : ∀ v : ℂ, ‖v‖ < 1 → p.eval v ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval (R * z)‖ ≤ R ^ p.natDegree * ‖p.eval (z / R)‖ := by
  have prod (v : ℂ) : ‖p.eval v‖ = ‖p.leadingCoeff‖ * (p.roots.map (fun a ↦ ‖v - a‖)).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    congr 1
    have h := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map (v - ·))
    rw [Multiset.map_map] at h; exact h
  have comp := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun a ↦ ‖(R : ℂ) * z - a‖)
    (fun a ↦ R * ‖z / R - a‖) (fun _ _ ↦ norm_nonneg _) (fun a ha ↦ factor hR hz
      (le_of_not_gt fun h ↦ free a h (isRoot_of_mem_roots ha).eq_zero))
  rw [Multiset.prod_map_mul] at comp
  simp only [Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at comp
  rw [prod, prod, mul_left_comm]; exact mul_le_mul_of_nonneg_left comp (norm_nonneg _)

private lemma shift (p : ℂ[X]) (free : ∀ v : ℂ, ‖v‖ < 1 → p.eval v ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval (R * z)‖ ≤ (R ^ p.natDegree + 1) / 2 * ‖p.toAddCircle‖ := by
  let c := p.eval (z / R)
  let D := R ^ p.natDegree
  have rp : 0 < R := by linarith
  have dp : 0 < D + 1 := by dsimp [D]; positivity
  have cm : ‖c‖ ≤ ‖p.toAddCircle‖ := disk _ (by
    rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp, div_le_one rp]; exact hR)
  obtain ⟨v, hv, rep⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ (‖c‖ : ℂ) * v = c := by
    by_cases zero : c = 0
    · exact ⟨1, norm_one, by simp [zero]⟩
    · have n := (norm_pos_iff.mpr zero).ne'
      exact ⟨c / (‖c‖ : ℂ), by simp [n], by field_simp [n]⟩
  have aux : 2 * ‖p.eval (R * z)‖ / (D + 1) ≤ ‖p.toAddCircle‖ := by
    apply le_of_forall_gt_imp_ge_of_dense; intro s hs
    have sp := (norm_nonneg _).trans_lt hs
    let w : ℂ := (s : ℂ) * v
    have wn : ‖w‖ = s := by simp [w, hv, abs_of_pos sp]
    have diff : ‖c - w‖ = s - ‖c‖ := by
      have e : c - w = ((‖c‖ - s : ℝ) : ℂ) * v := by push_cast; rw [sub_mul, rep]
      rw [e, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]; ring
    have f (y : ℂ) (hy : ‖y‖ < 1) : (p - C w).eval y ≠ 0 := by
      intro h; have e : p.eval y = w := sub_eq_zero.mp (by simpa using h)
      exact hs.not_ge (wn ▸ e ▸ disk p hy.le)
    have a := compare p free hR hz
    have b := compare (p - C w) f hR hz
    simp only [eval_sub, eval_C, natDegree_sub_C] at b
    change ‖p.eval _‖ ≤ D * ‖c‖ at a
    change ‖p.eval _ - w‖ ≤ D * ‖c - w‖ at b
    rw [diff] at b
    have tri := norm_add_le (p.eval ((R : ℂ) * z) - w) w
    rw [sub_add_cancel, wn] at tri
    apply (div_le_iff₀ dp).mpr; linarith
  have h := (div_le_iff₀ dp).mp aux; dsimp [D] at h; linarith

end AnkenyRivlin

open AnkenyRivlin in
/-- **Ankeny–Rivlin growth bound.** Let $p$ be a complex polynomial of degree $d$ with no zeros
in the open unit disk. For $R\ge1$, its maximum modulus on the circle of radius $R$ is at most
$(R^d+1)/2$ times its maximum modulus on the unit circle. Zeros on the unit circle are allowed.

Source: E. R. Nwaeze, *A note on a result due to Ankeny and Rivlin*,
[arXiv:1610.08159v1](https://arxiv.org/pdf/1610.08159v1), §1, notation p. 1 and Theorem 1.2,
(1.2), p. 2, attributed there to N. C. Ankeny and T. J. Rivlin [1] (not read). -/
theorem ankeny_rivlin (p : ℂ[X]) (free : ∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    ‖(p.comp (C (R : ℂ) * X)).toAddCircle‖ ≤ (R ^ p.natDegree + 1) / 2 * ‖p.toAddCircle‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
  simpa [at_angle, eval_comp] using shift p free hR (Circle.norm_coe x.toCircle)

open AnkenyRivlin in
/-- **Sharpness of the Ankeny–Rivlin bound.** For $p(z)=z^d+1$ and $d\ge1$, there are no
zeros in the open unit disk. Its maximum moduli on the circles of radii $1$ and $R\ge1$ are $2$
and $R^d+1$, respectively.

Source: E. R. Nwaeze, *A note on a result due to Ankeny and Rivlin*,
[arXiv:1610.08159v1](https://arxiv.org/pdf/1610.08159v1), §1, Theorem 1.2, (1.2), p. 2:
the stated extremizers are $(\alpha+\beta z^d)/2$ with $|\alpha|=|\beta|=1$. Here
$\alpha=\beta=1$ and the polynomial is scaled by two. -/
theorem ankeny_rivlin_sharp (d : ℕ) (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R) :
    let p : ℂ[X] := X ^ d + 1
    (∀ z : ℂ, ‖z‖ < 1 → p.eval z ≠ 0) ∧ ‖p.toAddCircle‖ = 2 ∧
      ‖(p.comp (C (R : ℂ) * X)).toAddCircle‖ = R ^ d + 1 := by
  let p : ℂ[X] := X ^ d + 1
  have formula (r : ℝ) (hr : 0 ≤ r) : ‖(p.comp (C (r : ℂ) * X)).toAddCircle‖ = r ^ d + 1 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
      simp only [at_angle, eval_comp, eval_mul, eval_C, eval_X, p, eval_add, eval_pow, eval_one]
      have h := norm_add_le (((r : ℂ) * (x.toCircle : ℂ)) ^ d) 1
      simpa [norm_pow, norm_mul, abs_of_nonneg hr] using h
    · have h := (p.comp (C (r : ℂ) * X)).toAddCircle.norm_coe_le_norm (0 : AddCircle (2 * π))
      simp only [at_angle, p, eval_comp, eval_mul, eval_C, eval_X, eval_add, eval_pow, eval_one,
        AddCircle.toCircle_zero, Circle.coe_one, mul_one] at h
      rwa [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  refine ⟨?_, ?_, formula R (by linarith)⟩
  · intro z hz h; have e : z ^ d = -1 := eq_neg_of_add_eq_zero_left (by simpa [p] using h)
    have r : ‖z‖ ^ d = 1 := by simpa only [norm_pow, norm_neg, norm_one] using congrArg norm e
    exact (pow_lt_one₀ (norm_nonneg z) hz hd.ne').ne r
  · change ‖p.toAddCircle‖ = 2
    simpa only [Complex.ofReal_one, C_1, one_mul, comp_X, one_pow, one_add_one_eq_two] using
      formula 1 zero_le_one

end Polynomial
