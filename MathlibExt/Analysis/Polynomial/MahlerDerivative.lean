/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mahler's derivative inequality -/

public noncomputable section
namespace Polynomial
namespace MahlerDerivative
open ComplexConjugate
private abbrev Disk (q : ℂ[X]) := ∀ w ∈ q.roots, ‖w‖ ≤ 1

private lemma critical_disk {q : ℂ[X]} (pos : 0 < q.natDegree) (disk : Disk q) :
    Disk q.derivative := by
  have qn := ne_zero_of_natDegree_gt pos
  have inside : q.rootSet ℂ ⊆ Metric.closedBall 0 1 := by
    intro z hz; rw [mem_rootSet, coe_aeval_eq_eval] at hz
    simpa using disk z ((mem_roots qn).mpr hz.2)
  intro w hw
  have mem : w ∈ q.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]; exact mem_roots'.mp hw
  simpa using convexHull_min inside (convex_closedBall (0 : ℂ) 1)
    (rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp pos) mem)

private lemma measure_disk (q : ℂ[X]) (disk : Disk q) : q.mahlerMeasure = ‖q.leadingCoeff‖ := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have eq : q.roots.map (fun r ↦ max 1 ‖r‖) = q.roots.map (fun _ ↦ (1 : ℝ)) :=
    Multiset.map_congr rfl fun w hw ↦ max_eq_left (disk w hw)
  rw [eq]; simp

private lemma reflect_dist {r z : ℂ} (ho : 1 < ‖r‖) (hz : 1 < ‖z‖) :
    ‖z - r‖ ≤ ‖r‖ * ‖z - (conj r)⁻¹‖ := by
  have rn : conj r ≠ 0 := by simpa using norm_pos_iff.mp (zero_lt_one.trans ho)
  have eq : conj r * (z - (conj r)⁻¹) = conj r * z - 1 := by rw [mul_sub, mul_inv_cancel₀ rn]
  rw [← Complex.norm_conj r, ← norm_mul, eq]
  have diff : ‖conj r * z - 1‖ ^ 2 - ‖z - r‖ ^ 2 = (‖r‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h (w : ℂ) (hw : 1 < ‖w‖) : 0 ≤ ‖w‖ ^ 2 - 1 := by
    nlinarith [(sq_lt_sq₀ zero_le_one (norm_nonneg w)).mpr hw]
  linarith [mul_nonneg (h r ho) (h z hz)]

-- Reflect the exterior roots and choose the scalar so that the new leading coefficient is M(p).
private lemma majorant (p : ℂ[X]) (hp : p ≠ 0) : ∃ q : ℂ[X], q.natDegree = p.natDegree ∧
    ‖q.leadingCoeff‖ = p.mahlerMeasure ∧ Disk q ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖p.eval z‖ ≤ ‖q.eval z‖ := by
  classical
  let u (r : ℂ) := if ‖r‖ ≤ 1 then r else (conj r)⁻¹
  let s := p.roots.map u
  let M := p.mahlerMeasure
  have pos : 0 < M := mahlerMeasure_pos_of_ne_zero hp
  have cn : (M : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let q : ℂ[X] := C (M : ℂ) * (s.map (fun w ↦ X - C w)).prod
  have roots : q.roots = s := by dsimp only [q]; rw [roots_C_mul _ cn, roots_multiset_prod_X_sub_C]
  have mon (v : Multiset ℂ) : ((v.map (fun w ↦ X - C w)).prod : ℂ[X]).Monic := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons w v ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons] using (monic_X_sub_C w).mul ih
  have top : ‖q.leadingCoeff‖ = M := by
    simp only [q, leadingCoeff_mul, leadingCoeff_C,(mon s).leadingCoeff, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pos]
  refine ⟨q, ?_, top, ?_, ?_⟩
  · rw [(IsAlgClosed.splits q).natDegree_eq_card_roots, roots, Multiset.card_map,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  · intro w hw; rw [roots] at hw; obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hw
    dsimp only [u]; split_ifs with h
    · exact h
    · rw [norm_inv, Complex.norm_conj]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  · intro z hz
    have evalnorm (f : ℂ[X]) : ‖f.eval z‖ =
        ‖f.leadingCoeff‖ * (f.roots.map (fun w ↦ ‖z - w‖)).prod := by
      rw [(IsAlgClosed.splits f).eval_eq_prod_roots, norm_mul]
      congr 1; exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)
    rw [evalnorm, evalnorm, top, roots]; change _ ≤ p.mahlerMeasure * ((p.roots.map u).map _).prod
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.map_map, mul_assoc,
      ← Multiset.prod_map_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have step (v : Multiset ℂ) : (v.map (fun w ↦ ‖z - w‖)).prod ≤
        (v.map (fun w ↦ max 1 ‖w‖ * ‖z - u w‖)).prod := by
      induction v using Multiset.induction_on with
      | empty => simp
      | cons w v ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        apply mul_le_mul _ ih (Multiset.prod_nonneg (by simp)) (by positivity)
        by_cases h : ‖w‖ ≤ 1
        · simp [u, h]
        · simpa [u, h, max_eq_right (le_of_not_ge h)] using reflect_dist (lt_of_not_ge h) hz
    exact step _

private lemma boundary_derivative {p q : ℂ[X]} (hd : 0 < p.natDegree)
    (deg : q.natDegree = p.natDegree) (top : ‖q.leadingCoeff‖ = p.mahlerMeasure) (disk : Disk q)
    (outside : ∀ z : ℂ, 1 < ‖z‖ → ‖p.eval z‖ ≤ ‖q.eval z‖) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖p.derivative.eval z‖ ≤ ‖q.derivative.eval z‖ := by
  have qn := ne_zero_of_natDegree_gt (deg ▸ hd : 0 < q.natDegree)
  have exterior (z : ℂ) (hz : 1 < ‖z‖) : ‖p.derivative.eval z‖ ≤ ‖q.derivative.eval z‖ := by
    by_contra! less
    have nz := norm_pos_iff.mp ((norm_nonneg _).trans_lt less)
    let c := -(q.derivative.eval z / p.derivative.eval z)
    have small : ‖c‖ < 1 := by
      rw [show ‖c‖ = _ from norm_neg _, norm_div, div_lt_one (norm_pos_iff.mpr nz)]; exact less
    let f := q + C c * p
    have nc : ∀ v : ℂ, v ≠ 0 → ∀ u : ℂ, ‖u‖ ≤ ‖v‖ → v + c * u ≠ 0 := by
      intro v vn u huv eq; have e := congrArg norm (eq_neg_of_add_eq_zero_left eq)
      rw [norm_neg, norm_mul] at e
      linarith [mul_le_mul_of_nonneg_left huv (norm_nonneg c),
        mul_lt_mul_of_pos_right small (norm_pos_iff.mpr vn)]
    have fc : f.coeff p.natDegree ≠ 0 := by
      rw [show f = _ from rfl, coeff_add, coeff_C_mul, coeff_natDegree, ← deg, coeff_natDegree]
      exact nc _ (leadingCoeff_ne_zero.mpr qn) _ (top ▸ leadingCoeff_le_mahlerMeasure p)
    have fp : 0 < f.natDegree := hd.trans_le (le_natDegree_of_ne_zero fc)
    have fd : Disk f := by
      intro w hw; by_contra! hw'
      have qv : q.eval w ≠ 0 := fun h ↦ hw'.not_ge (disk w ((mem_roots qn).mpr h))
      have v := (isRoot_of_mem_roots hw).eq_zero
      exact nc _ qv _ (outside w hw') (by simpa [f, eval_mul] using v)
    have zero : f.derivative.eval z = 0 := by
      simp only [f, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add,
        eval_mul, eval_C, c, neg_mul, div_mul_cancel₀ _ nz, add_neg_cancel]
    exact hz.not_ge (critical_disk fp fd z ((mem_roots (derivative_ne_zero.mpr fp.ne')).mpr zero))
  have incl : (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
      {z | ‖p.derivative.eval z‖ ≤ ‖q.derivative.eval z‖} := by
    intro z hz; exact exterior z (by simpa using hz)
  have cont := closure_minimal incl
    (isClosed_le p.derivative.continuous.norm q.derivative.continuous.norm)
  rw [closure_compl, interior_closedBall _ one_ne_zero] at cont
  intro z hz; apply cont; simp [hz]

open Real MeasureTheory Set Filter in
private lemma measure_mono {p q : ℂ[X]} (pn : p ≠ 0) (qn : q ≠ 0)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ ‖q.eval z‖) : p.mahlerMeasure ≤ q.mahlerMeasure := by
  rw [mahlerMeasure_def_of_ne_zero pn, mahlerMeasure_def_of_ne_zero qn, exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_ae_restrict (by positivity)
    p.intervalIntegrable_mahlerMeasure q.intervalIntegrable_mahlerMeasure
  have nz : ∀ᵐ x : ℝ ∂volume.restrict (Icc 0 (2 * π)), p.eval (circleMap 0 1 x) ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    apply (Finite.of_sdiff _ (finite_singleton (2 * π))).measure_zero
    apply Finite.of_finite_image (f := circleMap 0 1)
    · apply p.roots.finite_toSet.subset
      rintro _ ⟨x, hx, rfl⟩; apply (mem_roots pn).mpr; by_contra h
      exact hx.1 fun _ ↦ h
    · apply (injOn_circleMap_of_abs_sub_le' (a := 0) (b := 2 * π) one_ne_zero (by simp)).mono
      intro x hx; exact ⟨(not_imp.mp hx.1).1.1, lt_of_le_of_ne (not_imp.mp hx.1).1.2 hx.2⟩
  filter_upwards [nz] with x hx
  exact Real.log_le_log (norm_pos_iff.mpr hx) (bound _ (by simp [norm_circleMap_zero]))

end MahlerDerivative

open MahlerDerivative in
/-- **Mahler's derivative inequality.** For a complex polynomial $p$ of positive degree $d$,
$M(p')\le dM(p)$, where $M$ is the multiplicative Mahler measure.

Source: H. Queffélec and R. Zarouf, *On Bernstein's inequality for polynomials*, Anal. Math. Phys.
9 (2019), no. 3, 1181–1207, [DOI](https://doi.org/10.1007/s13324-019-00294-x), read in
[arXiv:1903.10801v1](https://arxiv.org/pdf/1903.10801v1), §5, Theorem 5.1 (5.1), p. 22, with
(1.1), p. 3, for the Mahler measure. The authors attribute Theorem 5.1 to Mahler [16] (not read).
This is the algebraic polynomial result, not their trigonometric version. -/
theorem mahlerMeasure_derivative_le (p : ℂ[X]) (hd : 0 < p.natDegree) :
    p.derivative.mahlerMeasure ≤ p.natDegree * p.mahlerMeasure := by
  obtain ⟨q, deg, top, disk, cmp⟩ := majorant p (ne_zero_of_natDegree_gt hd)
  have qp : 0 < q.natDegree := deg ▸ hd
  calc
    _ ≤ q.derivative.mahlerMeasure := measure_mono (derivative_ne_zero.mpr hd.ne')
      (derivative_ne_zero.mpr qp.ne') (boundary_derivative hd deg top disk cmp)
    _ = _ := by
      rw [measure_disk _ (critical_disk qp disk), leadingCoeff_derivative, norm_mul, top, deg]
      simp [mul_comm]

open MahlerDerivative in
/-- **Equality in Mahler's derivative bound for disk-rooted polynomials.** If $p$ has positive
degree and all roots in the closed unit disk, then $M(p')=dM(p)$. In particular this includes
$(X-a)^d$ for $|a|\le1$, so the universal coefficient $d$ cannot be lowered.

Source: H. Queffélec and R. Zarouf, *On Bernstein's inequality for polynomials*, Anal. Math. Phys.
9 (2019), no. 3, 1181–1207, [DOI](https://doi.org/10.1007/s13324-019-00294-x), read in
[arXiv:1903.10801v1](https://arxiv.org/pdf/1903.10801v1), §5, proof of Theorem 5.1, step 1,
p. 22, which states this equality when all roots lie in the closed unit disk. -/
theorem mahlerMeasure_derivative_eq_of_roots_in_unitDisk (p : ℂ[X]) (hd : 0 < p.natDegree)
    (disk : ∀ w ∈ p.roots, ‖w‖ ≤ 1) :
    p.derivative.mahlerMeasure = p.natDegree * p.mahlerMeasure := by
  rw [measure_disk p disk, measure_disk _ (critical_disk hd disk),
    leadingCoeff_derivative, norm_mul]
  simp [mul_comm]

end Polynomial
