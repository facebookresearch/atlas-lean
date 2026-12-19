/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nearest symmetric matrix with spectrum in a finite interval

The skew part contributes a fixed squared Frobenius error. In an orthonormal eigenbasis
of the symmetric part, the remaining minimization reduces to scalar interval projections.
-/

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix.SpectralInterval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type*) := Matrix ι ι ℝ

private noncomputable abbrev sym (X : M ι) := (1 / 2 : ℝ) • (X + Xᵀ)

private noncomputable abbrev skew (X : M ι) := (1 / 2 : ℝ) • (X - Xᵀ)

private abbrev good (a b : ℝ) (H : M ι) :=
  H.IsSymm ∧ (H - a • 1).PosSemidef ∧ (b • 1 - H).PosSemidef

private abbrev F (U : unitaryGroup ι ℝ) := Unitary.conjStarAlgAut ℝ (M ι) U

private lemma ns (X : M ι) : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

private lemma nt (X : M ι) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [ns]; simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]; exact sum_comm

private lemma ftrace (U : unitaryGroup ι ℝ) (A : M ι) : (F U A).trace = A.trace := by
  rw [F, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

private lemma isom (U : unitaryGroup ι ℝ) (A : M ι) : ‖F U A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [nt, nt]; change (star (F U A) * F U A).trace = (star A * A).trace
  rw [← map_star, ← map_mul, ftrace]

private lemma fgood (U : unitaryGroup ι ℝ) {a b : ℝ} {A : M ι} (h : good a b A) :
    good a b (F U A) := by
  have starA : star A = A := isHermitian_iff_isSymm.mpr h.1
  have symF : (F U A).IsHermitian := by change star (F U A) = _; rw [← map_star, starA]
  have ps (B : M ι) (hb : B.PosSemidef) : (F U B).PosSemidef := hb.mul_mul_conjTranspose_same _
  refine ⟨symF.isSymm, ?_, ?_⟩
  · simpa only [map_sub, map_smul, map_one] using ps _ h.2.1
  · simpa only [map_sub, map_smul, map_one] using ps _ h.2.2

private lemma split_dist (X H : M ι) (hh : H.IsSymm) :
    ‖X - H‖ ^ 2 = ‖skew X‖ ^ 2 + ‖sym X - H‖ ^ 2 := by
  simp only [ns, ← sum_add_distrib]
  let f := fun i j ↦ (X i j - H i j) ^ 2
  let g := fun i j ↦ ((X i j - X j i) / 2) ^ 2 + ((X i j + X j i) / 2 - H i j) ^ 2
  have eq (i j) : f i j + f j i = g i j + g j i := by dsimp [f, g]; rw [hh.apply j i]; ring
  -- Pair every summand with its transpose to cancel the skew cross term.
  have double (v : ι → ι → ℝ) : (∑ i, ∑ j, (v i j + v j i)) = 2 * ∑ i, ∑ j, v i j := by
    simp only [sum_add_distrib]; rw [sum_comm (f := fun i j ↦ v j i)]; ring
  have e := congrArg (fun v : ι → ι → ℝ ↦ ∑ i, ∑ j, v i j)
    (_root_.funext fun i ↦ _root_.funext (eq i))
  change (∑ i, ∑ j, (f i j + f j i)) = (∑ i, ∑ j, (g i j + g j i)) at e; rw [double, double] at e
  have r : (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) := by linarith
  calc _ = ∑ i, ∑ j, g i j := r
       _ = _ := by
         apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
         dsimp [g, skew, sym]; ring

private abbrev clip (a b t : ℝ) := max a (min b t)

private lemma scalar {a b t u : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    (t - clip a b t) ^ 2 + (u - clip a b t) ^ 2 ≤ (t - u) ^ 2 := by
  dsimp only [clip]; rcases le_total t a with h | h
  · rw [min_eq_right (h.trans (ha.trans hb)), max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
  · rcases le_total t b with ht | ht
    · rw [min_eq_right ht, max_eq_right h]; nlinarith [sq_nonneg (t - u)]
    · rw [min_eq_left ht, max_eq_right (ha.trans hb)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb)]

omit [Fintype ι] in
private lemma diagGood (a b : ℝ) (ab : a ≤ b) (d : ι → ℝ) : good a b (diagonal (clip a b ∘ d)) := by
  refine ⟨isSymm_diagonal _, ?_, ?_⟩
  · rw [smul_one_eq_diagonal, diagonal_sub]; apply PosSemidef.diagonal; intro i
    exact sub_nonneg.mpr (le_max_left ..)
  · rw [smul_one_eq_diagonal, diagonal_sub]; apply PosSemidef.diagonal; intro i
    exact sub_nonneg.mpr (max_le ab (min_le_left ..))

omit [Fintype ι] in
private lemma diagBounds {a b : ℝ} {H : M ι} (h : good a b H) (i) : a ≤ H i i ∧ H i i ≤ b := by
  have l := h.2.1.diag_nonneg (i := i); have u := h.2.2.diag_nonneg (i := i)
  simpa using And.intro l u

private lemma diagFit (a b : ℝ) (d : ι → ℝ) (H : M ι) (h : good a b H) :
    let P := diagonal (clip a b ∘ d)
    ‖diagonal d - P‖ ^ 2 + ‖H - P‖ ^ 2 ≤ ‖diagonal d - H‖ ^ 2 := by
  dsimp only; simp only [ns, ← sum_add_distrib]
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  -- Off the diagonal the two squared differences coincide.
  by_cases eq : i = j
  · subst j; simpa using scalar (t := d i) (diagBounds h i).1 (diagBounds h i).2
  · simp [diagonal_apply_ne _ eq]

private lemma diagDist (a b : ℝ) (d : ι → ℝ) :
    ‖diagonal d - diagonal (clip a b ∘ d)‖ ^ 2 = ∑ i, (d i - clip a b (d i)) ^ 2 := by
  rw [ns]; apply sum_congr rfl; intro i _; rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [diagonal_apply_ne _ h.symm]
  · simp

private lemma fit_in_basis (X : M ι) (a b : ℝ) (ab : a ≤ b) (U : unitaryGroup ι ℝ) (d : ι → ℝ)
    (eq : sym X = F U (diagonal d)) :
    let P := F U (diagonal (clip a b ∘ d))
    good a b P ∧ (∀ H, good a b H → ‖X - P‖ ^ 2 + ‖H - P‖ ^ 2 ≤ ‖X - H‖ ^ 2) ∧
      ‖X - P‖ ^ 2 = ‖skew X‖ ^ 2 + ∑ i, (d i - clip a b (d i)) ^ 2 := by
  let c := clip a b ∘ d; let P := F U (diagonal c)
  have pgood : good a b P := fgood U (diagGood a b ab d)
  have diff (A B : M ι) : ‖F U A - F U B‖ ^ 2 = ‖A - B‖ ^ 2 := by rw [← map_sub, isom]
  have val : ‖sym X - P‖ ^ 2 = ‖diagonal d - diagonal c‖ ^ 2 := by rw [eq]; exact diff ..
  refine ⟨pgood, ?_, ?_⟩
  · intro H hH
    let B := (F U).symm H
    have hb : good a b B := by
      simpa only [B, F, Unitary.conjStarAlgAut_symm] using fgood (star U) hH
    have bh : F U B = H := (F U).apply_symm_apply _
    have dist := diagFit a b d B hb
    change ‖diagonal d - diagonal c‖ ^ 2 + ‖B - diagonal c‖ ^ 2 ≤ ‖diagonal d - B‖ ^ 2 at dist
    change ‖X - P‖ ^ 2 + ‖H - P‖ ^ 2 ≤ ‖X - H‖ ^ 2
    rw [split_dist X P pgood.1, split_dist X H hH.1, val, eq, ← bh]
    change _ + ‖F U B - F U (diagonal c)‖ ^ 2 ≤ _ + ‖F U (diagonal d) - F U B‖ ^ 2
    rw [diff, diff]; linarith only [dist]
  · change ‖X - P‖ ^ 2 = _; rw [split_dist X P pgood.1, val, diagDist]

private lemma uniqueness {X P H : M ι} (h : ‖X - P‖ ^ 2 + ‖H - P‖ ^ 2 ≤ ‖X - H‖ ^ 2) :
    ‖X - P‖ ≤ ‖X - H‖ ∧ (‖X - H‖ = ‖X - P‖ ↔ H = P) := by
  constructor
  · nlinarith [sq_nonneg ‖H - P‖, norm_nonneg (X - P), norm_nonneg (X - H)]
  · constructor
    · intro eq; have z : ‖H - P‖ = 0 := by rw [eq] at h; nlinarith [sq_nonneg ‖H - P‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp z)
    · rintro rfl; rfl

private lemma clip_dist (a b t : ℝ) (ab : a ≤ b) :
    (t - clip a b t) ^ 2 = (Metric.infDist t (Set.Icc a b)) ^ 2 := by
  have mem : clip a b t ∈ Set.Icc a b := ⟨le_max_left .., max_le ab (min_le_left ..)⟩
  have eq : Metric.infDist t (Set.Icc a b) = |t - clip a b t| := by
    apply le_antisymm
      (by simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := t) mem)
    apply (Metric.le_infDist ⟨_, mem⟩).mpr
    intro u hu; rw [Real.dist_eq]
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]; linarith [scalar (t := t) hu.1 hu.2, sq_nonneg (u - clip a b t)]
  rw [eq, sq_abs]

/-- **Clip the symmetric part to find the unique nearest matrix in a spectral interval.**

Let $X$ be a real square matrix and $a\le b$ finite real numbers. Among all symmetric
$H$ with $aI\preceq H\preceq bI$, there is a unique $P$ minimizing the Frobenius
distance to $X$. Write $S=(X+X^\top)/2$, $K=(X-X^\top)/2$. For **any** orthogonal
diagonalization $S=U\operatorname{diag}(d_i)U^\top$, the minimizer and squared distance are

$$P=U\operatorname{diag}(\max(a,\min(b,d_i)))U^\top,$$

$$\|X-P\|_F^2=\|K\|_F^2+\sum_i\operatorname{dist}(d_i,[a,b])^2.$$

In particular no ordering of the eigenvalues or choice within a repeated eigenspace changes
$P$. For $a=b$, every clipped eigenvalue equals $a$.

Source: N. Gillis, M. Karow and P. Sharma, *Approximating the nearest stable discrete-time
system*, Linear Algebra and its Applications 573 (2019), 37–53,
[DOI](https://doi.org/10.1016/j.laa.2019.03.014), read in
[arXiv:1802.08033v3](https://arxiv.org/pdf/1802.08033v3#page=6), §3.1, Proposition 1,
p. 6, proof and (3.1), p. 7, specialized to finite endpoints. The authors describe the
nonsymmetric result as extending P.-A. Absil and J. Malick [1, Lemma 10] (as attributed,
not read). The minimum value above is obtained from (3.1) at its stated minimizer. -/
public theorem exists_unique_nearest_clipped (X : Matrix ι ι ℝ) (a b : ℝ) (ab : a ≤ b) :
    let S := (1 / 2 : ℝ) • (X + Xᵀ)
    let K := (1 / 2 : ℝ) • (X - Xᵀ)
    let feasible := fun H : Matrix ι ι ℝ ↦
      H.IsSymm ∧ (H - a • 1).PosSemidef ∧ (b • 1 - H).PosSemidef
    ∃ P : Matrix ι ι ℝ, feasible P ∧
      (∀ H, feasible H → ‖X - P‖ ≤ ‖X - H‖ ∧ (‖X - H‖ = ‖X - P‖ ↔ H = P)) ∧
      ∀ (U : orthogonalGroup ι ℝ) (d : ι → ℝ), S = (U : Matrix ι ι ℝ) * diagonal d * (U : _)ᵀ →
        P = (U : Matrix ι ι ℝ) * diagonal (fun i ↦ max a (min b (d i))) * (U : _)ᵀ ∧
        ‖X - P‖ ^ 2 = ‖K‖ ^ 2 + ∑ i, (Metric.infDist (d i) (Set.Icc a b)) ^ 2 := by
  dsimp only
  have hh : (sym X).IsHermitian := isHermitian_iff_isSymm.mpr (by ext i j; dsimp [sym]; ring)
  let V := hh.eigenvectorUnitary; let l := hh.eigenvalues
  have eq : sym X = F V (diagonal l) := hh.spectral_theorem
  obtain ⟨hp, opt, _⟩ := fit_in_basis X a b ab V l eq
  let P := F V (diagonal (clip a b ∘ l))
  refine ⟨P, hp, fun H hH ↦ uniqueness (opt H hH), ?_⟩
  intro U d he
  obtain ⟨hz, best, dst⟩ := fit_in_basis X a b ab U d he
  let Z := F U (diagonal (clip a b ∘ d))
  have same : Z = P := (uniqueness (opt Z hz)).2.mp
    (le_antisymm (uniqueness (best P hp)).1 (uniqueness (opt Z hz)).1)
  refine ⟨same.symm, ?_⟩
  have v : ‖X - P‖ ^ 2 = ‖skew X‖ ^ 2 + ∑ i, (d i - clip a b (d i)) ^ 2 := same ▸ dst
  simpa only [clip_dist a b _ ab] using v

end Matrix.SpectralInterval
