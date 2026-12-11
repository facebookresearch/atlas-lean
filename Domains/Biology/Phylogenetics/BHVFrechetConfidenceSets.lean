/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import MathlibExt.Probability.Statistics.GaussianWaldCoverage
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Distributions.SnedecorF
import Mathlib.Tactic

/-!
# A covariance mismatch in five-leaf tree space

The two orthants used here have cherries 12 and 34, or 13 and 24. They have no compatible
cross-pair. There are three atoms. The rare, long tree in the first orthant makes the covariance
very anisotropic; the adjustment for the estimated base changes its second marginal considerably.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set Filter Topology
open scoped Matrix
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

namespace BHVFrechetConfidence

private abbrev Clade := Finset (Fin 5)
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def edge (opposite : Bool) : Fin 2 → Clade :=
  if opposite then ![{1, 3}, {2, 4}] else ![{1, 2}, {3, 4}]

private theorem edge_ne (s : Bool) : edge s 0 ≠ edge s 1 := by cases s <;> decide

private theorem thick_edge (s : Bool) (i : Fin 2) : IsThick 4 (edge s i) := by
  cases s <;> fin_cases i <;> unfold IsThick <;> decide

private theorem compat_edge (s : Bool) (i j : Fin 2) : Compatible (edge s i) (edge s j) := by
  cases s <;> fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

private theorem incompat_edge (i j : Fin 2) : ¬ Compatible (edge false i) (edge true j) := by
  fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

private def onOrthant (s : Bool) (x y : ℝ≥0) : TreeSpace 4 := by
  let f : Clade → ℝ := fun C => if C = edge s 0 then x.val else if C = edge s 1 then y.val else 0
  have supp (C : Clade) (h : 0 < f C) : ∃ i, C = edge s i := by
    by_cases h₀ : C = edge s 0
    · exact ⟨0, h₀⟩
    by_cases h₁ : C = edge s 1
    · exact ⟨1, h₁⟩
    simp [f, h₀, h₁] at h
  refine ⟨f, fun C => ?_, fun C h => ?_, fun C D hC hD => ?_⟩
  · dsimp [f]; split_ifs <;> positivity
  · obtain ⟨i, rfl⟩ := supp C h
    exact thick_edge s i
  · obtain ⟨i, rfl⟩ := supp C hC
    obtain ⟨j, rfl⟩ := supp D hD
    exact compat_edge s i j

/-- The five-leaf base tree has length one on splits `12` and `34`, and zero elsewhere.
Sources: example derived here in Billera, Holmes and Vogtmann (2001), §3.2, split coordinates. -/
def baseTree : TreeSpace 4 := onOrthant false 1 1

/-- Three trees: lengths `(1000/499,1999/499)` and `(1000,1)` on cherries `12,34`, and
`(2,2)` on cherries `13,24`.
Inputs: `k` numbers the atoms starting at zero.
Sources: example derived here in Billera, Holmes and Vogtmann (2001), §3.2, split coordinates. -/
noncomputable def tree (k : Fin 3) : TreeSpace 4 :=
  ![onOrthant false (1000 / 499) (1999 / 499), onOrthant false 1000 1, onOrthant true 2 2] k

/-- The three trees have probabilities `499/1000`, `1/1000`, and `1/2`, in that order.
Inputs: `k` numbers the atoms starting at zero.
Sources: example derived here for Willis, arXiv:1607.08288v2, §4, (4). -/
noncomputable def mass (k : Fin 3) : ℝ := ![499 / 1000, 1 / 1000, 1 / 2] k

/-- The three atom weights are strictly positive and sum to one.
Sources: direct calculation from the three-point distribution defined here. -/
theorem probability_weights : (∀ k, 0 < mass k) ∧ ∑ k, mass k = 1 := by
  constructor
  · intro k; fin_cases k <;> norm_num [mass]
  · norm_num [mass, Fin.sum_univ_succ]

/-- The two positive splits of the base tree form a maximal compatible family of thick splits:
any thick split compatible with both is already present.
Sources: Billera, Holmes and Vogtmann (2001), §3.2; the explicit five-leaf case is derived here. -/
theorem baseTree_in_open_maximal_orthant :
    (∀ C, 0 < baseTree.val C ↔ C = {1, 2} ∨ C = {3, 4}) ∧
    (∀ C : Clade, IsThick 4 C → Compatible C {1, 2} → Compatible C {3, 4} →
      C = {1, 2} ∨ C = {3, 4}) := by
  constructor
  · intro C
    change (0 : ℝ) < (if C = {1,2} then 1 else if C = {3,4} then 1 else 0) ↔ _
    split_ifs <;> simp_all
  · unfold IsThick Compatible
    decide

private def plane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
private def coords (s : Bool) (T : TreeSpace 4) : Plane := WithLp.toLp 2 (fun i => T.val (edge s i))

/-- Modified log coordinates for the three atoms seen from a positive base `x` in orthant
`12,34`: keep a same-orthant atom's coordinates; for the other atom use `−‖t‖ x/‖x‖`.
Inputs: `x` is a real coordinate pair and `k` is the atom index. At zero this formula uses
Lean's zero inverse; its log-map interpretation is only for positive bases.
Sources: Barden, Le and Owen, arXiv:1409.7602, Theorem 1 and equation (9), one-block case. -/
noncomputable def projected (x : Plane) (k : Fin 3) : Plane :=
  if k = 2 then (-‖coords true (tree k)‖ / ‖x‖) • x else coords false (tree k)

private lemma norm_diag (c : ℝ) (hc : 0 ≤ c) : ‖plane c c‖ = c * √2 := by
  have h := EuclideanSpace.real_norm_sq_eq (plane c c)
  simp only [Fin.sum_univ_two] at h
  change ‖plane c c‖ ^ 2 = c ^ 2 + c ^ 2 at h
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [norm_nonneg (plane c c), Real.sqrt_nonneg 2,
    mul_nonneg hc (Real.sqrt_nonneg 2), show (c * √2)^2 = c^2 * 2 by rw [mul_pow, hs]]

private lemma projected_base (k : Fin 3) : projected (plane 1 1) k =
    ![plane (1000 / 499) (1999 / 499), plane 1000 1, plane (-2) (-2)] k := by
  fin_cases k
  · ext i; fin_cases i <;> norm_num [plane, projected, coords, tree, onOrthant, edge]
  · ext i; fin_cases i <;> norm_num [plane, projected, coords, tree, onOrthant, edge]
  · have he : coords true (tree 2) = plane 2 2 := by
      ext i; fin_cases i <;> norm_num [plane, coords, tree, onOrthant, edge]
    simp [projected, he, norm_diag (1 : ℝ) (by norm_num), norm_diag (2 : ℝ) (by norm_num),
      show (√(2 : ℝ)) ≠ 0 by positivity]
    <;> ext i <;> fin_cases i <;> norm_num [plane]

/-- The population average of the three modified log images at `(1,1)` equals the base.
Inputs: `j` selects either coordinate.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 3, (10); the identity for this law
is computed here. -/
theorem projected_mean (j : Fin 2) : ∑ k, mass k * projected (plane 1 1) k j = 1 := by
  simp_rw [projected_base]
  fin_cases j <;> norm_num [mass, Fin.sum_univ_succ, plane]

/-- The covariance of the three log images is the mass-weighted sum of their centered outer
products, with center `(1,1)`.
Sources: Barden, Le and Owen, arXiv:1409.7602, Theorem 2, definition of `V`. -/
noncomputable def logCov : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ∑ k, mass k * (projected (plane 1 1) k i - 1) * (projected (plane 1 1) k j - 1)

/-- The exact covariance has entries `500499/499`, `2997/499`, and `8991/998`.
Sources: direct evaluation of the finite sum in Barden, Le and Owen, arXiv:1409.7602, Theorem 2. -/
theorem logCov_eq : logCov = !![500499 / 499, 2997 / 499; 2997 / 499, 8991 / 998] := by
  ext i j
  simp only [logCov, projected_base]
  fin_cases i <;> fin_cases j <;> norm_num [mass, plane, Fin.sum_univ_succ]

/-- The log-map covariance is nonsingular, with determinant `8982009/998`.
Sources: direct calculation for the three atoms from Barden, Le and Owen, arXiv:1409.7602,
Theorem 2, definition of `V`. -/
theorem logCov_det : logCov.det = 8982009 / 998 := by
  rw [logCov_eq, det_fin_two_of]; norm_num

private lemma logCov_psd : logCov.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [logCov_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro z
    rw [logCov_eq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 + 2 / 3 * z 0)]

/-- The adjustment acts as the identity along `(1,1)` and as multiplication by `1/2`
perpendicular to it: `A=(I+uuᵀ)/2` for `u=(1,1)/√2`.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 4 and Theorem 2, (13), specialized here. -/
def adjustment : Matrix (Fin 2) (Fin 2) ℝ := !![3/4, 1/4; 1/4, 3/4]

/-- The transformed covariance is the congruence `Aᵀ V A`.
Sources: Barden, Le and Owen, arXiv:1409.7602, Theorem 2, (13). -/
noncomputable def transformedCov : Matrix (Fin 2) (Fin 2) ℝ :=
  adjustment.transpose * logCov * adjustment

private lemma transformed_psd : transformedCov.PosSemidef := by
  simpa [transformedCov, Matrix.conjTranspose] using logCov_psd.conjTranspose_mul_mul_same adjustment

/-- The second marginal variance is inflated by the exact factor `373/48`.
Sources: derived here from the covariance transformation in Barden, Le and Owen,
arXiv:1409.7602, Theorem 2, (13). -/
theorem second_variance_ratio : transformedCov 1 1 = 373 / 48 * logCov 1 1 := by
  norm_num [transformedCov, adjustment, logCov_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The adjusted and unadjusted covariance matrices are different.
Sources: derived here from the covariance transformation in Barden, Le and Owen,
arXiv:1409.7602, Theorem 2, (13). -/
theorem covariance_mismatch : transformedCov ≠ logCov := by
  intro heq
  have h := second_variance_ratio
  rw [heq, logCov_eq] at h
  norm_num at h

/-- Under the Gaussian with covariance `Aᵀ V A`, the unadjusted open Wald ellipsoid for `V`
at the 95% two-degree chi-square cutoff has probability strictly less than `63/100`.
Sources: Willis, arXiv:1607.08288v2, §4, (4), for the pivot; Barden, Le and Owen,
arXiv:1409.7602, Theorem 2, for the Gaussian. The strict inequality is derived here. -/
theorem gaussian_undercoverage :
    (multivariateGaussian (0 : Plane) transformedCov).real
      {z | GaussianWald.statistic logCov z < chiSquareCriticalValue 2 (5 / 100)} < 63 / 100 := by
  let v := transformedCov 1 1
  have hv : 0 < v := by dsimp [v]; rw [second_variance_ratio, logCov_eq]; norm_num
  let σ := √v
  have hσ : σ ^ 2 = v := Real.sq_sqrt hv.le
  have hσp : 0 < σ := Real.sqrt_pos.2 hv
  have hY : HasLaw (fun z : Plane => z 1 / σ) (gaussianReal 0 1)
      (multivariateGaussian (0 : Plane) transformedCov) := by
    have he := (measurePreserving_eval_multivariateGaussian (μ := (0 : Plane))
      (i := (1 : Fin 2)) transformed_psd).hasLaw
    have hS : HasLaw (fun x : ℝ => x / σ) (gaussianReal 0 1) (gaussianReal 0 v.toNNReal) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_div_const, zero_div]
      congr 1
      apply NNReal.eq
      simp [hσ, Real.toNNReal_of_nonneg hv.le, hv.ne']
    exact hS.fun_comp he
  have h := GaussianWald.coverage_le_interval (Q := fun z : Plane => GaussianWald.statistic logCov z)
    hY (k := 373 / 48) (r := 22 / 25) (c := chiSquareCriticalValue 2 (5 / 100))
    (by norm_num) (by norm_num) (by linarith [chiSquareCriticalValue_two_five_percent.2]) (by
      intro z
      rw [logCov_eq]
      have hh := GaussianWald.snd_sq_div_le (a := 500499 / 499) (b := 2997 / 499)
        (d := 8991 / 998) (by norm_num) (by norm_num) (fun i => z i)
      apply le_trans _ hh
      rw [div_pow, hσ]
      dsimp [v]
      rw [second_variance_ratio, logCov_eq]
      norm_num <;> ring_nf)
  refine h.trans_lt ((GaussianWald.std_normal_interval_upper (r := 22 / 25)
    (by norm_num)).trans_lt ?_)
  rw [div_lt_iff₀ (by positivity)]
  have hπ : (2.5 : ℝ) < √(2 * π) := (Real.lt_sqrt (by norm_num)).2 (by linarith [pi_gt_d2])
  linarith

end BHVFrechetConfidence
