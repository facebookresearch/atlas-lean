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
public import MathlibExt.Probability.Statistics.MultivariateCLTCovarianceMatrix
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# A covariance mismatch in five-leaf tree space

The two orthants used here have cherries 12 and 34, or 13 and 24. They have no compatible
cross-pair. There are three atoms. The rare, long tree in the first orthant makes the covariance
very anisotropic; the adjustment for the estimated base changes its second marginal considerably.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set Filter Topology
open scoped Matrix NNReal Matrix.Norms.Elementwise
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted

namespace BHVFrechetConfidence

local notation "Clade" => Finset (Fin 5)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The two internal splits of the original (false) or opposite (true) orthant.
Inputs: the Boolean selects the orthant and the binary index selects its first or second split.
Sources: Billera, Holmes and Vogtmann (2001), §3.2; the labels are chosen here. -/
def edge (opposite : Bool) : Fin 2 → Clade :=
  if opposite then ![{1, 3}, {2, 4}] else ![{1, 2}, {3, 4}]

private theorem edge_ne (s : Bool) : edge s 0 ≠ edge s 1 := by cases s <;> decide

private theorem incompat_edge (i j : Fin 2) : ¬ Compatible (edge false i) (edge true j) := by
  fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

/-- A tree with two specified nonnegative edge lengths, zero on all other splits.
Inputs: the Boolean selects the orthant; the two nonnegative reals are its internal lengths.
Sources: Billera, Holmes and Vogtmann (2001), §3.2. -/
noncomputable def onOrthant (s : Bool) (x y : ℝ≥0) : TreeSpace 4 := by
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
    cases s <;> fin_cases i <;> unfold IsThick <;> decide
  · obtain ⟨i, rfl⟩ := supp C hC
    obtain ⟨j, rfl⟩ := supp D hD
    cases s <;> fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

private lemma onOrthant_eval (s : Bool) (x y : ℝ≥0) (C : Clade) :
    (onOrthant s x y).val C = if C = edge s 0 then x.val else if C = edge s 1 then y.val else 0 :=
  rfl

/-- The five-leaf base tree has length one on splits `12` and `34`, and zero elsewhere.
Sources: example derived here in Billera, Holmes and Vogtmann (2001), §3.2, split coordinates. -/
noncomputable def baseTree : TreeSpace 4 := onOrthant false 1 1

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

local notation "plane" => (fun x y : ℝ => (WithLp.toLp 2 ![x, y] : Plane))
/-- The coordinates of a tree on the selected two splits, without changing the tree.
Inputs: the Boolean selects the orthant and `T` is an arbitrary five-leaf tree.
Sources: Billera, Holmes and Vogtmann (2001), §3.2, orthant coordinates. -/
noncomputable def coords (s : Bool) (T : TreeSpace 4) : Plane :=
  WithLp.toLp 2 (fun i => T.val (edge s i))

private lemma coords_chart (b s : Bool) (x y : ℝ≥0) :
    coords b (onOrthant s x y) = if b = s then plane x y else 0 := by
  by_cases h : b = s
  · subst b
    simp only [↓reduceIte]
    ext i; fin_cases i
    · change (onOrthant s x y).val (edge s 0) = x.val
      simp [onOrthant_eval]
    · change (onOrthant s x y).val (edge s 1) = y.val
      simp [onOrthant_eval, (edge_ne s).symm]
  · have hn : ∀ i j, edge b i ≠ edge s j := by
      cases b <;> cases s <;> first | contradiction | decide
    simp only [h, ↓reduceIte]
    ext i
    change (onOrthant s x y).val (edge b i) = 0
    simp [onOrthant_eval, hn]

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
  · simp [projected, tree, coords_chart]
  · simp [projected, tree, coords_chart]
  · have hc : -(2 * √(2:ℝ)) / √2 = -2 := by field_simp
    ext i; fin_cases i <;> simp [projected, tree, coords_chart, norm_diag 1 (by norm_num),
      norm_diag 2 (by norm_num), hc]

/-- The population average of the three modified log images at `(1,1)` equals the base.
Inputs: `j` selects either coordinate.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 3, (10); the identity for this law
is computed here. -/
theorem projected_mean (j : Fin 2) : ∑ k, mass k * projected (plane 1 1) k j = 1 := by
  simp_rw [projected_base]
  fin_cases j <;> norm_num [mass, Fin.sum_univ_succ]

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
  fin_cases i <;> fin_cases j <;> norm_num [mass, Fin.sum_univ_succ]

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
noncomputable def adjustment : Matrix (Fin 2) (Fin 2) ℝ := !![3/4, 1/4; 1/4, 3/4]

/-- The transformed covariance is the congruence `Aᵀ V A`.
Sources: Barden, Le and Owen, arXiv:1409.7602, Theorem 2, (13). -/
noncomputable def transformedCov : Matrix (Fin 2) (Fin 2) ℝ :=
  adjustment.transpose * logCov * adjustment

private lemma transformed_psd : transformedCov.PosSemidef := by
  have he : adjustment.conjTranspose = adjustment.transpose := by ext i j; rfl
  simpa only [transformedCov, he] using logCov_psd.conjTranspose_mul_mul_same adjustment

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
  have h := GaussianWald.coverage_le_interval
    (Q := fun z : Plane => GaussianWald.statistic logCov z)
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
      norm_num; ring_nf; exact le_rfl)
  refine h.trans_lt ((GaussianWald.std_normal_interval_upper (r := 22 / 25)
    (by norm_num)).trans_lt ?_)
  rw [div_lt_iff₀ (by positivity)]
  have hπ : (2.5 : ℝ) < √(2 * π) := (Real.lt_sqrt (by norm_num)).2 (by linarith [pi_gt_d2])
  linarith


private def starTree : TreeSpace 4 := ⟨0, by simp, by simp, by simp⟩

private lemma same_star (T : TreeSpace 4) : SameOrthant T starTree := by
  intro C D hC hD
  exact T.property.2.2 C D (hC.resolve_right (by simp [starTree]))
    (hD.resolve_right (by simp [starTree]))

private lemma same_symm {T U : TreeSpace 4} (h : SameOrthant T U) : SameOrthant U T :=
  fun C D hC hD => h C D hC.symm hD.symm

private lemma same_chart (s : Bool) (x y a b : ℝ≥0) :
    SameOrthant (onOrthant s x y) (onOrthant s a b) := by
  have supp (C : Clade) {u v : ℝ≥0} (h : 0 < (onOrthant s u v).val C) : ∃ i, C = edge s i := by
    rw [onOrthant_eval] at h
    split_ifs at h with h₀ h₁
    · exact ⟨0, h₀⟩
    · exact ⟨1, h₁⟩
    · exact (lt_irrefl _ h).elim
  intro C D hC hD
  obtain ⟨i, rfl⟩ := hC.elim (supp C) (supp C)
  obtain ⟨j, rfl⟩ := hD.elim (supp D) (supp D)
  cases s <;> fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

private lemma segment_chart (s : Bool) (x y a b : ℝ≥0) :
    segmentLength (onOrthant s x y) (onOrthant s a b) =
      dist (plane x y) (plane a b) := by
  rw [segmentLength, dist_eq_norm, EuclideanSpace.norm_eq]
  congr 1
  let S : Finset Clade := {edge s 0, edge s 1}
  have he := edge_ne s
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun C _ hC => by
    have h₀ : C ≠ edge s 0 := fun h => hC (by simp [S, h])
    have h₁ : C ≠ edge s 1 := fun h => hC (by simp [S, h])
    simp [onOrthant_eval, h₀, h₁])]
  simp [S, he, Ne.symm he, onOrthant_eval, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma star_eq (s : Bool) : starTree = onOrthant s 0 0 := by
  apply Subtype.ext; funext C; simp [onOrthant_eval, starTree]

private abbrev paths (T U : TreeSpace 4) : Set ℝ := {L | ∃ (k : ℕ) (p : Fin (k + 1) → TreeSpace 4),
  p 0 = T ∧ p (Fin.last k) = U ∧ (∀ i : Fin k, SameOrthant (p i.castSucc) (p i.succ)) ∧
    L = ∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)}

private lemma via_star (T U : TreeSpace 4) :
    segmentLength T starTree + segmentLength starTree U ∈ paths T U := by
  refine ⟨2, ![T, starTree, U], rfl, rfl, ?_, ?_⟩
  · intro i; fin_cases i
    · exact same_star T
    · exact same_symm (same_star U)
  · simp [Fin.sum_univ_two]

private lemma lowerBound_paths (T U : TreeSpace 4) : BddBelow (paths T U) := by
  refine ⟨0, ?_⟩
  rintro L ⟨k,p,_,_,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma dist_le_seg {T U : TreeSpace 4} (h : SameOrthant T U) :
    bhvDist T U ≤ segmentLength T U := by
  apply csInf_le (lowerBound_paths T U)
  refine ⟨1, ![T, U], rfl, rfl, ?_, ?_⟩
  · intro i; fin_cases i; exact h
  · simp

private lemma proj_le (s : Bool) (T U : TreeSpace 4) :
    dist (coords s T) (coords s U) ≤ segmentLength T U := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, segmentLength]
  apply Real.sqrt_le_sqrt
  let S : Finset Clade := {edge s 0, edge s 1}
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := S) (t := Finset.univ)
    (f := fun C : Clade => (T.val C - U.val C)^2) (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [S, edge_ne, Fin.sum_univ_two, coords, Real.norm_eq_abs, sq_abs] using h

private noncomputable def fold (u : Plane) (T : TreeSpace 4) : Plane :=
  coords false T - ‖coords true T‖ • u

private lemma fold_chart (u : Plane) (s : Bool) (x y : ℝ≥0) :
    fold u (onOrthant s x y) = if s then -(‖plane x y‖ • u) else plane x y := by
  cases s <;> simp [fold, coords_chart]

private lemma fold_segment (u : Plane) (hu : ‖u‖ = 1) {T U : TreeSpace 4}
    (h : SameOrthant T U) : dist (fold u T) (fold u U) ≤ segmentLength T U := by
  by_cases hp : ∃ i, 0 < T.val (edge false i) ∨ 0 < U.val (edge false i)
  · obtain ⟨i, hi⟩ := hp
    have hzero (j : Fin 2) := fun hj => incompat_edge i j (h (edge false i) (edge true j) hi hj)
    have ht : coords true T = 0 := by
      ext j; exact le_antisymm (le_of_not_gt fun h' => hzero j (Or.inl h')) (T.property.1 _)
    have hv : coords true U = 0 := by
      ext j; exact le_antisymm (le_of_not_gt fun h' => hzero j (Or.inr h')) (U.property.1 _)
    simpa [fold, ht, hv] using proj_le false T U
  · have ht : coords false T = 0 := by
      ext i; exact le_antisymm (le_of_not_gt fun h' => hp ⟨i, Or.inl h'⟩) (T.property.1 _)
    have hv : coords false U = 0 := by
      ext i; exact le_antisymm (le_of_not_gt fun h' => hp ⟨i, Or.inr h'⟩) (U.property.1 _)
    calc dist (fold u T) (fold u U) = |‖coords true T‖ - ‖coords true U‖| := by
           simp only [fold, ht, hv, zero_sub]
           rw [dist_neg_neg, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
         _ ≤ dist (coords true T) (coords true U) := by
           rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
         _ ≤ _ := proj_le true T U

private lemma chain_lower {E : Type*} [PseudoMetricSpace E] (k : ℕ) (p : Fin (k + 1) → E) :
    dist (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, dist (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ (p (Fin.last k).castSucc) _).trans
      (add_le_add (ih (fun j => p j.castSucc)) le_rfl)

private lemma fold_lower (u : Plane) (hu : ‖u‖ = 1) (T U : TreeSpace 4) :
    dist (fold u T) (fold u U) ≤ bhvDist T U := by
  apply le_csInf ⟨_, via_star T U⟩
  rintro _ ⟨k,p,rfl,rfl,hp,rfl⟩
  exact (chain_lower k (fold u ∘ p)).trans (Finset.sum_le_sum fun i _ => fold_segment u hu (hp i))

private lemma norm_plane_zero : plane 0 0 = 0 := by ext i; fin_cases i <;> rfl

private noncomputable def direction (x : Plane) : Plane := ‖x‖⁻¹ • x

private lemma norm_direction {x : Plane} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  simp [direction, norm_smul, hx]

private lemma dist_radial {x : Plane} (hx : x ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    dist x (-(r • direction x)) = ‖x‖ + r := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hre : x + (r * ‖x‖⁻¹) • x = (1 + r * ‖x‖⁻¹) • x := by rw [add_smul, one_smul]
  rw [dist_eq_norm, sub_neg_eq_add, direction, smul_smul, hre,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

private lemma chart_dist_exact (x y a b : ℝ≥0) (hx : plane x y ≠ 0) (s : Bool) :
    bhvDist (onOrthant false x y) (onOrthant s a b) =
      dist (plane x y) (fold (direction (plane x y)) (onOrthant s a b)) := by
  have hlow := fold_lower _ (norm_direction hx) (onOrthant false x y) (onOrthant s a b)
  rw [fold_chart] at hlow
  simp only [Bool.false_eq_true, ↓reduceIte] at hlow
  apply le_antisymm _ hlow
  cases s
  · simpa [fold_chart, segment_chart] using dist_le_seg (same_chart false x y a b)
  · have h := csInf_le (lowerBound_paths _ _) (via_star (onOrthant false x y) (onOrthant true a b))
    change bhvDist _ _ ≤ _ at h
    simp only [fold_chart, ↓reduceIte, dist_radial hx _ (norm_nonneg _)]
    convert h using 1
    rw [show segmentLength (onOrthant false x y) starTree = ‖plane x y‖ by
      rw [star_eq false, segment_chart, NNReal.coe_zero, norm_plane_zero, dist_zero_right],
      star_eq true,
      segment_chart, NNReal.coe_zero, norm_plane_zero, dist_zero_left]


private lemma fold_atom (x : Plane) (k : Fin 3) :
    fold (direction x) (tree k) = projected x k := by
  fin_cases k <;> simp [tree, fold_chart, projected, coords_chart, direction, div_eq_mul_inv,
    smul_smul, neg_smul]

private lemma atom_dist (x y : ℝ≥0) (hx : plane x y ≠ 0) (k : Fin 3) :
    bhvDist (onOrthant false x y) (tree k) = dist (plane x y) (projected (plane x y) k) := by
  rw [← fold_atom]; fin_cases k <;> apply chart_dist_exact <;> exact hx

/-- The weighted mean squared BHV distance from a candidate tree to the three atoms.
Inputs: `T` is an arbitrary five-leaf tree, with no restriction to the support orthants.
Sources: Willis, arXiv:1607.08288v2, §3, Theorem 1, definition of the Fréchet function. -/
noncomputable def frechet (T : TreeSpace 4) : ℝ := ∑ k, mass k * bhvDist T (tree k) ^ 2

private lemma dist_plane_sq (x y : Plane) : dist x y ^ 2 =
    (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-- The tree with internal lengths `(1,1)` globally minimizes expected squared BHV distance,
including against candidates in all the other orthants.
Inputs: `T` is any five-leaf tree.
Sources: the minimization criterion is Willis, arXiv:1607.08288v2, §3, Theorem 1;
the metric comparison for this example is derived directly from segmented paths. -/
theorem baseTree_is_frechet_mean (T : TreeSpace 4) : frechet baseTree ≤ frechet T := by
  have hx : plane 1 1 ≠ 0 := by
    intro h
    have h' := congrArg (fun p : Plane => p 0) h
    norm_num at h'
  let t := fold (direction (plane 1 1)) T
  have hlow (k : Fin 3) : dist t (projected (plane 1 1) k) ≤ bhvDist T (tree k) := by
    rw [← fold_atom]; exact fold_lower _ (norm_direction hx) _ _
  have hupper : (∑ k, mass k * dist t (projected (plane 1 1) k)^2) ≤ frechet T :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hlow k) 2) (probability_weights.1 k).le
  apply le_trans _ hupper
  unfold frechet baseTree
  simp_rw [atom_dist 1 1 hx, projected_base, dist_plane_sq]
  norm_num [mass, Fin.sum_univ_succ, projected_base]
  nlinarith [sq_nonneg (t 0 - 1), sq_nonneg (t 1 - 1)]

/-- For each support tree its modified log coordinates are continuous as the positive base
converges to `(1,1)`. In particular the assertion applies path by path to convergent random bases.
Inputs: `k` is any of the three atoms.
Sources: Willis, arXiv:1607.08288v2, Proposition 1; the finite-support case is derived here. -/
theorem projected_continuousAt (k : Fin 3) :
    ContinuousAt (fun x => projected x k) (plane 1 1) := by
  by_cases h : k = 2
  · simp only [projected, h, ↓reduceIte]
    have hne : ‖plane 1 1‖ ≠ 0 := by rw [norm_diag 1 (by norm_num)]; positivity
    fun_prop (disch := exact hne)
  · simpa only [projected, h, ↓reduceIte] using (continuousAt_const (y := coords false (tree k)))

/-- The unstructured confidence set for a sample represented in its fitted chart is the inverse
image of the open sample-covariance Wald ellipsoid, with Hotelling's finite-sample cutoff.
Inputs: `n` is the sample size, `φ` maps candidate trees to coordinate pairs, `z` is the vector
of mean projected coordinates, `S` is the sample covariance, and `α` is the upper tail level.
The statistical interpretation uses `2 < n`, `0 < α < 1`, and nonsingular `S`; the formula
itself is total. This defines the set without asserting its nominal coverage.
Sources: Willis, arXiv:1607.08288v2, §4, (4), with `m = 2`. -/
noncomputable def confidenceSet (n : ℕ) (φ : TreeSpace 4 → Plane) (z : Plane)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) : Set (TreeSpace 4) :=
  {T | GaussianWald.statistic S (z - φ T) <
    2 * ((n : ℝ) - 1) / ((n : ℝ) * (n - 2 : ℝ)) * cdfQuantile (snedecorFMeasure 2 (n-2)) (1-α)}


/-- For weights `p`, take their two same-orthant trees' weighted coordinate sum and subtract the
opposite tree's weighted radius in its radial direction. This gives the fitted coordinates when
the resulting point is interior to the first orthant.
Inputs: `p` is any real weight triple. The formula uses zero inverse at zero; the minimizer
interpretation requires probability weights and an interior result.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 3; solution of (10) derived here. -/
noncomputable def fitted (p : Fin 3 → ℝ) : Plane :=
  let a := p 0 • coords false (tree 0) + p 1 • coords false (tree 1)
  (1 - p 2 * ‖coords true (tree 2)‖ / ‖a‖) • a

private lemma coord_zero : coords false (tree 0) = plane (1000 / 499) (1999 / 499) := by
  simp [tree, coords_chart]

private lemma coord_one : coords false (tree 1) = plane 1000 1 := by simp [tree, coords_chart]

private lemma coord_two : coords true (tree 2) = plane 2 2 := by simp [tree, coords_chart]

private lemma same_weighted : mass 0 • coords false (tree 0) + mass 1 • coords false (tree 1) =
    plane 2 2 := by
  rw [coord_zero, coord_one]; ext i; fin_cases i <;> norm_num [mass]

/-- Fitting the population weights gives the interior mean coordinates `(1,1)`.
Sources: derived here from Barden, Le and Owen, arXiv:1409.7602, Lemma 3, (10). -/
theorem fitted_mass : fitted mass = plane 1 1 := by
  simp only [fitted, same_weighted, coord_two, norm_diag 2 (by norm_num)]
  have h : (2 : ℝ) * √2 ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ h]
  ext i; fin_cases i <;> norm_num [mass]

private lemma continuousAt_fitted : ContinuousAt fitted mass := by
  unfold fitted
  fun_prop (disch := first | (rw [same_weighted, norm_diag 2 (by norm_num)]; positivity))

/-- Weighted sample covariance of the estimated projections: the outer products of the
self-centered projected observations, with Bessel factor `n/(n-1)`.
Inputs: `n` is the sample size and `p` the empirical atom proportions. For arbitrary real weights
the displayed algebraic function is defined using the same formula and totalized division.
Sources: Willis, arXiv:1607.08288v2, §3.3, equation (3). -/
noncomputable def sampleCov (n : ℕ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  (n : ℝ) / (n - 1 : ℝ) * ∑ k, p k * (projected (fitted p) k i - fitted p i) *
    (projected (fitted p) k j - fitted p j)

/-- If the empirical proportions converge to their three population probabilities, the
sample covariance of the fitted-base projections converges entrywise to `V`, not `Aᵀ V A`.
Hypothesis: the sequence of real weight triples tends to `mass`.
Sources: Willis, arXiv:1607.08288v2, §3.3, (3); this sample-covariance limit is derived here. -/
theorem sampleCov_tendsto {p : ℕ → Fin 3 → ℝ} (hp : Tendsto p atTop (𝓝 mass)) :
    Tendsto (fun n => sampleCov n (p n)) atTop (𝓝 logCov) := by
  have hf := continuousAt_fitted.tendsto.comp hp
  rw [fitted_mass] at hf
  have hproj (k : Fin 3) := (projected_continuousAt k).tendsto.comp hf
  have hfac : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1 : ℝ)) atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp hn)
    change Tendsto (fun n : ℕ => (n : ℝ) / (n - 1 : ℝ)) atTop (𝓝 1)
    have hh : Tendsto (fun n : ℕ => 1 + ((n : ℝ) - 1)⁻¹) atTop (𝓝 1) := by simpa using
      (show Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) - 1)⁻¹) atTop (𝓝 (1+0)) from h)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hpos : (1:ℝ) < n := by exact_mod_cast hn
    field_simp; ring
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  have hs : Tendsto (fun n => ∑ k, p n k * (projected (fitted (p n)) k i - fitted (p n) i) *
      (projected (fitted (p n)) k j - fitted (p n) j)) atTop (𝓝 (logCov i j)) := by
    apply tendsto_finsetSum; intro k _
    have hx (i : Fin 2) : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    simpa only [Function.comp_apply, EuclideanSpace.coe_proj, hx] using ((tendsto_pi_nhds.mp hp k).mul (((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp
      (hproj k)).sub ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hf))).mul
      (((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp (hproj k)).sub
        ((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hf))
  simpa only [one_mul, sampleCov] using hfac.mul hs


private lemma derivative_radial_log (h : Plane) :
    HasDerivAt (fun t : ℝ => ∑ k, mass k • projected (plane 1 1 + t • h) k)
      (plane ((h 1 - h 0) / 2) ((h 0 - h 1) / 2)) 0 := by
  let e : Plane := plane 1 1
  have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : √(2 : ℝ) ≠ 0 := by positivity
  have hn : ‖e‖ = √2 := by simpa [e] using norm_diag 1 (by norm_num)
  have hv : HasDerivAt (fun t : ℝ => e + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const h).const_add e
  have hinner : inner ℝ e h = h 0 + h 1 := by
    simp [e, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have hd : HasDerivAt (fun t : ℝ => ‖e + t • h‖) ((h 0 + h 1) / √2) 0 := by
    have hz : ‖e + (0:ℝ) • h‖ ^ 2 ≠ 0 := by simp [hn, hs0]
    convert (hv.norm_sq.sqrt hz) using 1 <;>
      simp [Real.sqrt_sq (norm_nonneg _), hn, hinner, real_inner_comm] <;> field_simp <;> ring
  have hslope := ((hasDerivAt_const (0:ℝ) (-(2 * √2))).div hd (by simp [hn, hs0])).smul hv
  have hfun : (fun t : ℝ => ∑ k, mass k • projected (plane 1 1 + t • h) k) =
      fun t => plane 2 2 + (1/2:ℝ) • ((-(2*√2) / ‖e + t • h‖) • (e + t • h)) := by
    funext t
    simp only [Fin.sum_univ_succ, Fin.isValue, projected, ↓reduceIte, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero, coord_two,
      norm_diag 2 (by norm_num)]
    norm_num only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    rw [← add_assoc, same_weighted]; rfl
  rw [hfun]
  convert (hslope.const_smul (1/2:ℝ)).const_add (plane 2 2) using 1
  ext i; fin_cases i <;> simp [e, hn, smul_eq_mul] <;> field_simp <;> nlinarith [hs]

/-- The inverse of `I−E DΦ` in the mean CLT is the matrix with diagonal `3/4` and off-diagonal
`1/4`. In every direction, applying `I−E DΦ` to the adjusted direction gives back that direction.
Inputs: `h` is an arbitrary direction in the two-dimensional interior mean chart.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 4 and Theorem 2, (13); entries derived here. -/
theorem inverse_hessian (h : Plane) :
    let a := WithLp.toLp 2 (adjustment *ᵥ h)
    HasDerivAt (fun t : ℝ => ∑ k, mass k • projected (plane 1 1 + t • a) k) (a - h) 0 := by
  dsimp only
  convert derivative_radial_log (WithLp.toLp 2 (adjustment *ᵥ h)) using 1
  ext i; fin_cases i <;> simp [adjustment, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring


/-- The probability measure on the three atom indices is the weighted sum of three Dirac masses.
Sources: the finite law constructed here for the hypotheses of Barden, Le and Owen,
arXiv:1409.7602, Theorem 2. -/
noncomputable def atomLaw : Measure (Fin 3) :=
  ∑ k, ENNReal.ofReal (mass k) • Measure.dirac k

instance : IsProbabilityMeasure atomLaw := by
  constructor
  have hw := congrArg ENNReal.ofReal probability_weights.2
  simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ => (probability_weights.1 i).le),
    ENNReal.ofReal_one] at hw
  simpa [atomLaw, Fin.sum_univ_succ, Measure.add_apply, Measure.smul_apply] using hw

private lemma int_atoms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin 3 → E) :
    ∫ k, f k ∂atomLaw = ∑ k, mass k • f k := by
  rw [atomLaw, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (probability_weights.1 _).le]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma atom_lp (f : Fin 3 → Plane) : MemLp f 2 atomLaw :=
  MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ k, ‖f k‖)
    (ae_of_all _ fun i => Finset.single_le_sum (fun k _ => norm_nonneg (f k)) (Finset.mem_univ i))

/-- In an i.i.d. sample of atom indices, the empirical frequency of each atom is its indicator
sum divided by the sample size, with value zero for the empty sample.
Inputs: `X` is a sequence of atom indices, `n` the number used, and `k` the atom counted.
Sources: the empirical distribution in Willis, arXiv:1607.08288v2, §3.3, equation (3). -/
noncomputable def frequencies (X : ℕ → Fin 3) (n : ℕ) (k : Fin 3) : ℝ :=
  (∑ i ∈ Finset.range n, if X i = k then (1:ℝ) else 0) / n

private theorem freq_slln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 3} (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) atomLaw P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => frequencies (fun i => X i ω) n) atTop (𝓝 mass) := by
  apply (ae_all_iff.mpr (fun k => ?_)).mono (fun ω h => tendsto_pi_nhds.mpr h)
  let g : Fin 3 → ℝ := fun j => if j = k then 1 else 0
  have hg := measurable_of_finite g
  have hident (i : ℕ) := ((hl i).identDistrib (hl 0)).comp hg
  have hind := hi.comp (fun _ => g) fun _ => hg
  have hmem : Integrable (g ∘ X 0) P := ((hl 0).memLp_comp (p := 1)
    (MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun j => by simp [g]; split_ifs <;> norm_num))).integrable le_rfl
  have h := strong_law_ae_real (fun i => g ∘ X i) hmem (fun _ _ hij => hind.indepFun hij) hident
  rw [(hl 0).integral_comp hg.aestronglyMeasurable, int_atoms] at h
  simpa [frequencies, g, smul_eq_mul, Function.comp_def] using h

/-- Almost surely the empirical proportions give a fitted base tending to `(1,1)`, all three
estimated modified log images converge, and the estimated covariance converges to `V`.
Hypothesis: the atom indices form an independent sequence on a probability space.
Hypothesis: every index has the specified three-point law.
Sources: Willis, arXiv:1607.08288v2, Proposition 1 and (3); the finite-support covariance limit
is derived here using the strong law. -/
theorem almostSure_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 3} (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) atomLaw P) :
    ∀ᵐ ω ∂P, let p := fun n => frequencies (fun i => X i ω) n
      Tendsto (fun n => fitted (p n)) atTop (𝓝 (plane 1 1)) ∧
      (∀ k, Tendsto (fun n => projected (fitted (p n)) k) atTop (𝓝 (projected (plane 1 1) k))) ∧
      Tendsto (fun n => sampleCov n (p n)) atTop (𝓝 logCov) := by
  filter_upwards [freq_slln hi hl] with ω hp
  have hf := continuousAt_fitted.tendsto.comp hp
  rw [fitted_mass] at hf
  exact ⟨hf, fun k => (projected_continuousAt k).tendsto.comp hf, sampleCov_tendsto hp⟩


private noncomputable def adjScore (k : Fin 3) : Plane :=
  WithLp.toLp 2 (adjustment *ᵥ (projected (plane 1 1) k - plane 1 1).ofLp)

private lemma adjScore_values (k : Fin 3) : adjScore k =
    ![plane (3003/1996) (5001/1996), plane (2997/4) (999/4), plane (-3) (-3)] k := by
  simp only [adjScore, projected_base]
  ext i; fin_cases i <;> fin_cases k <;>
    norm_num [adjustment, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma adjScore_zero_mean : ∫ k, adjScore k ∂atomLaw = 0 := by
  rw [int_atoms]; simp_rw [adjScore_values]; ext i; fin_cases i <;> norm_num [mass, Fin.sum_univ_succ]

private lemma adjScore_cov (i j : Fin 2) :
    covariance (fun k => adjScore k i) (fun k => adjScore k j) atomLaw = transformedCov i j := by
  rw [covariance, int_atoms, int_atoms, int_atoms]
  simp_rw [adjScore_values]
  fin_cases i <;> fin_cases j <;> norm_num [mass, transformedCov, adjustment, logCov_eq,
    Matrix.mul_apply, Fin.sum_univ_succ, smul_eq_mul]

private lemma score_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 3} (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) atomLaw P) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n:ℝ))⁻¹ • ∑ i ∈ Finset.range n, adjScore (X i ω))
      atTop id (fun _ => P) (multivariateGaussian (0 : Plane) transformedCov) := by
  let Y := fun i => adjScore ∘ X i
  have hm := measurable_of_finite adjScore
  have h2 : MemLp (Y 0) 2 P := (hl 0).memLp_comp (atom_lp _)
  have hcov : CDIS.covMatrix (fun i ω => Y 0 ω i) P = transformedCov := by
    ext i j
    change covariance (fun ω => adjScore (X 0 ω) i) (fun ω => adjScore (X 0 ω) j) P = _
    exact ((hl 0).covariance_fun_comp (f := fun k => adjScore k i) (g := fun k => adjScore k j)
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable).trans
      (adjScore_cov i j)
  have h := CDIS.tendstoInDistribution_multivariate_clt (X := Y) h2
    (hi.comp (fun _ => adjScore) fun _ => hm) (fun i => ((hl i).identDistrib (hl 0)).comp hm)
    (Z := id) (P' := multivariateGaussian (0 : Plane) transformedCov) (by rw [hcov]; exact HasLaw.id)
  have hmean : ∫ ω, Y 0 ω ∂P = 0 := (hl 0).integral_comp hm.aestronglyMeasurable |>.trans
    adjScore_zero_mean
  rw [hmean] at h
  simpa only [Y, smul_zero, sub_zero, Function.comp_apply] using h

private noncomputable def raw (p : Fin 3 → ℝ) : Plane := p 0 • coords false (tree 0) + p 1 • coords false (tree 1)

private noncomputable def back (z : Plane) : Plane := plane ((3*z 0-z 1)/2) ((3*z 1-z 0)/2)

private noncomputable def linearize (p : Fin 3 → ℝ) (z : Plane) : Plane :=
  let a := raw p
  let c := 2 * p 2
  let y := back z
  (1-c*√2/‖a‖) • y + (c * (y 0*(a 0+1+c) + y 1*(a 1+1+c)) /
    (‖a‖ * (‖a‖ + (1+c)*√2))) • plane 1 1

private lemma linearize_limit (z : Plane) : linearize mass z = z := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : √(2:ℝ) ≠ 0 := by positivity
  simp only [linearize, raw, same_weighted, norm_diag 2 (by norm_num)]
  ext i; fin_cases i <;> simp [mass, back] <;> field_simp <;> rw [hs] <;> ring

private lemma frequencies_expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℕ → Fin 3) (n : ℕ) (g : Fin 3 → E) :
    ∑ k, frequencies ω n k • g k = (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ω i) := by
  simp only [frequencies, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp [ite_smul]

private lemma score_back (p : Fin 3 → ℝ) (hs : ∑ k, p k = 1) :
    back (∑ k, p k • adjScore k) = raw p - (1 + 2*p 2) • plane 1 1 := by
  simp [Fin.sum_univ_succ] at hs
  simp only [Fin.sum_univ_succ]
  simp_rw [adjScore_values]
  ext i; fin_cases i <;> simp [back, raw, coord_zero, coord_one, smul_eq_mul] <;> linarith

private lemma fitted_linearize (p : Fin 3 → ℝ) (hs : ∑ k, p k = 1) (hp : ∀ k, 0 ≤ p k)
    (ha : raw p ≠ 0) : fitted p - plane 1 1 = linearize p (∑ k, p k • adjScore k) := by
  have hn := norm_pos_iff.mpr ha
  let c := 2 * p 2
  have hc : 0 ≤ c := by dsimp [c]; exact mul_nonneg (by norm_num) (hp 2)
  have hden : 0 < ‖raw p‖ + (1+c)*√2 := by positivity
  have he : (‖raw p‖ - (1+c)*√2) * (‖raw p‖ + (1+c)*√2) =
      (raw p 0-(1+c))*(raw p 0+1+c) + (raw p 1-(1+c))*(raw p 1+1+c) := by
    have hn2 := EuclideanSpace.real_norm_sq_eq (raw p)
    rw [Fin.sum_univ_two] at hn2
    have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    calc _ = ‖raw p‖^2 - (1+c)^2 * √2^2 := by ring
         _ = _ := by rw [hn2, hroot]; ring
  have he' : ((raw p 0-(1+c))*(raw p 0+1+c) + (raw p 1-(1+c))*(raw p 1+1+c)) /
      (‖raw p‖ + (1+c)*√2) = ‖raw p‖ - (1+c)*√2 := (div_eq_iff hden.ne').2 he.symm
  have hfit : fitted p = (1-c*√2/‖raw p‖) • raw p := by
    simp only [fitted, raw, coord_two, norm_diag 2 (by norm_num), c]; congr 2; ring
  rw [hfit, linearize, score_back p hs]
  change _ = (1-c*√2/‖raw p‖) • (raw p - (1+c) • plane 1 1) + _
  have hb (j : Fin 2) : ((raw p - (1+c) • plane 1 1) : Plane) j = raw p j - (1+c) := by
    fin_cases j <;> simp [smul_eq_mul]
  rw [← show c = 2 * p 2 from rfl]
  simp only [hb]
  rw [show c * ((raw p 0 - (1+c))*(raw p 0+1+c) + (raw p 1 - (1+c))*(raw p 1+1+c)) /
      (‖raw p‖*(‖raw p‖+(1+c)*√2)) = c/‖raw p‖ * (‖raw p‖ - (1+c)*√2) by
        rw [← he', div_mul_eq_div_div]; ring]
  ext j; fin_cases j <;> simp [smul_eq_mul] <;> field_simp <;> ring

private noncomputable def interpolation (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => linearize p (WithLp.toLp 2 (Pi.single j 1)) i

private lemma interpolation_apply (p : Fin 3 → ℝ) (z : Plane) :
    WithLp.toLp 2 (interpolation p *ᵥ z) = linearize p z := by
  ext i; fin_cases i <;> simp [interpolation, linearize, back, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.single_apply, smul_eq_mul] <;> ring

private lemma interpolation_mass : interpolation mass = 1 := by
  ext i j
  simp only [interpolation, linearize_limit]
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]

private lemma intp_cont : ContinuousAt interpolation mass := by
  have hn : 0 < ‖raw mass‖ := by rw [raw, same_weighted, norm_diag 2 (by norm_num)]; positivity
  have hp : 0 < 1 + 2 * mass 2 := by norm_num [mass]
  have hden : ‖raw mass‖ * (‖raw mass‖ + (1+2*mass 2)*√2) ≠ 0 := by positivity
  have hra : Continuous raw := by unfold raw; fun_prop
  have hco (i : Fin 2) : Continuous (fun p => (raw p) i) :=
    (PiLp.continuous_apply 2 _ i).comp hra
  unfold interpolation linearize
  fun_prop (disch := first | exact hn.ne' | exact hden | positivity)

private lemma frequency_nonneg (ω : ℕ → Fin 3) (n : ℕ) (k : Fin 3) : 0 ≤ frequencies ω n k := by
  unfold frequencies
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

private lemma frequency_sum (ω : ℕ → Fin 3) {n : ℕ} (hn : n ≠ 0) : ∑ k, frequencies ω n k = 1 := by
  have h := frequencies_expectation ω n (fun _ => (1:ℝ))
  simpa [smul_eq_mul, hn] using h

private lemma score_fitted_scaled (ω : ℕ → Fin 3) {n : ℕ} (hn : n ≠ 0)
    (ha : raw (frequencies ω n) ≠ 0) :
    WithLp.toLp 2 (interpolation (frequencies ω n) *ᵥ
      ((√(n:ℝ))⁻¹ • ∑ i ∈ Finset.range n, adjScore (ω i)).ofLp) =
      √(n:ℝ) • (fitted (frequencies ω n) - plane 1 1) := by
  have h := fitted_linearize (frequencies ω n) (frequency_sum _ hn) (frequency_nonneg _ _) ha
  rw [← interpolation_apply, frequencies_expectation] at h
  rw [h]
  have hfac : √(n:ℝ) * (n:ℝ)⁻¹ = (√(n:ℝ))⁻¹ := by
    have h' := Real.sq_sqrt (Nat.cast_nonneg n)
    have h₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    field_simp; nlinarith
  generalize (∑ i ∈ Finset.range n, adjScore (ω i)) = z
  ext j
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  linear_combination -(interpolation (frequencies ω n) j 0 * z 0 +
    interpolation (frequencies ω n) j 1 * z 1) * hfac

/-- For i.i.d. draws from the three atoms, the centered, square-root-sample-size scaled fitted
coordinates converge in distribution to the centered Gaussian with covariance `Aᵀ V A`.
Hypothesis: the atom-index variables are independent under a probability measure.
Hypothesis: every atom index has the three-point law `atomLaw`.
Sources: Barden, Le and Owen, arXiv:1409.7602, Theorem 2; the three-atom case is derived here
from the ordinary finite-dimensional central limit theorem and an explicit linearization. -/
theorem fitted_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin 3} (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) atomLaw P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n:ℝ) •
      (fitted (frequencies (fun i => X i ω) n) - plane 1 1)) atTop id (fun _ => P)
      (multivariateGaussian (0 : Plane) transformedCov) := by
  let p := fun (n : ℕ) ω => frequencies (fun i => X i ω) n
  let s := fun (n : ℕ) ω => (√(n:ℝ))⁻¹ • ∑ i ∈ Finset.range n, adjScore (X i ω)
  let B : (Fin 3 → ℝ) → (Fin 2 → Fin 2 → ℝ) := fun v i j => interpolation v i j
  let I : Fin 2 → Fin 2 → ℝ := fun i j => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  let f : Plane × (Fin 2 → Fin 2 → ℝ) → Plane := fun q => WithLp.toLp 2 (q.2 *ᵥ q.1)
  have hF : Continuous f := by unfold f; fun_prop
  have hpm (n : ℕ) : AEMeasurable (p n) P := by
    apply aemeasurable_pi_lambda; intro k
    change AEMeasurable (fun ω => (∑ i ∈ Finset.range n, if X i ω = k then (1:ℝ) else 0) / n) P
    apply AEMeasurable.div _ aemeasurable_const
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (measurable_of_finite (fun j : Fin 3 => if j = k then (1:ℝ) else 0)).comp_aemeasurable
        (hl i).aemeasurable
  have hBm : Measurable B := by unfold B interpolation linearize back raw; fun_prop
  have hB (n : ℕ) : AEMeasurable (fun ω => B (p n ω)) P := hBm.comp_aemeasurable (hpm n)
  have ha := freq_slln hi hl
  have hBt : TendstoInMeasure P (fun n ω => B (p n ω)) atTop (fun _ => I) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hB n).aestronglyMeasurable)
    filter_upwards [ha] with ω hω
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    have ht := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (intp_cont.tendsto.comp hω) i) j
    simpa only [B, I, interpolation_mass, p, Function.comp_def] using ht
  have hS := score_clt hi hl
  have hjoint := hS.continuous_comp_prodMk_of_tendstoInMeasure_const hF hBt hB
  have hid : (fun z : Plane => f (id z, I)) = id := by funext z; simp [f, I]
  rw [hid] at hjoint
  have hlim : TendstoInDistribution (fun n ω => f (s n ω, interpolation (p n ω))) atTop id
      (fun _ => P) (multivariateGaussian (0 : Plane) transformedCov) := hjoint
  let t := fun (n : ℕ) ω => √(n:ℝ) • (fitted (p n ω) - plane 1 1)
  have htm (n : ℕ) : AEMeasurable (t n) P := by
    have hf : Measurable fitted := by unfold fitted; fun_prop
    dsimp [t]; fun_prop (disch := first | exact hf.comp_aemeasurable (hpm n))
  apply tendstoInDistribution_of_tendstoInMeasure_sub t id hlim _ htm
  apply tendstoInMeasure_of_tendsto_ae (fun n => ((htm n).sub
    (hlim.forall_aemeasurable n)).aestronglyMeasurable)
  filter_upwards [ha] with ω hω
  have hraw : Tendsto (fun n => raw (p n ω)) atTop (𝓝 (plane 2 2)) := by
    have hc : Continuous raw := by unfold raw; fun_prop
    simpa only [raw, same_weighted, p, Function.comp_def] using hc.continuousAt.tendsto.comp hω
  have hz : plane 2 2 ≠ 0 := by intro h; have := congrArg (fun z : Plane => z 0) h; norm_num at this
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0, hraw.eventually (isOpen_ne.mem_nhds hz)] with n hn hraw'
  change (0:Plane) = t n ω - f (s n ω, interpolation (p n ω))
  rw [show f (s n ω, interpolation (p n ω)) = t n ω from score_fitted_scaled _ hn hraw', sub_self]

private lemma coord_mean_min (p : Fin 3 → ℝ) (y : Fin 3 → Plane) (x t : Plane)
    (hp : ∑ k, p k = 1) (hm : ∀ j, ∑ k, p k * y k j = x j) :
    (∑ k, p k * dist x (y k)^2) + dist t x ^ 2 = ∑ k, p k * dist t (y k)^2 := by
  have h0 := hm 0; have h1 := hm 1
  simp [Fin.sum_univ_succ] at hp h0 h1
  simp [dist_plane_sq, Fin.sum_univ_succ]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 - t 0 ^ 2 - t 1 ^ 2) * hp +
    2 * (t 0 - x 0) * h0 + 2 * (t 1 - x 1) * h1

private lemma raw_fitted_mean_eq (p : Fin 3 → ℝ) (hp : 0 < 1-p 2*‖plane 2 2‖/‖raw p‖)
    (ha : raw p ≠ 0) : ∑ k, p k • projected (fitted p) k = fitted p := by
  let l := 1 - p 2 * ‖plane 2 2‖ / ‖raw p‖
  have hl : 0 < l := hp
  have hfit : fitted p = l • raw p := by rw [fitted, coord_two]; rfl
  have he : (-‖plane 2 2‖/‖fitted p‖) • fitted p = (-‖plane 2 2‖/‖raw p‖) • raw p := by
    rw [hfit, norm_smul, Real.norm_eq_abs, abs_of_pos hl, smul_smul]
    congr 1; field_simp
  simp only [Fin.sum_univ_succ, Fin.isValue, Nat.reduceAdd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, projected, coord_two,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
  rw [he, ← add_assoc, hfit, smul_smul]
  change raw p + _ • raw p = l • raw p
  conv_lhs => lhs; rw [← one_smul ℝ (raw p)]
  rw [← add_smul]; congr 1; dsimp [l]; ring

/-- When an empirical weight triple fits strictly inside the original orthant, the fitted tree
is a global empirical Fréchet mean for the full BHV path distance.
Hypothesis: the three weights are nonnegative and sum to one.
Hypothesis: the same-orthant weighted coordinate sum has nonzero length and its shrinkage
factor `1−p₂‖(2,2)‖/‖a‖` is positive.
Hypothesis: the fitted coordinates equal the given nonnegative lengths `x,y` and are nonzero.
Inputs: `T` is any competing five-leaf tree.
Sources: Barden, Le and Owen, arXiv:1409.7602, Lemma 3; derived for this support by a
nonexpansive comparison of the defining BHV paths. -/
theorem fitted_is_frechet_mean (p : Fin 3 → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (ha : p 0 • coords false (tree 0) + p 1 • coords false (tree 1) ≠ 0)
    (hc : 0 < 1-p 2*‖plane 2 2‖/‖p 0 • coords false (tree 0) + p 1 • coords false (tree 1)‖)
    {x y : ℝ≥0} (hxy : fitted p = plane x y) (hpos : plane x y ≠ 0) (T : TreeSpace 4) :
    ∑ k, p k * bhvDist (onOrthant false x y) (tree k)^2 ≤
      ∑ k, p k * bhvDist T (tree k)^2 := by
  let t := fold (direction (plane x y)) T
  let z := projected (plane x y)
  have hm := raw_fitted_mean_eq p hc ha
  rw [hxy] at hm
  have hcoord (j : Fin 2) : ∑ k, p k * z k j = (plane x y) j := by
    have h := congrArg (fun u : Plane => u j) hm
    simpa [z, Fin.sum_univ_succ, smul_eq_mul] using h
  have hv := coord_mean_min p z (plane x y) t hs hcoord
  simp_rw [atom_dist x y hpos]
  apply le_trans (show ∑ k, p k * dist (plane x y) (z k)^2 ≤ ∑ k, p k * dist t (z k)^2 by
    linarith [sq_nonneg (dist t (plane x y))])
  apply Finset.sum_le_sum; intro k _
  apply mul_le_mul_of_nonneg_left _ (hp _)
  apply pow_le_pow_left₀ dist_nonneg _ 2
  rw [show z k = fold (direction (plane x y)) (tree k) from (fold_atom _ _).symm]
  exact fold_lower _ (norm_direction hpos) _ _

end BHVFrechetConfidence
