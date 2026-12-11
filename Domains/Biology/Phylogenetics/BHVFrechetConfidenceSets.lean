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
open scoped Matrix NNReal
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

private theorem thick_edge (s : Bool) (i : Fin 2) : IsThick 4 (edge s i) := by
  cases s <;> fin_cases i <;> unfold IsThick <;> decide

private theorem compat_edge (s : Bool) (i j : Fin 2) : Compatible (edge s i) (edge s j) := by
  cases s <;> fin_cases i <;> fin_cases j <;> unfold Compatible <;> decide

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
    exact thick_edge s i
  · obtain ⟨i, rfl⟩ := supp C hC
    obtain ⟨j, rfl⟩ := supp D hD
    exact compat_edge s i j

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
    simp only [ite_true, ↓reduceIte]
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


private lemma onOrthant_eval (s : Bool) (x y : ℝ≥0) (C : Clade) :
    (onOrthant s x y).val C = if C = edge s 0 then x.val else if C = edge s 1 then y.val else 0 :=
  rfl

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
  exact compat_edge s i j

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

end BHVFrechetConfidence
