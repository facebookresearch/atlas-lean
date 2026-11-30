/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplacian scores of weighted graph signals

For a symmetric adjacency matrix `A`, the two orientations of an edge carry half its weight
in the endpoint-map multigraph. Degrees are row sums, so a diagonal adjacency entry contributes
once to the degree and nothing to edge energy. No connectedness assumption is needed.

Reference: Hoekzema et al., *Multiscale Methods for Signal Selection in Single-Cell Data*,
Entropy 24 (2022), 1116, Definitions 1–4 and equations (1)–(10), <https://doi.org/10.3390/e24081116>.
-/

@[expose] public section

namespace WeightedGraphSignal

open Matrix
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)

/-- The degree of a vertex is its row sum in the weighted adjacency matrix. -/
noncomputable def degree (u : V) : ℝ := ∑ v, A u v

/-- The combinatorial Laplacian `D − A`. -/
noncomputable def laplacian : Matrix V V ℝ := diagonal (degree A) - A

/-- With symmetric adjacency, `D − A` is the incidence Laplacian of the endpoint maps on ordered
pairs, each orientation carrying half the adjacency weight. -/
theorem laplacian_eq_endpoint (hA : A.IsSymm) :
    laplacian A = EndpointMapMultigraph.laplacian Prod.fst Prod.snd
      (fun p : V × V => A p.1 p.2 / 2) := by
  ext i j
  rw [EndpointMapMultigraph.laplacian_apply, Fintype.sum_prod_type]
  simp only [EndpointMapMultigraph.orientedIncidence_apply, laplacian, Matrix.sub_apply,
    Matrix.diagonal_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_div, degree]
  by_cases h : i = j
  · subst j
    simp [hA.apply _ i]
    ring
  · simp [h, Ne.symm h, hA.apply j i]
    ring

/-- Edge energy, summed over ordered vertex pairs. The factor `1/2` counts each undirected edge
once, and loops and nonedges contribute zero. -/
noncomputable def edgeEnergy (g : V → ℝ) : ℝ :=
  (∑ u, ∑ v, A u v * (g u - g v) ^ 2) / 2

/-- The quadratic form of `D − A` equals the sum of squared differences across weighted edges. -/
theorem quadratic_eq_edgeEnergy (hA : A.IsSymm) (g : V → ℝ) :
    g ⬝ᵥ (laplacian A *ᵥ g) = edgeEnergy A g := by
  rw [laplacian_eq_endpoint A hA, EndpointMapMultigraph.dotProduct_mulVec_laplacian,
    Fintype.sum_prod_type, edgeEnergy]
  simp_rw [Finset.sum_div, div_mul_eq_mul_div]

/-- The inverse square root of the diagonal degree matrix (for positive degrees). -/
noncomputable def invSqrtDegree : Matrix V V ℝ := diagonal fun v => (√(degree A v))⁻¹

/-- The symmetrically normalized Laplacian `D^(-1/2) L D^(-1/2)`. Its graph interpretation
uses positive degrees. -/
noncomputable def normalized : Matrix V V ℝ := invSqrtDegree A * laplacian A * invSqrtDegree A

/-- The random-walk Laplacian `D⁻¹ L`, for positive degrees. -/
noncomputable def randomWalk : Matrix V V ℝ := diagonal (fun v => (degree A v)⁻¹) * laplacian A

/-- Multiplying a signal by the square root of its degree at each vertex. -/
noncomputable def scaled (g : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v => √(degree A v) * g v

/-- The symmetric normalization is identity minus the normalized adjacency. -/
theorem normalized_eq_sub (hd : ∀ v, 0 < degree A v) :
    normalized A = 1 - invSqrtDegree A * A * invSqrtDegree A := by
  rw [normalized, laplacian, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  rw [invSqrtDegree, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext v
  change (√(degree A v))⁻¹ * degree A v * (√(degree A v))⁻¹ = 1
  nth_rw 2 [← Real.mul_self_sqrt (hd v).le]
  field_simp [(Real.sqrt_pos.mpr (hd v)).ne']

/-- The random-walk Laplacian is identity minus the row-normalized adjacency. -/
theorem randomWalk_eq_sub (hd : ∀ v, 0 < degree A v) :
    randomWalk A = 1 - diagonal (fun v => (degree A v)⁻¹) * A := by
  rw [randomWalk, laplacian, Matrix.mul_sub, diagonal_mul_diagonal, ← diagonal_one]
  congr 2
  funext v
  exact inv_mul_cancel₀ (hd v).ne'

/-- The normalized Laplacian acts as a symmetric operator on Euclidean signals. -/
theorem normalized_symmetric (hA : A.IsSymm) : (normalized A).toEuclideanLin.IsSymmetric := by
  apply isSymmetric_toEuclideanLin_iff.mpr
  have hL : (laplacian A).IsHermitian :=
    (isHermitian_diagonal _).sub (isHermitian_iff_isSymm.mpr hA)
  simpa [normalized, invSqrtDegree] using
    isHermitian_conjTranspose_mul_mul (invSqrtDegree A) hL

private theorem unscale_scaled (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    invSqrtDegree A *ᵥ ⇑(scaled A g) = g := by
  funext v
  simp [invSqrtDegree, mulVec_diagonal, scaled, (Real.sqrt_pos.mpr (hd v)).ne']

omit [DecidableEq V] in
/-- The denominator of the normalized Rayleigh quotient is the degree-weighted squared norm. -/
theorem norm_scaled_sq (hd : ∀ v, 0 ≤ degree A v) (g : V → ℝ) :
    ‖scaled A g‖ ^ 2 = ∑ v, degree A v * g v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scaled, EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp only [dotProduct, ← sq, mul_pow, Real.sq_sqrt (hd _)]

/-- On a degree-scaled signal, the normalized quadratic form equals the combinatorial quadratic
form of the original signal. For symmetric adjacency this also equals its edge energy. -/
theorem scaled_quadratic (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    ⇑(scaled A g) ⬝ᵥ (normalized A *ᵥ ⇑(scaled A g)) = g ⬝ᵥ (laplacian A *ᵥ g) := by
  rw [normalized, ← Matrix.mulVec_mulVec, unscale_scaled A hd, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, invSqrtDegree, diagonal_transpose]
  rw [← invSqrtDegree, unscale_scaled A hd]

/-- On a graph with positive degrees, the degree-scaled constant vector lies in the kernel;
this does not assert that the whole kernel is one-dimensional. -/
theorem normalized_mulVec_scaled_one (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) :
    normalized A *ᵥ ⇑(scaled A 1) = 0 := by
  rw [normalized, ← Matrix.mulVec_mulVec, unscale_scaled A hd, ← Matrix.mulVec_mulVec,
    laplacian_eq_endpoint A hA, EndpointMapMultigraph.laplacian_mulVec_one, Matrix.mulVec_zero]

/-- Degree-weighted mean, with positive denominator on a nonempty graph of positive degrees. -/
noncomputable def mean (g : V → ℝ) : ℝ := (∑ v, degree A v * g v) / ∑ v, degree A v

/-- Subtract the degree-weighted mean at each vertex. -/
noncomputable def centered (g : V → ℝ) (v : V) : ℝ := g v - mean A g

/-- Unnormalized variance: the sum, not the average, of the weighted squared deviations. -/
noncomputable def variance (g : V → ℝ) : ℝ := ∑ v, degree A v * centered A g v ^ 2

omit [DecidableEq V] in
/-- Recentering makes the scaled signal orthogonal to the scaled constant vector, whether or not
other independent zero modes exist. -/
theorem inner_scaled_centered_one [Nonempty V] (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    ⟪scaled A (centered A g), scaled A 1⟫_ℝ = 0 := by
  have hvol : 0 < ∑ v, degree A v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
  simp only [scaled, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Pi.one_apply,
    mul_one, ← mul_assoc, Real.mul_self_sqrt (hd _).le, centered, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, mean]
  field_simp
  ring

omit [DecidableEq V] in
/-- For positive degrees, variance vanishes exactly when the signal is constant. -/
theorem variance_eq_zero_iff [Nonempty V] (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    variance A g = 0 ↔ ∃ c : ℝ, ∀ v, g v = c := by
  constructor
  · intro h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg (hd v).le (sq_nonneg (centered A g v)))).mp h
    refine ⟨mean A g, fun v => ?_⟩
    have hv := (mul_eq_zero.mp (h0 v (Finset.mem_univ v))).resolve_left (hd v).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hv)
  · rintro ⟨c, hc⟩
    have hvol : 0 < ∑ v, degree A v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
    simp [variance, centered, mean, hc, ← Finset.sum_mul, hvol.ne']

/-- The Rayleigh quotient of the normalized Laplacian at `D^(1/2) g`. As in Mathlib, real
division totalizes the formula at zero; the Rayleigh quotient of a signal refers to `g ≠ 0`
on a graph with positive degrees. -/
noncomputable def rayleigh (g : V → ℝ) : ℝ :=
  (normalized A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (scaled A g)

private theorem rayleigh_eq_dot (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = (g ⬝ᵥ (laplacian A *ᵥ g)) / ∑ v, degree A v * g v ^ 2 := by
  rw [rayleigh, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    norm_scaled_sq A (fun v => (hd v).le), ← scaled_quadratic A hd]
  congr 1

/-- Rayleigh's formula in edge coordinates. For positive degrees the denominator is positive
exactly on nonzero signals; the equality also holds for the totalized quotient at zero. -/
theorem rayleigh_eq_edgeEnergy (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = edgeEnergy A g / ∑ v, degree A v * g v ^ 2 := by
  rw [rayleigh_eq_dot A hd, quadratic_eq_edgeEnergy A hA]

/-- The Laplacian score is the Rayleigh quotient after degree-weighted recentering.
A zero-variance signal has no score. -/
noncomputable def laplacianScore (g : V → ℝ) : Option ℝ :=
  if 0 < variance A g then some (rayleigh A (centered A g)) else none

/-- On its domain, the score equals the edge energy of the original signal divided by variance. -/
theorem laplacianScore_eq (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) (g : V → ℝ)
    (hg : 0 < variance A g) : laplacianScore A g = some (edgeEnergy A g / variance A g) := by
  simp only [laplacianScore, hg, ↓reduceIte, Option.some.injEq]
  simp only [rayleigh_eq_edgeEnergy A hA hd, variance, edgeEnergy, centered,
    sub_sub_sub_cancel_right]

omit [DecidableEq V] in
private theorem scaled_ne_zero (hd : ∀ v, 0 < degree A v) {g : V → ℝ} (hg : g ≠ 0) :
    scaled A g ≠ 0 := by
  intro h
  apply hg
  funext v
  have hv := congrArg (fun x : EuclideanSpace ℝ V => x v) h
  exact (mul_eq_zero.mp hv).resolve_left (Real.sqrt_pos.mpr (hd v)).ne'

/-- The eigenscore along mode `i`: the signed projection of `D^(1/2)g` on the unit eigenvector,
divided by the signal norm. The basis is that of the actual symmetric normalized Laplacian;
Mathlib indexes it by **decreasing** eigenvalue. Only nonzero scaled signals have a cosine. -/
noncomputable def eigenscore (hA : A.IsSymm) (g : V → ℝ) (i : Fin (Fintype.card V)) : ℝ :=
  ⟪(normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace i, scaled A g⟫_ℝ /
    ‖scaled A g‖

/-- On a nonzero scaled signal, the signed eigenscore is the cosine of its angle with the
corresponding unit mode. The equality also agrees with Mathlib's angle convention at zero. -/
theorem eigenscore_eq_cos_angle (hA : A.IsSymm) (g : V → ℝ) (i : Fin (Fintype.card V)) :
    eigenscore A hA g i = Real.cos (InnerProductGeometry.angle (scaled A g)
      ((normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace i)) := by
  let b := (normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace
  change ⟪b i, scaled A g⟫_ℝ / _ = Real.cos (InnerProductGeometry.angle _ (b i))
  rw [InnerProductGeometry.cos_angle, b.orthonormal.1 i, mul_one, real_inner_comm]

/-- For a nonzero signal the squared eigenscores form a distribution on the modes. -/
theorem sum_eigenscore_sq (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) {g : V → ℝ} (hg : g ≠ 0) :
    ∑ i, eigenscore A hA g i ^ 2 = 1 := by
  simp only [eigenscore, div_pow, ← Finset.sum_div, OrthonormalBasis.sum_sq_inner_right]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (scaled_ne_zero A hd hg)))

/-- Expanding the Rayleigh quotient in the orthonormal eigenbasis gives the sum of eigenvalues
weighted by squared eigenscores. It is a weighted average for nonzero scaled signals. -/
theorem rayleigh_eq_sum_eigenscore (hA : A.IsSymm) (g : V → ℝ) :
    rayleigh A g = ∑ i, (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace i *
      eigenscore A hA g i ^ 2 := by
  have hex := MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm_eq_expansion
    (normalized_symmetric A hA) finrank_euclideanSpace (scaled A g)
  simp only [eigenscore, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  unfold rayleigh ContinuousLinearMap.rayleighQuotient
  congr 1
  simpa [MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm,
    ContinuousLinearMap.reApplyInnerSelf_apply] using hex

/-- For a positive-variance signal, the Laplacian score is an average of the eigenvalues.
The weights are the squared eigenscores of the degree-centered signal and sum to one. -/
theorem laplacianScore_decomposition (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) (g : V → ℝ)
    (hg : 0 < variance A g) :
    laplacianScore A g = some (∑ i,
      (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace i *
        eigenscore A hA (centered A g) i ^ 2) ∧
      ∑ i, eigenscore A hA (centered A g) i ^ 2 = 1 := by
  refine ⟨by simp [laplacianScore, hg, rayleigh_eq_sum_eigenscore A hA],
    sum_eigenscore_sq A hA hd ?_⟩
  intro h
  have hz : variance A g = 0 := by simp [variance, h]
  exact hg.ne' hz

/-- On any input vector, the normalized quadratic form evaluates the edge energy after division
by the square roots of the degrees (equation (5), before taking the quotient). -/
theorem normalized_quadratic (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (normalized A *ᵥ x) = edgeEnergy A (fun v => x v / √(degree A v)) := by
  rw [normalized, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, invSqrtDegree, diagonal_transpose, quadratic_eq_edgeEnergy A hA]
  congr 1
  funext v
  simp [mulVec_diagonal, div_eq_inv_mul]

omit [DecidableEq V] in
/-- The graph energy is nonnegative and at most twice the degree-weighted squared norm.
Both bounds are sharp: constants have zero energy, and alternating signs attain the upper
bound on a loopless bipartite graph. -/
theorem edgeEnergy_bounds (hA : A.IsSymm) (hw : ∀ u v, 0 ≤ A u v) (g : V → ℝ) :
    0 ≤ edgeEnergy A g ∧ edgeEnergy A g ≤ 2 * ∑ u, degree A u * g u ^ 2 := by
  have hs : (∑ u, ∑ v, A u v * g v ^ 2) = ∑ u, ∑ v, A u v * g u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hA.apply u v]
  have hr : (∑ u, ∑ v, A u v * g u ^ 2) = ∑ u, degree A u * g u ^ 2 := by
    simp [degree, Finset.sum_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left
      (show (g u - g v) ^ 2 ≤ 2 * (g u ^ 2 + g v ^ 2) by nlinarith [sq_nonneg (g u + g v)])
      (hw u v)
  simp_rw [mul_left_comm (A _ _) 2, mul_add (A _ _), ← Finset.mul_sum,
    Finset.sum_add_distrib] at h
  rw [hs, hr] at h
  refine ⟨div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hw u v) (sq_nonneg _)) (by norm_num), ?_⟩
  unfold edgeEnergy
  linarith

/-- Every eigenvalue of the symmetric normalized Laplacian of a nonnegatively weighted graph
of positive degrees lies in `[0,2]`, including when the graph is disconnected. -/
theorem eigenvalues_mem_Icc (hA : A.IsSymm) (hw : ∀ u v, 0 ≤ A u v) (hd : ∀ v, 0 < degree A v)
    (i : Fin (Fintype.card V)) :
    (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace i ∈ Set.Icc (0 : ℝ) 2 := by
  let hT := normalized_symmetric A hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let x := b i
  let lam := hT.eigenvalues finrank_euclideanSpace i
  let g := fun v => x v / √(degree A v)
  have hx : scaled A g = x := by
    ext v
    change √(degree A v) * (x v / √(degree A v)) = x v
    field_simp [(Real.sqrt_pos.mpr (hd v)).ne']
  have h1 : ‖x‖ = 1 := b.orthonormal.1 i
  have hden := norm_scaled_sq A (fun v => (hd v).le) g
  rw [hx, h1, one_pow] at hden
  have hmul : normalized A *ᵥ ⇑x = lam • ⇑x :=
    congrArg (WithLp.ofLp : EuclideanSpace ℝ V → (V → ℝ)) (hT.apply_eigenvectorBasis _ i)
  have hnum : edgeEnergy A g = lam := by
    rw [← normalized_quadratic A hA, hmul, dotProduct_smul, smul_eq_mul]
    have hn : ⇑x ⬝ᵥ ⇑x = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, h1, one_pow] using
        real_inner_self_eq_norm_sq x
    rw [hn, mul_one]
  have h := edgeEnergy_bounds A hA hw g
  simpa [hnum, ← hden] using h

/-- On a nonempty graph of positive degrees, zero occurs among the eigenvalues. The proof uses
the scaled constant, not a uniqueness assertion about the zero mode. -/
theorem exists_eigenvalue_zero [Nonempty V] (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) :
    ∃ i, (normalized_symmetric A hA).eigenvalues finrank_euclideanSpace i = 0 := by
  let hT := normalized_symmetric A hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let x := scaled A 1
  have hker : (normalized A).toEuclideanLin x = 0 :=
    congrArg (WithLp.toLp 2) (normalized_mulVec_scaled_one A hA hd)
  by_contra! hn
  have hz : b.repr x = 0 := by
    ext i
    have he := hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i
    rw [hker, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (hn i)
  exact scaled_ne_zero A hd (one_ne_zero : (1 : V → ℝ) ≠ 0) (b.repr.map_eq_zero_iff.mp hz)

/-- The actual matrix Rayleigh quotient of the combinatorial Laplacian has the unordered-edge
energy as numerator, without degree scaling in its denominator. -/
theorem combinatorial_rayleigh_eq (hA : A.IsSymm) (g : V → ℝ) :
    (laplacian A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (WithLp.toLp 2 g) =
      edgeEnergy A g / (g ⬝ᵥ g) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    ← real_inner_self_eq_norm_sq, ← quadratic_eq_edgeEnergy A hA]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, RCLike.re_to_real, Matrix.toLin'_apply]

/-- The normalized quotient at a vertex vector `x` uses differences of `x v / √dᵥ` along edges.
This equality of totalized expressions gives the Rayleigh quotient when `x ≠ 0`. -/
theorem normalized_rayleigh_eq (hA : A.IsSymm) (x : V → ℝ) :
    (normalized A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (WithLp.toLp 2 x) =
      edgeEnergy A (fun v => x v / √(degree A v)) / (x ⬝ᵥ x) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    ← real_inner_self_eq_norm_sq, ← normalized_quadratic A hA]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, RCLike.re_to_real, Matrix.toLin'_apply]

/-- Degree-scaling in the normalized Rayleigh quotient gives the generalized quotient of the
combinatorial Laplacian and the diagonal degree matrix. -/
theorem rayleigh_eq_degree_quotient (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = (g ⬝ᵥ (laplacian A *ᵥ g)) / (g ⬝ᵥ (diagonal (degree A) *ᵥ g)) := by
  rw [rayleigh_eq_dot A hd]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Adding a constant and multiplying by a nonzero scalar do not change a Laplacian score.
In particular, shrinking a nonconstant signal toward a constant need not increase its score. -/
theorem laplacianScore_affine [Nonempty V] (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v)
    (g : V → ℝ) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    laplacianScore A (fun v => a * g v + c) = laplacianScore A g := by
  let f := fun v => a * g v + c
  have hvol : 0 < ∑ v, degree A v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
  have hm : mean A f = a * mean A g + c := by
    simp only [f, mean, mul_add, mul_left_comm (degree A _) a, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
  have hc (v) : centered A f v = a * centered A g v := by
    simp only [centered, hm, f]
    ring
  have hv : variance A f = a ^ 2 * variance A g := by
    simp only [variance, hc, mul_pow, mul_left_comm (degree A _) (a ^ 2), Finset.mul_sum]
  have he : edgeEnergy A f = a ^ 2 * edgeEnergy A g := by
    have hdiff (u v) : f u - f v = a * (g u - g v) := by dsimp [f]; ring
    simp only [edgeEnergy, hdiff, mul_pow, mul_left_comm (A _ _) (a ^ 2), ← Finset.mul_sum,
      mul_div_assoc]
  change laplacianScore A f = _
  by_cases h : 0 < variance A g
  · have h' : 0 < variance A f := hv ▸ mul_pos (sq_pos_of_ne_zero ha) h
    rw [laplacianScore_eq A hA hd f h', laplacianScore_eq A hA hd g h, hv, he,
      mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  · have h' : ¬ 0 < variance A f := by
      rw [hv, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ha)]
      exact h
    simp [laplacianScore, h, h']

/-- The normalized eigen-equation on `D^(1/2) g` is exactly the generalized eigen-equation
`L g = t D g`. A nonzero `g` gives nonzero vectors on both sides of the change of coordinates. -/
theorem normalized_eigen_eq_iff (hd : ∀ v, 0 < degree A v) (g : V → ℝ) (t : ℝ) :
    normalized A *ᵥ ⇑(scaled A g) = t • ⇑(scaled A g) ↔
      laplacian A *ᵥ g = t • (diagonal (degree A) *ᵥ g) := by
  rw [normalized, ← Matrix.mulVec_mulVec, unscale_scaled A hd, ← Matrix.mulVec_mulVec]
  constructor <;> intro h <;> funext v <;> have hv := congrFun h v <;>
    simp only [invSqrtDegree, mulVec_diagonal, scaled, WithLp.ofLp_toLp, Pi.smul_apply,
      smul_eq_mul] at hv ⊢
  · calc (laplacian A *ᵥ g) v = √(degree A v) * ((√(degree A v))⁻¹ * (laplacian A *ᵥ g) v) := by
           field_simp [(Real.sqrt_pos.mpr (hd v)).ne']
         _ = t * (degree A v * g v) := by
           rw [hv]
           linear_combination (t * g v) * Real.sq_sqrt (hd v).le
  · rw [hv]
    field_simp [(Real.sqrt_pos.mpr (hd v)).ne']
    rw [Real.sq_sqrt (hd v).le]
    ring

end WeightedGraphSignal
