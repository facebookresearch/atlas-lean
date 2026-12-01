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

/-- On a finite vertex set, the degree at `u` is the row sum `dᵤ = ∑ v, A u v` of the real
adjacency matrix. -/
noncomputable def degree (u : V) : ℝ := ∑ v, A u v

/-- The combinatorial Laplacian is `L = D − A`, where `D` is diagonal with the row sums of `A`
on its diagonal. -/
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

/-- Half the sum of `A u v * (g u − g v)²` over all ordered vertex pairs. For symmetric
adjacency this counts each unordered edge once; diagonal entries contribute zero. -/
noncomputable def edgeEnergy (g : V → ℝ) : ℝ :=
  (∑ u, ∑ v, A u v * (g u - g v) ^ 2) / 2

/-- For symmetric real adjacency `A`, the quadratic form `gᵀ(D − A)g` equals half the sum of `A
u v * (g u − g v)²` over all ordered vertex pairs. -/
theorem quadratic_eq_edgeEnergy (hA : A.IsSymm) (g : V → ℝ) :
    g ⬝ᵥ (laplacian A *ᵥ g) = edgeEnergy A g := by
  rw [laplacian_eq_endpoint A hA, EndpointMapMultigraph.dotProduct_mulVec_laplacian,
    Fintype.sum_prod_type, edgeEnergy]
  simp_rw [Finset.sum_div, div_mul_eq_mul_div]

/-- The diagonal matrix with entries `1 / √dᵥ`. For positive degrees it is the inverse square
root of the degree matrix; a zero or negative degree gives a zero entry under real totalization. -/
noncomputable def invSqrtDegree : Matrix V V ℝ := diagonal fun v => (√(degree A v))⁻¹

/-- The matrix `S (D − A) S`, with `S` diagonal and `Sᵥᵥ = 1 / √dᵥ`. For symmetric adjacency and
positive degrees this is the symmetrically normalized graph Laplacian. -/
noncomputable def normalized : Matrix V V ℝ := invSqrtDegree A * laplacian A * invSqrtDegree A

/-- The matrix `diag(v ↦ 1 / dᵥ) (D − A)`. For nonnegative adjacency weights and positive
degrees it is the random-walk Laplacian; a zero degree gives a zero row under real division. -/
noncomputable def randomWalk : Matrix V V ℝ := diagonal (fun v => (degree A v)⁻¹) * laplacian A

/-- On a finite vertex set, the Euclidean vector with coordinates `√dᵥ * g v`, where `dᵥ` is the
row sum at vertex `v`. -/
noncomputable def scaled (g : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v => √(degree A v) * g v

/-- If every row sum of `A` is positive, the normalized matrix equals `I − S A S`, where `S` is
diagonal with entries `1 / √dᵥ`. -/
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

/-- If every degree is positive, the random-walk Laplacian equals `I − D⁻¹ A`, where `D` is the
diagonal degree matrix. -/
theorem randomWalk_eq_sub (hd : ∀ v, 0 < degree A v) :
    randomWalk A = 1 - diagonal (fun v => (degree A v)⁻¹) * A := by
  rw [randomWalk, laplacian, Matrix.mul_sub, diagonal_mul_diagonal, ← diagonal_one]
  congr 2
  funext v
  exact inv_mul_cancel₀ (hd v).ne'

/-- For symmetric real adjacency `A`, its normalized Laplacian acts as a symmetric linear map on
Euclidean signals. -/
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
/-- For nonnegative degrees, the squared norm of the scaled signal `D^(1/2) g` is the weighted
sum `∑ v, dᵥ * (g v)²`. -/
theorem norm_scaled_sq (hd : ∀ v, 0 ≤ degree A v) (g : V → ℝ) :
    ‖scaled A g‖ ^ 2 = ∑ v, degree A v * g v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scaled, EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp only [dotProduct, ← sq, mul_pow, Real.sq_sqrt (hd _)]

/-- If all degrees are positive, the normalized quadratic form at `D^(1/2) g` equals the
combinatorial quadratic form `gᵀ(D − A)g`. For symmetric adjacency `quadratic_eq_edgeEnergy`
also identifies this value with the edge energy. -/
theorem scaled_quadratic (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    ⇑(scaled A g) ⬝ᵥ (normalized A *ᵥ ⇑(scaled A g)) = g ⬝ᵥ (laplacian A *ᵥ g) := by
  rw [normalized, ← Matrix.mulVec_mulVec, unscale_scaled A hd, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, invSqrtDegree, diagonal_transpose]
  rw [← invSqrtDegree, unscale_scaled A hd]

/-- For symmetric adjacency on a finite vertex set with positive degrees, the normalized
Laplacian annihilates `D^(1/2) 1`. The kernel need not be one-dimensional. -/
theorem normalized_mulVec_scaled_one (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) :
    normalized A *ᵥ ⇑(scaled A 1) = 0 := by
  rw [normalized, ← Matrix.mulVec_mulVec, unscale_scaled A hd, ← Matrix.mulVec_mulVec,
    laplacian_eq_endpoint A hA, EndpointMapMultigraph.laplacian_mulVec_one, Matrix.mulVec_zero]

/-- On a finite vertex set, the degree-weighted mean is `(∑ v, dᵥ * g v) / (∑ v, dᵥ)`. The
denominator is positive for a nonempty vertex set with positive degrees; division returns zero
when the denominator is zero. -/
noncomputable def mean (g : V → ℝ) : ℝ := (∑ v, degree A v * g v) / ∑ v, degree A v

/-- On a finite vertex set, the centered signal takes the value `g v − mean A g` at each vertex
`v`, subtracting the same degree-weighted mean at every vertex. -/
noncomputable def centered (g : V → ℝ) (v : V) : ℝ := g v - mean A g

/-- On a finite vertex set, the unnormalized degree-weighted variance is
`∑ v, dᵥ * (g v − mean A g)²`, with no division by the total degree. -/
noncomputable def variance (g : V → ℝ) : ℝ := ∑ v, degree A v * centered A g v ^ 2

omit [DecidableEq V] in
/-- On a finite nonempty vertex set with positive degrees, the scaled, degree-centered signal is
orthogonal to the scaled constant vector `D^(1/2) 1`. -/
theorem inner_scaled_centered_one [Nonempty V] (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    ⟪scaled A (centered A g), scaled A 1⟫_ℝ = 0 := by
  have hvol : 0 < ∑ v, degree A v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
  simp only [scaled, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Pi.one_apply,
    mul_one, ← mul_assoc, Real.mul_self_sqrt (hd _).le, centered, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, mean]
  field_simp
  ring

omit [DecidableEq V] in
/-- On a finite nonempty vertex set with positive degrees, the degree-weighted variance is zero
if and only if there is one constant value of the signal on all vertices. -/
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
division totalizes the formula at zero; the Rayleigh quotient of a signal refers to `g ≠ 0` on a
finite graph with positive degrees. -/
noncomputable def rayleigh (g : V → ℝ) : ℝ :=
  (normalized A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (scaled A g)

private theorem rayleigh_eq_dot (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = (g ⬝ᵥ (laplacian A *ᵥ g)) / ∑ v, degree A v * g v ^ 2 := by
  rw [rayleigh, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    norm_scaled_sq A (fun v => (hd v).le), ← scaled_quadratic A hd]
  congr 1

/-- For symmetric adjacency with positive degrees, the normalized Rayleigh quotient at `D^(1/2)
g` is `edgeEnergy A g / (∑ v, dᵥ * (g v)²)`. This is a Rayleigh quotient for `g ≠ 0`; at the
zero signal the equality uses totalized division. -/
theorem rayleigh_eq_edgeEnergy (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = edgeEnergy A g / ∑ v, degree A v * g v ^ 2 := by
  rw [rayleigh_eq_dot A hd, quadratic_eq_edgeEnergy A hA]

/-- On a finite vertex set, a signal with positive degree-weighted variance has Laplacian score
`some` of the normalized Rayleigh quotient of the degree-centered signal after degree scaling.
When the variance is nonpositive the result is `none`, not a score of zero. -/
noncomputable def laplacianScore (g : V → ℝ) : Option ℝ :=
  if 0 < variance A g then some (rayleigh A (centered A g)) else none

/-- For symmetric adjacency on a finite vertex set with positive degrees, and a signal of
positive degree-weighted variance, the Laplacian score is
`some (edgeEnergy A g / variance A g)`. The energy uses the original signal, not its centered
version. -/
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

/-- For symmetric adjacency on a finite vertex set, the signed eigenscore is the inner product
of the scaled signal `D^(1/2) g` with unit mode `i` of the normalized Laplacian divided by the
scaled signal's norm. The orthonormal basis is indexed by decreasing eigenvalue. A zero scaled
signal gives zero by totalized division, not a geometric alignment. -/
noncomputable def eigenscore (hA : A.IsSymm) (g : V → ℝ) (i : Fin (Fintype.card V)) : ℝ :=
  ⟪(normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace i, scaled A g⟫_ℝ /
    ‖scaled A g‖

/-- For symmetric adjacency on a finite vertex set, the signed eigenscore equals the cosine of
the angle between `D^(1/2) g` and the corresponding unit eigenvector. At a zero scaled signal
the equality uses the totalized angle and quotient conventions. -/
theorem eigenscore_eq_cos_angle (hA : A.IsSymm) (g : V → ℝ) (i : Fin (Fintype.card V)) :
    eigenscore A hA g i = Real.cos (InnerProductGeometry.angle (scaled A g)
      ((normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace i)) := by
  let b := (normalized_symmetric A hA).eigenvectorBasis finrank_euclideanSpace
  change ⟪b i, scaled A g⟫_ℝ / _ = Real.cos (InnerProductGeometry.angle _ (b i))
  rw [InnerProductGeometry.cos_angle, b.orthonormal.1 i, mul_one, real_inner_comm]

/-- For symmetric adjacency on a finite vertex set with positive degrees and a nonzero signal
`g`, the squared eigenscores sum to one over all modes of the normalized Laplacian. -/
theorem sum_eigenscore_sq (hA : A.IsSymm) (hd : ∀ v, 0 < degree A v) {g : V → ℝ} (hg : g ≠ 0) :
    ∑ i, eigenscore A hA g i ^ 2 = 1 := by
  simp only [eigenscore, div_pow, ← Finset.sum_div, OrthonormalBasis.sum_sq_inner_right]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (scaled_ne_zero A hd hg)))

/-- For symmetric adjacency on a finite vertex set, the normalized Rayleigh quotient at the
scaled signal equals `∑ i, λᵢ * eigenscoreᵢ(g)²`. The weights form a distribution for positive
degrees and a nonzero signal by `sum_eigenscore_sq`; at a zero scaled signal the equality is
totalized. -/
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

/-- For symmetric adjacency on a finite vertex set with positive degrees, and a signal of
positive degree-weighted variance, the Laplacian score is `some` of an average of the normalized
Laplacian's eigenvalues. The weights are the squared eigenscores of the degree-centered signal
and sum to one. -/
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

/-- For symmetric adjacency, the normalized quadratic form `xᵀ N x` equals the edge energy of
the signal `v ↦ x v / √dᵥ`. This algebraic identity uses totalized division, including when a
degree is zero. -/
theorem normalized_quadratic (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ (normalized A *ᵥ x) = edgeEnergy A (fun v => x v / √(degree A v)) := by
  rw [normalized, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, invSqrtDegree, diagonal_transpose, quadratic_eq_edgeEnergy A hA]
  congr 1
  funext v
  simp [mulVec_diagonal, div_eq_inv_mul]

omit [DecidableEq V] in
/-- For symmetric adjacency with nonnegative weights, the edge energy of any signal `g` lies
between zero and `2 * ∑ v, dᵥ * (g v)²`, inclusive. -/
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

/-- For symmetric adjacency on a finite vertex set with nonnegative weights and positive
degrees, every eigenvalue of the normalized Laplacian lies in `[0,2]`. The graph need not be
connected. -/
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

/-- For symmetric adjacency on a finite nonempty vertex set with positive degrees, zero occurs
among the eigenvalues of the normalized Laplacian. This does not assert that the zero mode is
unique. -/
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

/-- For symmetric adjacency, the Rayleigh quotient of `D − A` at `g` is `edgeEnergy A g /
(gᵀg)`. The denominator uses the unscaled signal; at `g = 0` the equality uses totalized
division. -/
theorem combinatorial_rayleigh_eq (hA : A.IsSymm) (g : V → ℝ) :
    (laplacian A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (WithLp.toLp 2 g) =
      edgeEnergy A g / (g ⬝ᵥ g) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    ← real_inner_self_eq_norm_sq, ← quadratic_eq_edgeEnergy A hA]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, RCLike.re_to_real, Matrix.toLin'_apply]

/-- For symmetric adjacency, the Rayleigh quotient of the normalized Laplacian at `x` equals the
edge energy of `v ↦ x v / √dᵥ` divided by `xᵀx`. The equality uses totalized division if a
degree or the signal norm is zero. -/
theorem normalized_rayleigh_eq (hA : A.IsSymm) (x : V → ℝ) :
    (normalized A).toEuclideanLin.toContinuousLinearMap.rayleighQuotient (WithLp.toLp 2 x) =
      edgeEnergy A (fun v => x v / √(degree A v)) / (x ⬝ᵥ x) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    ← real_inner_self_eq_norm_sq, ← normalized_quadratic A hA]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_toLp,
    EuclideanSpace.inner_toLp_toLp, star_trivial, RCLike.re_to_real, Matrix.toLin'_apply]

/-- If all degrees are positive, the normalized Rayleigh quotient at `D^(1/2) g` equals `gᵀ(D −
A)g / (gᵀDg)`. The identity also holds at the zero signal using totalized division. -/
theorem rayleigh_eq_degree_quotient (hd : ∀ v, 0 < degree A v) (g : V → ℝ) :
    rayleigh A g = (g ⬝ᵥ (laplacian A *ᵥ g)) / (g ⬝ᵥ (diagonal (degree A) *ᵥ g)) := by
  rw [rayleigh_eq_dot A hd]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- For symmetric adjacency on a finite nonempty vertex set with positive degrees, replacing
`g v` by `a * g v + c` for constants `a ≠ 0` and `c` preserves the Laplacian score, including
`none`. -/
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

/-- If all degrees are positive, the scaled signal satisfies `N (D^(1/2) g) = t D^(1/2) g` for
the normalized Laplacian `N` if and only if `(D − A) g = t D g` for the original signal. -/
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
