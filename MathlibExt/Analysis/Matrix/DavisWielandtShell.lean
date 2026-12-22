/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import MathlibExt.Analysis.InnerProductSpace.NumericalRange
import MathlibExt.Analysis.InnerProductSpace.NormalOperator
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Davis–Wielandt shell detects normal matrices

The shell records both the numerical-range value and the squared length of the image of the
same unit vector. For a normal matrix these are convex averages of the lifted eigenvalues.
-/

namespace Matrix

open scoped InnerProductSpace ComplexConjugate

/-- **Davis–Wielandt shell.** For each unit vector $x$, record the pair $(x^*Ax,\|Ax\|^2)$.
The first coordinate uses the matrix numerical-range convention, linear in the second vector.

Source: C.-K. Li, Y.-T. Poon and N.-S. Sze, *Davis–Wielandt shells of operators*,
Operators and Matrices 2 (2008), 341–355,
[authors' galley, p. 2](https://faculty.sites.iastate.edu/ytpoon/files/inline-files/36.pdf#page=2).
-/
public def davisWielandtShell {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Set (ℂ × ℝ) := {p | ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
      (inner ℂ x (A.toEuclideanLin x), ‖A.toEuclideanLin x‖ ^ 2) = p}

/-- The first coordinate of the shell is the ordinary numerical range of the matrix.

Source: Li–Poon–Sze, *Davis–Wielandt shells of operators*,
[authors' galley, p. 2](https://faculty.sites.iastate.edu/ytpoon/files/inline-files/36.pdf#page=2).
-/
public theorem fst_image_davisWielandtShell {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Prod.fst '' davisWielandtShell A = MetaMathlibExt.numericalRange A := by
  ext z; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

namespace Shell

private noncomputable abbrev liftPoint (z : ℂ) : ℂ × ℝ := (z, ‖z‖ ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private noncomputable abbrev moment (T : E →ₗ[ℂ] E) (x : E) : ℂ × ℝ := (inner ℂ x (T x), ‖T x‖ ^ 2)
private noncomputable abbrev shell (T : E →ₗ[ℂ] E) : Set (ℂ × ℝ) :=
  {p | ∃ x, ‖x‖ = 1 ∧ moment T x = p}

-- Every probability distribution on an orthonormal eigenbasis is realized by one unit vector.
private lemma spectral_hull (T : E →ₗ[ℂ] E) (hn : IsStarNormal T) :
    shell T = convexHull ℝ (liftPoint '' spectrum ℂ T) := by
  classical
  obtain ⟨b, hb⟩ := ((LinearMap.isStarNormal_tfae_complex T).out 1 3).mp hn
  choose d hd using hb
  let c (x : E) := b.repr x
  have coord (x : E) (i) : c (T x) i = d i * c x i := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp [c, map_smul, fun j ↦ Module.End.mem_eigenspace_iff.mp (hd j).1, Pi.single_apply,
      mul_ite, mul_comm]
  have spec : spectrum ℂ T = Set.range d := by
    ext z; rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro he
      obtain ⟨x, hx, nx⟩ := he.exists_hasEigenvector
      have nz : ∃ i, c x i ≠ 0 := by
        by_contra! h; apply nx; apply b.repr.injective; ext i; simpa [c] using h i
      obtain ⟨i, hi⟩ := nz
      have h := coord x i; rw [Module.End.mem_eigenspace_iff.mp hx] at h
      change b.repr (z • x) i = d i * c x i at h
      rw [map_smul] at h
      exact ⟨i, (mul_right_cancel₀ hi h).symm⟩
    · rintro ⟨i, rfl⟩; exact Module.End.hasEigenvalue_of_hasEigenvector (hd i)
  rw [spec, ← Set.range_comp]
  have mass (x : E) : ∑ i, ‖c x i‖ ^ 2 = ‖x‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq _).symm.trans (by exact congrArg (· ^ 2) (b.repr.norm_map x))
  have avg (x : E) : moment T x = ∑ i, ‖c x i‖ ^ 2 • liftPoint (d i) := by
    apply Prod.ext
    · change inner ℂ x (T x) = _
      rw [← b.repr.inner_map_map]; change inner ℂ (c x) (c (T x)) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, Prod.fst_sum,
        Prod.smul_fst, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, liftPoint]
      apply Finset.sum_congr rfl; intro i _
      change c (T x) i * star (c x i) = (↑(‖c x i‖ ^ 2) : ℂ) * d i
      rw [coord, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, RCLike.star_def]
      ring
    · change ‖T x‖ ^ 2 = _
      rw [← mass]; simp only [Prod.snd_sum, Prod.smul_snd, liftPoint, smul_eq_mul, coord,
        norm_mul, mul_pow, mul_comm]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_convexHull_of_exists_fintype (fun i ↦ ‖c x i‖ ^ 2) (liftPoint ∘ d)
      (fun _ ↦ sq_nonneg _) (by rw [mass, hx, one_pow]) (fun i ↦ Set.mem_range_self i) (avg x).symm
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro _ ⟨s, w, hw, hw1, rfl⟩
    let v (i) : ℝ := if i ∈ s then w i else 0
    have v0 (i) : 0 ≤ v i := by by_cases h : i ∈ s <;> simp [v, h, hw]
    let x := b.repr.symm (WithLp.toLp 2 (fun i ↦ (Real.sqrt (v i) : ℂ)))
    have wts (i) : ‖c x i‖ ^ 2 = v i := by simp [c, x, Real.sq_sqrt (v0 i)]
    refine ⟨x, ?_, ?_⟩
    · have h := mass x; simp only [wts] at h
      have hv : ∑ i, v i = 1 := by simpa [v] using hw1
      rw [hv] at h; nlinarith [norm_nonneg x]
    · rw [avg, s.affineCombination_eq_linear_combination _ _ hw1]; simp [wts, v]

private noncomputable abbrev gap (μ : ℂ) (p : ℂ × ℝ) :=
  p.2 - 2 * (conj μ * p.1).re + ‖μ‖ ^ 2

-- At each lifted eigenvalue a finite spectral hull lies inside a cone of finite slope.
private lemma cone_bound (s : Set ℂ) (hs : s.Finite) (μ : ℂ) :
    ∃ C : ℝ, ∀ p ∈ convexHull ℝ (liftPoint '' s), ‖p.1 - μ‖ ≤ C * gap μ p := by
  classical
  let C := ∑ z ∈ hs.toFinset, ‖z - μ‖⁻¹
  refine ⟨C, fun p hp ↦ ?_⟩
  apply (convexHull_min (t := {p : ℂ × ℝ | ‖p.1 - μ‖ ≤ C * gap μ p}) ?_ ?_) hp
  · rintro _ ⟨z, hz, rfl⟩
    change ‖z - μ‖ ≤ C * gap μ (liftPoint z)
    have hg : gap μ (liftPoint z) = ‖z - μ‖ ^ 2 := by
      simp only [gap, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
    rw [hg]; by_cases hzμ : z = μ
    · simp [hzμ]
    · have pos := norm_pos_iff.mpr (sub_ne_zero.mpr hzμ)
      have h : ‖z - μ‖⁻¹ ≤ C := Finset.single_le_sum
        (fun i _ ↦ inv_nonneg.mpr (norm_nonneg (i - μ))) (hs.mem_toFinset.mpr hz)
      calc _ = ‖z - μ‖⁻¹ * ‖z - μ‖ ^ 2 := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · intro p hp q hq a b ha hb hab
    change ‖(a • p + b • q).1 - μ‖ ≤ C * gap μ (a • p + b • q)
    have fst : (a • p + b • q).1 - μ = a • (p.1 - μ) + b • (q.1 - μ) := by
      change a • p.1 + b • q.1 - μ = _
      rw [smul_sub, smul_sub]; have h : a • μ + b • μ = μ := by rw [← add_smul, hab, one_smul]
      calc _ = a • p.1 + b • q.1 - (a • μ + b • μ) := by rw [h]
           _ = _ := by abel
    have affine : gap μ (a • p + b • q) = a * gap μ p + b * gap μ q := by
      simp only [gap, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, mul_add,
        mul_smul_comm, Complex.add_re, Complex.smul_re, smul_eq_mul]
      linear_combination (‖μ‖ ^ 2) * (-hab)
    rw [fst, affine]
    calc _ ≤ ‖a • (p.1 - μ)‖ + ‖b • (q.1 - μ)‖ := norm_add_le _ _
         _ ≤ a * (C * gap μ p) + b * (C * gap μ q) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
              exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
         _ = _ := by ring

private lemma all_bound (T : E →ₗ[ℂ] E)
    (inc : shell T ⊆ convexHull ℝ (liftPoint '' spectrum ℂ T)) (μ : ℂ) :
    ∃ C : ℝ, ∀ y : E, ‖inner ℂ y (T y - μ • y)‖ ≤ C * ‖T y - μ • y‖ ^ 2 := by
  obtain ⟨C, hC⟩ := cone_bound _ (Module.End.finite_spectrum T) μ
  have unit (x : E) (hx : ‖x‖ = 1) : ‖inner ℂ x (T x - μ • x)‖ ≤ C * ‖T x - μ • x‖ ^ 2 := by
    have h := hC (moment T x) (inc ⟨x, hx, rfl⟩)
    change ‖inner ℂ x (T x) - μ‖ ≤ C * (‖T x‖ ^ 2 - 2 * (conj μ * inner ℂ x (T x)).re + _) at h
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hx, mul_one]
    have hr : inner ℂ (T x) x = conj (inner ℂ x (T x)) := (inner_conj_symm (T x) x).symm
    have e : (μ * inner ℂ (T x) x).re = (conj μ * inner ℂ x (T x)).re := by
      rw [hr]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one,
      RCLike.re_eq_complex_re, e] using h
  refine ⟨C, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  let r : ℂ := (‖y‖ : ℂ)⁻¹
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hy))
  have h := unit (r • y) (norm_smul_inv_norm hy)
  rw [map_smul, smul_comm μ r, ← smul_sub, inner_smul_left, inner_smul_right, norm_mul,
    norm_mul, RCLike.norm_conj, norm_smul, mul_pow] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp (by linarith only [h])

-- Adding arbitrary multiples of a kernel vector leaves the shifted image unchanged. The cone
-- estimate forces that vector to be orthogonal to the entire shifted range.
private lemma reducing (T : E →ₗ[ℂ] E) (inc : shell T ⊆ convexHull ℝ (liftPoint '' spectrum ℂ T))
    (μ : ℂ) {x : E} (hx : T x = μ • x) : LinearMap.adjoint T x = conj μ • x := by
  obtain ⟨C, bound⟩ := all_bound T inc μ
  apply ext_inner_right ℂ; intro y
  let v := T y - μ • y
  have shift (t : ℂ) : T (y + t • x) - μ • (y + t • x) = v := by
    simp [v, hx, map_add, map_smul, smul_add, smul_comm μ t]
  have bounded (t : ℂ) : ‖conj t * inner ℂ x v‖ ≤ C * ‖v‖ ^ 2 + ‖inner ℂ y v‖ := by
    have h := bound (y + t • x); rw [shift, inner_add_left, inner_smul_left] at h
    calc _ = ‖(inner ℂ y v + conj t * inner ℂ x v) - inner ℂ y v‖ := by abel_nf
         _ ≤ _ := (norm_sub_le ..).trans (add_le_add_left h _)
  have orth : inner ℂ x v = 0 := by
    by_contra hn
    let M := C * ‖v‖ ^ 2 + ‖inner ℂ y v‖
    obtain ⟨t, ht⟩ := exists_nat_gt (M / ‖inner ℂ x v‖)
    have h := bounded (t : ℂ)
    rw [norm_mul, Complex.norm_conj, Complex.norm_natCast] at h
    exact (not_lt_of_ge h) ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp ht)
  rw [LinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_conj]
  simpa [v, inner_sub_right, inner_smul_right, sub_eq_zero] using orth

private lemma normal_of_contained (T : E →ₗ[ℂ] E)
    (inc : shell T ⊆ convexHull ℝ (liftPoint '' spectrum ℂ T)) : IsStarNormal T := by
  let S := ⨆ μ, Module.End.eigenspace T μ
  have inv (v : E) (hv : v ∈ Sᗮ) : T v ∈ Sᗮ := by
    change v ∈ (⨆ μ, Module.End.eigenspace T μ)ᗮ at hv
    change T v ∈ (⨆ μ, Module.End.eigenspace T μ)ᗮ
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    apply T.iInf_invariant _ v hv
    intro μ y hy x hx
    rw [← LinearMap.adjoint_inner_left, reducing T inc μ (Module.End.mem_eigenspace_iff.mp hx),
      inner_smul_left, hy x hx, mul_zero]
  have top : S = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    by_contra hn
    have := Submodule.nontrivial_iff_ne_bot.mpr hn
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict inv)
    apply Module.End.hasEigenvalue_iff.mp hμ
    exact Module.End.eigenspace_restrict_eq_bot inv
      ((Submodule.isOrtho_orthogonal_right S).mono_left (le_iSup _ μ)).disjoint
  let D := star T * T - T * star T
  have all : S ≤ D.ker := by
    refine iSup_le fun μ x hx ↦ ?_
    have he := Module.End.mem_eigenspace_iff.mp hx
    have ha := reducing T inc μ he
    change LinearMap.adjoint T (T x) - T (LinearMap.adjoint T x) = 0
    rw [he, ha, map_smul, map_smul, he, ha, smul_comm]; simp
  refine ⟨?_⟩; ext x
  have h := all (show x ∈ S by rw [top]; trivial)
  exact sub_eq_zero.mp (show (star T * T) x - (T * star T) x = 0 from h)

end Shell

/-- **The Davis–Wielandt shell characterizes normality.** A finite complex matrix is normal
exactly when its shell is the real convex hull of the points $(λ,|λ|^2)$ over its spectrum.

Source: C.-K. Li, Y.-T. Poon and N.-S. Sze, *Davis–Wielandt shells of operators*, Operators and
Matrices 2 (2008), 341–355,
[authors' galley, p. 2](https://faculty.sites.iastate.edu/ytpoon/files/inline-files/36.pdf#page=2).
They characterize finite-dimensional normality by a polyhedral shell and give unitary invariance
and the direct-sum formula in Theorem 2.1(c,e). The stated spectral-hull equivalence is derived
here, including the empty matrix. -/
public theorem davisWielandtShell_eq_convexHull_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : davisWielandtShell A =
      convexHull ℝ ((fun z : ℂ ↦ (z, ‖z‖ ^ 2)) '' spectrum ℂ A) ↔ IsStarNormal A := by
  let L := (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι ℂ)).symm
  have spec := AlgEquiv.spectrum_eq L.toAlgEquiv A
  have normal : IsStarNormal (L A) ↔ IsStarNormal A := by
    simp only [isStarNormal_iff, commute_iff_eq]
    rw [← map_star L, ← map_mul L, ← map_mul L]; exact L.injective.eq_iff
  change Shell.shell (L A) = convexHull ℝ (Shell.liftPoint '' spectrum ℂ A) ↔ _
  rw [← spec, ← normal]; exact ⟨fun h ↦ Shell.normal_of_contained _ h.le, Shell.spectral_hull _⟩

end Matrix
