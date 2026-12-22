/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Embeddability of three-state circulant Markov matrices

An arbitrary generator is allowed. The spectrum of a three-state generator lies in a sector;
conversely the principal logarithm of a nontrivial Fourier mode supplies two nonnegative rates.
-/

namespace Matrix
namespace CirculantEmbedding

open ProbabilityTheory MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
open scoped Matrix.Norms.Operator ComplexConjugate Real

private abbrev I₃ := ZMod 3
private abbrev M (R : Type*) := Matrix I₃ I₃ R
private abbrev complexify (Q : M ℝ) : M ℂ := Q.map Complex.ofReal
private noncomputable abbrev mode (v : I₃ → ℝ) (j : I₃) :=
  circulantEigenvalue 3 (fun i ↦ (v i : ℂ)) j

private lemma sum3 {R : Type*} [AddCommMonoid R] (v : I₃ → R) :
    ∑ j, v j = v 0 + v 1 + v 2 := by
  exact Fin.sum_univ_three (fun i : Fin 3 ↦ v i)

private lemma det3 (A : M ℂ) : A.det = A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1
    - A 0 2 * A 1 1 * A 2 0 := det_fin_three A

private lemma exp_complexify (Q : M ℝ) : complexify (NormedSpace.exp Q) =
    NormedSpace.exp (complexify Q) := by
  let f : M ℝ →+* M ℂ := Complex.ofRealHom.mapMatrix
  apply NormedSpace.map_exp f _ Q
  change Continuous (fun X : M ℝ ↦ X.map Complex.ofReal)
  exact continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)

private lemma exp_eigen {P : M ℂ} {v : I₃ → ℂ} {z : ℂ} (h : P *ᵥ v = z • v) :
    NormedSpace.exp P *ᵥ v = Complex.exp z • v := by
  let X : Matrix I₃ Unit ℂ := replicateCol Unit v
  let B : Matrix Unit Unit ℂ := diagonal (fun _ ↦ z)
  have eq : P * X = X * B := by
    ext i j; change (P *ᵥ v) i = _; rw [h]; simp [X, B, mul_diagonal, mul_comm]
  have e := exp_mul_eq_mul_exp_of_mul_eq eq
  rw [show B = diagonal (fun _ ↦ z) from rfl, exp_diagonal] at e
  ext i; have k := congrFun (congrFun e i) ()
  change (NormedSpace.exp P *ᵥ v) i = (Complex.exp z) * v i
  change (NormedSpace.exp P *ᵥ v) i = _ at k
  simpa [X, mul_diagonal, Complex.exp_eq_exp_ℂ, mul_comm] using k

-- On a nonzero eigenspace of exp(P), restrict P itself and take a complex eigenvector there.
-- This gives a logarithm of the prescribed eigenvalue even when its multiplicity exceeds one.
private lemma lift_eigen (P : M ℂ) {l : ℂ} (hl : l ∈ spectrum ℂ (NormedSpace.exp P)) :
    ∃ z ∈ spectrum ℂ P, Complex.exp z = l := by
  let T := P.toLin'
  let S := (NormedSpace.exp P).toLin'
  let V := Module.End.eigenspace S l
  have nz : V ≠ ⊥ := Module.End.hasEigenvalue_iff.mp <|
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by simpa [S] using hl)
  have := Submodule.nontrivial_iff_ne_bot.mpr nz
  have comm : Commute T S := ((Commute.refl P).exp_right).map toLinAlgEquiv'
  have inv (x : I₃ → ℂ) (hx : x ∈ V) : T x ∈ V := by
    apply Module.End.mem_eigenspace_iff.mpr
    change (S * T) x = _; rw [← comm.eq]; change T (S x) = _
    rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T.restrict inv)
  obtain ⟨x, he, hx⟩ := hz.exists_hasEigenvector
  have eq : P *ᵥ x.val = z • x.val := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he)
  have hn : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  refine ⟨z, ?_, ?_⟩
  · rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr eq, hn⟩
  · have e := exp_eigen eq
    have f : NormedSpace.exp P *ᵥ x.val = l • x.val := Module.End.mem_eigenspace_iff.mp x.property
    exact smul_left_injective ℂ hn (e.symm.trans f)

-- The characteristic polynomial is z(z²+s z+p). The exit rates give s≥0, 0≤p≤s²/3.
private lemma rate_sector (Q : M ℝ) (hq : IsRateMatrix Q) {z : ℂ}
    (he : z ∈ spectrum ℂ (complexify Q)) : Real.sqrt 3 * |z.im| ≤ -z.re := by
  let a := Q 0 1; let b := Q 0 2; let c := Q 1 0
  let d := Q 1 2; let e := Q 2 0; let f := Q 2 1
  have ha : 0 ≤ a := hq.nonneg_of_ne (by decide : (0 : I₃) ≠ 1)
  have hb : 0 ≤ b := hq.nonneg_of_ne (by decide : (0 : I₃) ≠ 2)
  have hc : 0 ≤ c := hq.nonneg_of_ne (by decide : (1 : I₃) ≠ 0)
  have hd : 0 ≤ d := hq.nonneg_of_ne (by decide : (1 : I₃) ≠ 2)
  have hE : 0 ≤ e := hq.nonneg_of_ne (by decide : (2 : I₃) ≠ 0)
  have hf : 0 ≤ f := hq.nonneg_of_ne (by decide : (2 : I₃) ≠ 1)
  have d0 : Q 0 0 = -(a + b) := by
    have h := hq.sum_row 0; rw [sum3] at h; dsimp [a, b]; linarith
  have d1 : Q 1 1 = -(c + d) := by
    have h := hq.sum_row 1; rw [sum3] at h; dsimp [c, d]; linarith
  have d2 : Q 2 2 = -(e + f) := by
    have h := hq.sum_row 2; rw [sum3] at h; dsimp [e, f]; linarith
  let s := a + b + c + d + e + f
  let p := (a + b) * (c + d) + (c + d) * (e + f) + (e + f) * (a + b) - a * c - b * e - d * f
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hp : 0 ≤ p := by dsimp [p]; ring_nf; positivity
  have maxp : 3 * p ≤ s ^ 2 := by
    dsimp [s, p]; nlinarith [sq_nonneg ((a + b) - (c + d)), sq_nonneg ((c + d) - (e + f)),
      sq_nonneg ((a + b) - (e + f)), mul_nonneg ha hc, mul_nonneg hb hE, mul_nonneg hd hf]
  have det : (algebraMap ℂ (M ℂ) z - complexify Q).det = 0 := by
    simpa only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] using he
  have pol : z * (z ^ 2 + s * z + p) = 0 := by
    rw [det3] at det
    simp (config := { decide := true }) only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, complexify, map_apply, d0, d1, d2] at det
    norm_num at det; dsimp [s, p, a, b, c, d, e, f]; push_cast; linear_combination det
  rcases mul_eq_zero.mp pol with rfl | root
  · simp
  have r := congrArg Complex.re root; have i := congrArg Complex.im root
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at r
  simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at i
  by_cases zi : z.im = 0
  · rw [zi, abs_zero, mul_zero]; rw [zi] at r
    by_contra! bad; have pos : 0 < z.re := by linarith
    nlinarith [mul_nonneg hs pos.le]
  · have lin : (2 * z.re + s) * z.im = 0 := by linarith
    have xre := (mul_eq_zero.mp lin).resolve_right zi
    have root3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have lhs : (Real.sqrt 3 * |z.im|) ^ 2 ≤ (-z.re) ^ 2 := by
      rw [mul_pow, root3, sq_abs]; nlinarith [sq_nonneg (2 * z.re + s),
        show s ^ 2 = 4 * z.re ^ 2 by rw [show s = -2 * z.re by linarith]; ring]
    nlinarith [abs_nonneg z.im, mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg z.im)]

private lemma principal_bound (z : ℂ) : |(Complex.exp z).arg| ≤ |z.im| := by
  by_cases h : |z.im| < Real.pi
  · rw [Complex.arg_exp, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩]
  · exact (Complex.abs_arg_le_pi _).trans (le_of_not_gt h)

private lemma zeta_three : zeta 3 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have q : (2 * (Real.pi : ℂ) * Complex.I / (3 : ℕ)) =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [zeta, q, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

private lemma mode_formula (v : I₃ → ℝ) :
    mode v 1 = ⟨v 0 - (v 1 + v 2) / 2, Real.sqrt 3 * (v 2 - v 1) / 2⟩ ∧
    mode v 2 = conj (mode v 1) := by
  let ω := zeta 3
  have cube : ω ^ 3 = 1 := (zeta_isPrimitiveRoot (n := 3)).pow_eq_one
  have fourth : ω ^ 4 = ω := by rw [pow_succ, cube, one_mul]
  have ev (j : I₃) : mode v j = ∑ i : I₃, (v (-i) : ℂ) * ω ^ (i.val * j.val) := by
    have h := congrFun (circulant_mulVec_fourierVec (fun i ↦ (v i : ℂ)) j) 0
    simpa [mode, ω, Matrix.mulVec_apply_eq_sum, circulant_apply, fourierVec_apply] using h.symm
  have one : mode v 1 = v 0 + (v 2 : ℂ) * ω + (v 1 : ℂ) * ω ^ 2 := by
    rw [ev, sum3]; change (v 0 : ℂ) * ω ^ 0 + (v 2 : ℂ) * ω ^ 1 + (v 1 : ℂ) * ω ^ 2 = _; simp
  have two : mode v 2 = v 0 + (v 2 : ℂ) * ω ^ 2 + (v 1 : ℂ) * ω := by
    rw [ev, sum3]
    change (v 0 : ℂ) * ω ^ 0 + (v 2 : ℂ) * ω ^ 2 + (v 1 : ℂ) * ω ^ 4 = _; simp [fourth]
  have sq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have om : ω ^ 2 = conj ω := by
    apply Complex.ext <;> simp [ω, zeta_three, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith
  constructor <;> rw [one] <;> try rw [two]
  all_goals
    rw [om]; apply Complex.ext <;> simp [ω, zeta_three, Complex.mul_re, Complex.mul_im] <;> ring

private lemma rate (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsRateMatrix (circulant (![-(u + v), u, v] : I₃ → ℝ)) := by
  constructor
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [circulant_apply]
  · intro i; change ∑ j : Fin 3, ![-(u + v), u, v] (i - j) = 0
    fin_cases i <;> simp [Fin.sum_univ_succ]; ring

private lemma exp_iff_modes (q v : I₃ → ℝ) :
    NormedSpace.exp (circulant q) = circulant v ↔ ∀ j, Complex.exp (mode q j) = mode v j := by
  let F := fourierMatrix 3
  let G := fourierMatrixInv 3
  have prod (w : I₃ → ℝ) : complexify (circulant w) * F = F * diagonal (mode w) :=
    circulant_mul_fourierMatrix (n := 3) (fun i ↦ (w i : ℂ))
  have eq := exp_mul_eq_mul_exp_of_mul_eq (prod q)
  rw [exp_diagonal, ← exp_complexify] at eq
  constructor
  · intro h j; rw [h, prod] at eq
    have inv : G * F = 1 := mul_eq_one_comm.mp fourierMatrix_mul_inv
    have e := congrArg (G * ·) eq
    simp only [← Matrix.mul_assoc, inv, Matrix.one_mul] at e
    have t := congrFun (congrFun e j) j
    simpa [Complex.exp_eq_exp_ℂ] using t.symm
  · intro hj
    have H : NormedSpace.exp (mode q) = mode v := by
      funext j; simpa [Complex.exp_eq_exp_ℂ] using hj j
    rw [H, ← prod] at eq
    have e := congrArg (· * G) eq
    simp only [Matrix.mul_assoc, show F * G = 1 from fourierMatrix_mul_inv, Matrix.mul_one] at e
    ext i j; exact Complex.ofReal_injective (congrFun (congrFun e i) j)

end CirculantEmbedding

open ProbabilityTheory MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum CirculantEmbedding in
/-- **Embeddability of a three-state circulant Markov matrix.** Let $λ$ be its first nonconstant
Fourier eigenvalue. The matrix has a real Markov generator precisely when $λ≠0$ and
$\sqrt 3\,|\arg λ|\le-\log |λ|$. The argument is principal; the generator is unrestricted.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299, [DOI](https://doi.org/10.1016/j.laa.2020.02.016), read in
[arXiv:1903.08736v2, §5.1](https://arxiv.org/pdf/1903.08736v2#page=19). Corollary 5.2 (p. 19)
and Theorem 5.4 (p. 21) give the equivalence with a circulant generator and its parameter region.
The modulus and principal-argument criterion is derived here from the parametrization (19)–(20)
on p. 20. -/
public theorem circulant_three_embeddable_iff (v : ZMod 3 → ℝ)
    (hv : circulant v ∈ rowStochastic ℝ (ZMod 3)) :
    let l := circulantEigenvalue 3 (fun i ↦ (v i : ℂ)) 1
    (∃ Q : Matrix (ZMod 3) (ZMod 3) ℝ, IsRateMatrix Q ∧ NormedSpace.exp Q = circulant v) ↔
      l ≠ 0 ∧ Real.sqrt 3 * |l.arg| ≤ -Real.log ‖l‖ := by
  intro l
  constructor
  · rintro ⟨Q, hq, eq⟩
    have mem : l ∈ spectrum ℂ (complexify (circulant v)) := by
      rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := fourierVec 3 1)
      refine ⟨Module.End.mem_eigenspace_iff.mpr
        (circulant_mulVec_fourierVec (n := 3) (fun i ↦ (v i : ℂ)) 1), ?_⟩
      intro h; simpa [fourierVec] using congrFun h 0
    rw [← eq, exp_complexify] at mem
    obtain ⟨z, hz, he⟩ := lift_eigen _ mem
    rw [← he, Complex.norm_exp, Real.log_exp]
    exact ⟨Complex.exp_ne_zero _, (mul_le_mul_of_nonneg_left (principal_bound z)
      (Real.sqrt_nonneg _)).trans (rate_sector Q hq hz)⟩
  · rintro ⟨hn, bound⟩
    let r := Real.log ‖l‖; let t := l.arg; let k := Real.sqrt 3
    let a := (-r - k * t) / 3; let b := (-r + k * t) / 3
    have kt := abs_le.mp (show |k * t| ≤ -r by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
    have ha : 0 ≤ a := by dsimp [a]; linarith [kt.2]
    have hb : 0 ≤ b := by dsimp [b]; linarith [kt.1]
    let q : ZMod 3 → ℝ := ![-(a + b), a, b]
    refine ⟨circulant q, rate a b ha hb, (exp_iff_modes ..).mpr ?_⟩
    have first : mode q 1 = Complex.log l := by
      rw [(mode_formula q).1]; apply Complex.ext <;>
        simp [q, a, b, k, r, t, Complex.log_re, Complex.log_im]
      all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        congrArg (· * t) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]
    intro j
    have cases (i : I₃) : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert
    rcases cases j with rfl | rfl | rfl
    · have sum := sum_row_of_mem_rowStochastic hv 0
      rw [sum3] at sum; simp only [circulant_apply, zero_sub, neg_zero,
        show -(1 : I₃) = 2 by decide, show -(2 : I₃) = 1 by decide] at sum
      simp only [mode, circulantEigenvalue_zero, sum3]; simp [q]; norm_cast; linarith
    · exact first ▸ Complex.exp_log hn
    · rw [(mode_formula q).2, (mode_formula v).2, Complex.exp_conj, first, Complex.exp_log hn]

end Matrix
