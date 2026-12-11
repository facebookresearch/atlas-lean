/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining

/-!
# Stability is preserved by exact sampling

A square matrix over `ℝ` or `ℂ` is Hurwitz (every complex eigenvalue has negative real
part) if and only if its exact sampled matrix at any positive period is convergent
(every complex eigenvalue has modulus less than one). Eigenvalues are taken in `ℂ`
after the canonical embedding.

## Main results

* `Matrix.IsHurwitzRCLike`: a square matrix over an `RCLike` field is Hurwitz when every
  complex eigenvalue has negative real part.
* `Matrix.IsConvergentRCLike`: a square matrix over an `RCLike` field is convergent when
  every complex eigenvalue has modulus less than one.
* `WantedExt.Analysis.ExactSamplingWanted.isHurwitz_iff_isConvergent_exp`: a square
  matrix over `ℝ` or `ℂ` is Hurwitz if and only if its exact sampled matrix at any
  positive period is convergent. The proof shows the matrix exponential is a polynomial
  in the matrix (Cayley-Hamilton reduction of the Taylor partial sums, using that a
  finite-dimensional range is closed), applies the polynomial spectral mapping theorem,
  and identifies the polynomial with the scalar exponential on eigenvalues via
  eigenvectors.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Appendix A.3,
Lemma/Exercise A.3.2 and its spectral-mapping consequence (pp. 453-454), Section 3.4,
proof of Theorem 4 (p. 102), and Appendix C.5, Proposition C.5.1 (pp. 491-492).
-/

@[expose] public section

open Polynomial Filter

open scoped BigOperators
open scoped Polynomial
open scoped Topology

namespace Matrix

def IsHurwitzRCLike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (RCLike.map 𝕜 ℂ)), μ.re < 0

def IsConvergentRCLike {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (RCLike.map 𝕜 ℂ)), ‖μ‖ < 1

end Matrix

namespace WantedExt.Analysis.ExactSamplingWanted

private theorem phi_map_mul {𝕜 : Type*} [RCLike 𝕜] (a b : 𝕜) :
    RCLike.map 𝕜 ℂ (a * b) = RCLike.map 𝕜 ℂ a * RCLike.map 𝕜 ℂ b := by
  have hI : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  simp only [RCLike.map_apply, RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_add,
    RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.I_to_complex]
  ring_nf
  rw [hI]
  ring

private theorem phi_map_one {𝕜 : Type*} [RCLike 𝕜] : RCLike.map 𝕜 ℂ 1 = 1 := by
  simp [RCLike.map_apply]

private theorem phi_continuous {𝕜 : Type*} [RCLike 𝕜] : Continuous (RCLike.map 𝕜 ℂ) :=
  LinearMap.continuous_of_finiteDimensional _

private noncomputable def φ {𝕜 : Type*} [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun := ⇑(RCLike.map 𝕜 ℂ)
  map_one' := phi_map_one
  map_mul' := phi_map_mul
  map_zero' := map_zero _
  map_add' := fun a b => map_add _ a b

private theorem phi_mapMatrix_continuous {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] :
    Continuous ⇑((φ : 𝕜 →+* ℂ).mapMatrix : Matrix n n 𝕜 →+* Matrix n n ℂ) := by
  refine continuous_pi_iff.mpr fun i => continuous_pi_iff.mpr fun j => ?_
  exact phi_continuous.comp ((continuous_apply j).comp (continuous_apply i))

private theorem matrix_map_smul_real {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    (T : ℝ) (A : Matrix n n 𝕜) :
    (T • A).map (RCLike.map 𝕜 ℂ) = T • A.map (RCLike.map 𝕜 ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]

open scoped Matrix.Norms.Operator in
private theorem matrix_map_exp {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n 𝕜) :
    (NormedSpace.exp M).map (RCLike.map 𝕜 ℂ)
      = NormedSpace.exp (M.map (RCLike.map 𝕜 ℂ)) := by
  have h := NormedSpace.map_exp
    ((φ : 𝕜 →+* ℂ).mapMatrix : Matrix n n 𝕜 →+* Matrix n n ℂ)
    phi_mapMatrix_continuous M
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
  exact h

private def polyEvalLin {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (Fin (Fintype.card n) → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun c := ∑ j : Fin (Fintype.card n), c j • M ^ (j : ℕ)
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact smul_assoc _ _ _

private theorem polyEvalLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (c : Fin (Fintype.card n) → ℂ) :
    polyEvalLin M c = ∑ j : Fin (Fintype.card n), c j • M ^ (j : ℕ) := rfl

private noncomputable def taylorPoly (N : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range N, monomial k (((k.factorial : ℕ) : ℂ)⁻¹)

private theorem aeval_taylorPoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (N : ℕ) :
    aeval M (taylorPoly N)
      = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • M ^ k := by
  simp only [taylorPoly, map_sum, aeval_monomial]
  apply Finset.sum_congr rfl
  intro k _
  rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]

private noncomputable def credPoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (N : ℕ) : ℂ[X] :=
  Polynomial.modByMonic (taylorPoly N) M.charpoly

private theorem aeval_credPoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (N : ℕ) :
    aeval M (credPoly M N)
      = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • M ^ k := by
  rw [credPoly, ← Matrix.aeval_eq_aeval_mod_charpoly, aeval_taylorPoly]

private theorem credPoly_natDegree_lt {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n ℂ) (N : ℕ) :
    (credPoly M N).natDegree < Fintype.card n := by
  by_cases h0 : credPoly M N = 0
  · rw [h0, natDegree_zero]
    exact Fintype.card_pos
  · change (Polynomial.modByMonic (taylorPoly N) M.charpoly).natDegree < _
    have hdeg := Polynomial.degree_modByMonic_lt (taylorPoly N) (Matrix.charpoly_monic M)
    have hlt := Polynomial.natDegree_lt_natDegree h0 hdeg
    rwa [Matrix.charpoly_natDegree_eq_dim] at hlt

private theorem aeval_credPoly_mem_range {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n ℂ) (N : ℕ) :
    aeval M (credPoly M N) ∈ LinearMap.range (polyEvalLin M) := by
  refine ⟨fun j : Fin (Fintype.card n) => (credPoly M N).coeff (j : ℕ), ?_⟩
  rw [polyEvalLin_apply,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (credPoly M N).coeff i • M ^ i) _,
    ← Polynomial.aeval_eq_sum_range' (credPoly_natDegree_lt M N) M]

open scoped Matrix.Norms.Operator in
private theorem exp_mem_range {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℂ) :
    NormedSpace.exp M ∈ LinearMap.range (polyEvalLin M) := by
  have hTend : Tendsto (fun N : ℕ => aeval M (credPoly M N)) atTop
      (𝓝 (NormedSpace.exp M)) := by
    have hH := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
    have hlim := hH.tendsto_sum_nat
    have hfun : (fun N : ℕ => aeval M (credPoly M N))
        = (fun N : ℕ => ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • M ^ k) :=
      funext (fun N => aeval_credPoly M N)
    rw [hfun]
    exact hlim
  have hclosed : IsClosed (LinearMap.range (polyEvalLin M) : Set (Matrix n n ℂ)) :=
    Submodule.isClosed_of_finiteDimensional _
  exact hclosed.mem_of_tendsto hTend
    (Filter.Eventually.of_forall (aeval_credPoly_mem_range M))

private theorem exists_aeval_eq_exp {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n ℂ) : ∃ p : ℂ[X], aeval M p = NormedSpace.exp M := by
  obtain ⟨c, hc⟩ := exp_mem_range M
  refine ⟨∑ j : Fin (Fintype.card n), monomial (j : ℕ) (c j), ?_⟩
  rw [map_sum, ← hc, polyEvalLin_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]

open scoped Matrix in
private theorem spectrum_mem_to_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (μ : ℂ) (hμ : μ ∈ spectrum ℂ M) :
    ∃ v : n → ℂ, Module.End.HasEigenvector (Matrix.toLin' M) μ v := by
  rw [← Matrix.spectrum_toLin'] at hμ
  have hEig := Module.End.HasEigenvalue.of_mem_spectrum hμ
  obtain ⟨v, hvmem, hvne⟩ := (Submodule.ne_bot_iff _).mp hEig
  exact ⟨v, hvmem, hvne⟩

open scoped Matrix in
private theorem exp_mulVec_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v : n → ℂ) (μ : ℂ) (h : M *ᵥ v = μ • v) :
    (NormedSpace.exp M) *ᵥ v = (Complex.exp μ) • v := by
  set X : Matrix n Unit ℂ := Matrix.of fun i _ => v i with hX
  set B : Matrix Unit Unit ℂ := Matrix.diagonal fun _ => μ with hBdef
  have hInter : M * X = X * B := by
    ext i u
    have hL : (M * X) i u = ∑ j, M i j * v j := by
      simp [Matrix.mul_apply, hX, Matrix.of_apply]
    have hR : (X * B) i u = v i * μ := by
      simp [Matrix.mul_apply, hX, hBdef, Matrix.of_apply]
    rw [hL, hR]
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [mul_comm (v i) μ]
    exact hi
  have hExp := Matrix.exp_mul_eq_mul_exp_of_mul_eq hInter
  have hB : NormedSpace.exp B = fun _ _ => Complex.exp μ := by
    rw [hBdef, Matrix.exp_diagonal]
    ext u w
    by_cases h : u = w
    · subst h
      rw [Matrix.diagonal_apply_eq, Pi.coe_exp]
      exact (congrFun Complex.exp_eq_exp_ℂ μ).symm
    · exact absurd (Subsingleton.elim u w) h
  ext i
  have hcol := congrFun (congrFun hExp i) ()
  simp only [Matrix.mul_apply, hX, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul] at hcol ⊢
  rw [hB] at hcol
  simp only [] at hcol
  rw [hcol]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  exact mul_comm _ _

open scoped Matrix in
private theorem aeval_eq_complex_exp_on_spectrum {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (M : Matrix n n ℂ) (p : ℂ[X])
    (hp : aeval M p = NormedSpace.exp M) (μ : ℂ) (hμ : μ ∈ spectrum ℂ M) :
    eval μ p = Complex.exp μ := by
  obtain ⟨v, hEig⟩ := spectrum_mem_to_eigenvector M μ hμ
  have hbridge : ∀ N : Matrix n n ℂ, ⇑Matrix.toLinAlgEquiv' N = Matrix.toLin' N :=
    fun N => rfl
  have hmap : Matrix.toLin' (aeval M p) = aeval (Matrix.toLin' M) p := by
    simpa [hbridge] using
      (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv' M p).symm
  have h1 : (aeval M p) *ᵥ v = (eval μ p) • v := by
    have h := Module.End.aeval_apply_of_hasEigenvector (p := p) hEig
    rw [← Matrix.toLin'_apply, hmap]
    exact h
  have hvv : M *ᵥ v = μ • v := by
    have h := Module.End.HasEigenvector.apply_eq_smul hEig
    rwa [Matrix.toLin'_apply] at h
  have h2 : (NormedSpace.exp M) *ᵥ v = (Complex.exp μ) • v :=
    exp_mulVec_eigen M v μ hvv
  rw [hp] at h1
  have heq : (eval μ p) • v = (Complex.exp μ) • v := h1.symm.trans h2
  have hsub : (eval μ p - Complex.exp μ) • v = 0 := by
    rw [sub_smul, heq, sub_self]
  have hzero := (smul_eq_zero.mp hsub).resolve_right hEig.2
  exact sub_eq_zero.mp hzero

/-- **Stability is preserved by exact sampling.** Let `A` be a square matrix over `𝕜 = ℝ`
or `𝕜 = ℂ` and `T > 0`. Then `A` is Hurwitz (every complex eigenvalue has negative real
part) if and only if the exact sampled matrix `NormedSpace.exp (T • A)` is convergent
(every complex eigenvalue has modulus less than one). Eigenvalues are taken in `ℂ` after
the canonical embedding `RCLike.map 𝕜 ℂ`; for `𝕜 = ℝ` this agrees with `Matrix.IsHurwitz`.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer, 1998, Appendix A.3, Lemma/Exercise A.3.2 (pp. 453-454) and
Section 3.4, proof of Theorem 4 (p. 102); Hurwitz and convergent matrices as in
Appendix C.5, Proposition C.5.1 (pp. 491-492). -/
public theorem isHurwitz_iff_isConvergent_exp {𝕜 : Type*} [RCLike 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (T : ℝ) (hT : 0 < T) :
    A.IsHurwitzRCLike ↔ (NormedSpace.exp (T • A)).IsConvergentRCLike := by
  have hmap : (NormedSpace.exp (T • A)).map (RCLike.map 𝕜 ℂ)
      = NormedSpace.exp (T • A.map (RCLike.map 𝕜 ℂ)) := by
    rw [matrix_map_exp, matrix_map_smul_real]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.IsHurwitzRCLike, Matrix.IsConvergentRCLike]
  · have hneA : (spectrum ℂ (A.map (RCLike.map 𝕜 ℂ))).Nonempty :=
      spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _
    have hsmul : spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ))
        = (fun x => (T : ℂ) * x) '' spectrum ℂ (A.map (RCLike.map 𝕜 ℂ)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), spectrum.smul_eq_smul _ _ hneA,
        ← Set.image_smul]
      congr 1
    obtain ⟨p, hp⟩ := exists_aeval_eq_exp (T • A.map (RCLike.map 𝕜 ℂ))
    have hne : (spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ))).Nonempty :=
      spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _
    have hexp : spectrum ℂ (NormedSpace.exp (T • A.map (RCLike.map 𝕜 ℂ)))
        = (fun μ => eval μ p) '' spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ)) := by
      rw [← hp, spectrum.map_polynomial_aeval_of_nonempty _ _ hne]
    have hkey : ∀ μ ∈ spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ)),
        eval μ p = Complex.exp μ :=
      fun μ hμ => aeval_eq_complex_exp_on_spectrum _ p hp μ hμ
    have hnorm : ∀ μ : ℂ, ‖Complex.exp ((T : ℂ) * μ)‖ = Real.exp (T * μ.re) := by
      intro μ
      simp [Complex.norm_exp, Complex.mul_re]
    constructor
    · intro hH ν hν
      rw [hmap, hexp] at hν
      obtain ⟨μ, hμ, rfl⟩ := hν
      rw [hsmul] at hμ
      obtain ⟨y, hy, rfl⟩ := hμ
      simp only []
      have hμmem : (T : ℂ) * y ∈ spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ)) := by
        rw [hsmul]
        exact ⟨y, hy, rfl⟩
      rw [hkey _ hμmem, hnorm, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hT (hH y hy)
    · intro hC y hy
      have hμmem : (T : ℂ) * y ∈ spectrum ℂ (T • A.map (RCLike.map 𝕜 ℂ)) := by
        rw [hsmul]
        exact ⟨y, hy, rfl⟩
      have hexpmem : Complex.exp ((T : ℂ) * y)
          ∈ spectrum ℂ (NormedSpace.exp (T • A.map (RCLike.map 𝕜 ℂ))) := by
        rw [hexp]
        exact ⟨_, hμmem, hkey _ hμmem⟩
      rw [← hmap] at hexpmem
      have hlt := hC _ hexpmem
      rw [hnorm, Real.exp_lt_one_iff] at hlt
      exact neg_of_mul_neg_right hlt hT.le

end WantedExt.Analysis.ExactSamplingWanted
