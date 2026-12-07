/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.InvariantCompression
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Invariant-subspace coarse-graining of a transition matrix

For a row-stochastic transition matrix `P` on `N` cells, positive definite diagonal weights
`D`, and a full-column-rank membership matrix `χ` with `P * χ = χ * Λ`, the weighted
compression `P_c = (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)` equals `Λ`, independently of `D`;
projection commutes with propagation at every time; the complex spectrum of `P_c` is the
spectrum of `P` restricted to the complexified column space of `χ`; and a partition of unity
`χ` gives unit row sums, hence a Markov chain when entries are nonnegative.

Positivity of `N` and `n` and diagonality of `D` are standing modeling hypotheses of the
statement, not used by the proof. Row-stochasticity of `P` supplies the unit row sums used
for the compression. Positive definiteness of `D` gives the compression identity. Full
column rank of `χ` (over `ℝ`, hence over `ℂ`) and the invariance `P * χ = χ * Λ` give the
identification with `Λ` and the invariant subspace.

## Main results

* `invariantSubspaceCoarseGraining`:
  the five-part coarse-graining theorem above.

## References

* M. Lange, V. Bergen, M. Klein et al., "CellRank for directed single-cell fate mapping",
  Nature Methods 19 (2022), 159–170, Methods, "Invariant subspaces of the transition
  matrix", "Projecting the transition matrix" and "Properties of the invariant subspace
  projection", https://doi.org/10.1038/s41592-021-01346-6.
* B. Reuter, K. Fackeldey and M. Weber, "Generalized Markov modeling of nonreversible
  molecular kinetics", Journal of Chemical Physics 150 (2019), 174103,
  https://doi.org/10.1063/1.5064530.
-/

namespace Domains.Biology.InvariantSubspaceCoarseGraining

open Matrix

/-- Complexified membership matrices keep full column rank: if `χ.mulVec` is injective over
`ℝ`, then `(χ.map (algebraMap ℝ ℂ)).mulVec` is injective over `ℂ`. A complex relation splits
into real and imaginary relations because `χ` has real entries. -/
private theorem mulVec_injective_complexified (N n : ℕ)
    (χ : Matrix (Fin N) (Fin n) ℝ)
    (hχ : Function.Injective χ.mulVec) :
    Function.Injective (χ.map (algebraMap ℝ ℂ)).mulVec := by
  intro w₁ w₂ h
  have h0 : (χ.map (algebraMap ℝ ℂ)) *ᵥ (w₁ - w₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have key : ∀ u : Fin n → ℂ,
      (χ.mulVec (fun j => (u j).re) = fun i => (((χ.map (algebraMap ℝ ℂ)) *ᵥ u) i).re) ∧
      (χ.mulVec (fun j => (u j).im) = fun i => (((χ.map (algebraMap ℝ ℂ)) *ᵥ u) i).im) := by
    intro u
    constructor <;> funext i <;> simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    · rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show algebraMap ℝ ℂ (χ i j) = ((χ i j : ℝ) : ℂ) from rfl]
      exact (Complex.re_ofReal_mul _ _).symm
    · rw [Complex.im_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show algebraMap ℝ ℂ (χ i j) = ((χ i j : ℝ) : ℂ) from rfl]
      exact (Complex.im_ofReal_mul _ _).symm
  obtain ⟨hre, him⟩ := key (w₁ - w₂)
  have hz : χ.mulVec (0 : Fin n → ℝ) = 0 := χ.mulVecLin.map_zero
  have hure : χ.mulVec (fun j => ((w₁ - w₂) j).re) = 0 := by
    rw [hre]
    ext i
    simp only [h0, Pi.zero_apply, Complex.zero_re]
  have huim : χ.mulVec (fun j => ((w₁ - w₂) j).im) = 0 := by
    rw [him]
    ext i
    simp only [h0, Pi.zero_apply, Complex.zero_im]
  have hure0 : (fun j => ((w₁ - w₂) j).re) = 0 := hχ (hure.trans hz.symm)
  have huim0 : (fun j => ((w₁ - w₂) j).im) = 0 := hχ (huim.trans hz.symm)
  have hsub : w₁ - w₂ = 0 := by
    funext j
    have hr := congrFun hure0 j
    have hi := congrFun huim0 j
    simp only [Pi.zero_apply] at hr hi ⊢
    exact Complex.ext hr hi
  exact sub_eq_zero.mp hsub

/-- The invariance `P * χ = χ * Λ` survives entrywise complexification. -/
private theorem map_invariance (N n : ℕ) (P : Matrix (Fin N) (Fin N) ℝ)
    (χ : Matrix (Fin N) (Fin n) ℝ) (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hInv : P * χ = χ * Λ) :
    P.map (algebraMap ℝ ℂ) * χ.map (algebraMap ℝ ℂ) =
      χ.map (algebraMap ℝ ℂ) * Λ.map (algebraMap ℝ ℂ) := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin n) ℝ => M.map (algebraMap ℝ ℂ)) hInv
  rwa [Matrix.map_mul, Matrix.map_mul] at h

/-- The restriction of the complexified transition matrix to the complexified column space
of `χ`, with its spectrum. The column space is invariant by the complexified invariance;
conjugating by the membership embedding identifies the restriction's eigenvalues with those
of `Λ`, hence their spectra agree. -/
private theorem exists_invariantRestrict_spectrum (N n : ℕ)
    (P : Matrix (Fin N) (Fin N) ℝ) (χ : Matrix (Fin N) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    ∃ f : LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin →ₗ[ℂ]
      LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin,
      (∀ v : LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin,
        (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ)) ∧
      spectrum ℂ (Λ.map (algebraMap ℝ ℂ)) = spectrum ℂ f := by
  have hA : Function.Injective (χ.map (algebraMap ℝ ℂ)).mulVec :=
    mulVec_injective_complexified N n χ hχ
  have hInvC : P.map (algebraMap ℝ ℂ) * χ.map (algebraMap ℝ ℂ) =
      χ.map (algebraMap ℝ ℂ) * Λ.map (algebraMap ℝ ℂ) :=
    map_invariance N n P χ Λ hInv
  have hmem : ∀ v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin),
      (P.map (algebraMap ℝ ℂ)).mulVecLin (v : Fin N → ℂ) ∈
        LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
    refine LinearMap.mem_range.mpr ⟨(Λ.map (algebraMap ℝ ℂ)) *ᵥ w, ?_⟩
    have hcongr := congrArg
      (fun M : Matrix (Fin N) (Fin n) ℂ => M *ᵥ w) hInvC
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcongr
    rw [← hw]
    change (χ.map (algebraMap ℝ ℂ)) *ᵥ ((Λ.map (algebraMap ℝ ℂ)) *ᵥ w) =
      (P.map (algebraMap ℝ ℂ)) *ᵥ ((χ.map (algebraMap ℝ ℂ)) *ᵥ w)
    exact hcongr.symm
  let f : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) →ₗ[ℂ]
      ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearMap.codRestrict _ ((P.map (algebraMap ℝ ℂ)).mulVecLin.comp
      (LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin).subtype) hmem
  have hf_apply : ∀ v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin),
      (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ) :=
    fun v => rfl
  let e : (Fin n → ℂ) →ₗ[ℂ] ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearMap.codRestrict _ (χ.map (algebraMap ℝ ℂ)).mulVecLin
      (fun w => LinearMap.mem_range.mpr ⟨w, rfl⟩)
  have he_inj : Function.Injective e := by
    intro w₁ w₂ h
    apply hA
    have hcoe := congrArg
      (fun v : ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) => (v : Fin N → ℂ)) h
    exact hcoe
  have he_surj : Function.Surjective e := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp v.2
    exact ⟨w, Subtype.ext hw⟩
  let E : (Fin n → ℂ) ≃ₗ[ℂ] ↥(LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin) :=
    LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩
  have hinter : ∀ w : Fin n → ℂ, f (E w) = E ((Λ.map (algebraMap ℝ ℂ)).mulVecLin w) := by
    intro w
    apply Subtype.ext
    change (P.map (algebraMap ℝ ℂ)) *ᵥ ((χ.map (algebraMap ℝ ℂ)) *ᵥ w) =
      (χ.map (algebraMap ℝ ℂ)) *ᵥ ((Λ.map (algebraMap ℝ ℂ)) *ᵥ w)
    have hcongr := congrArg
      (fun M : Matrix (Fin N) (Fin n) ℂ => M *ᵥ w) hInvC
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcongr
    exact hcongr
  have hEV : ∀ k : ℂ, Module.End.HasEigenvalue ((Λ.map (algebraMap ℝ ℂ)).mulVecLin) k ↔
      Module.End.HasEigenvalue f k := by
    intro k
    constructor
    · intro hEV
      obtain ⟨x, hx_mem, hx_ne⟩ :=
        Module.End.HasEigenvalue.exists_hasEigenvector hEV
      have hx_eq : (Λ.map (algebraMap ℝ ℂ)).mulVecLin x = k • x :=
        Module.End.mem_eigenspace_iff.mp hx_mem
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := E x) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        calc f (E x) = E ((Λ.map (algebraMap ℝ ℂ)).mulVecLin x) := hinter x
          _ = E (k • x) := by rw [hx_eq]
          _ = k • E x := map_smul E k x
      · intro h0
        apply hx_ne
        apply E.injective
        rw [h0, map_zero]
    · intro hEV
      obtain ⟨v, hv_mem, hv_ne⟩ :=
        Module.End.HasEigenvalue.exists_hasEigenvector hEV
      have hv_eq : f v = k • v := Module.End.mem_eigenspace_iff.mp hv_mem
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := E.symm v) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        apply E.injective
        rw [← hinter, E.apply_symm_apply, hv_eq, map_smul, E.apply_symm_apply]
      · intro h0
        apply hv_ne
        have hcongr := congrArg (fun x : Fin n → ℂ => E x) h0
        rwa [E.apply_symm_apply, map_zero] at hcongr
  refine ⟨f, hf_apply, ?_⟩
  rw [← Matrix.spectrum_toLin', Matrix.toLin'_apply']
  ext k
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact hEV k

-- `hN`, `hn` and `hDdiag` are modeling hypotheses of the frozen statement, unused by the proof.
set_option linter.unusedVariables false in
/-- For positive finite numbers of cells and macrostates, let `P` be real and row-stochastic,
let `D` be positive definite and diagonal, and let `χ` have full column rank, expressed by
injectivity of `χ.mulVec`. If `P * χ = χ * Λ`, the projected matrix
`P_c = (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)` equals `Λ` independently of the positive definite
diagonal weights. Projection commutes with every natural-number propagation time and every
real row vector. The complex spectrum of `P_c` is exactly the spectrum of `P` restricted to
the complexified column space of `χ`, including nonreal eigenvalues. The restricted operator
is specified by its action on every vector in that subspace. If `χ` is a partition of unity,
`P_c` has unit row sums; if `P_c` is also entrywise nonnegative, it is row-stochastic.

Sources: M. Lange, V. Bergen, M. Klein et al., "CellRank for directed single-cell fate mapping",
Nature Methods 19 (2022), 159–170, Methods, "Invariant subspaces of the transition matrix",
"Projecting the transition matrix" and "Properties of the invariant subspace projection",
https://doi.org/10.1038/s41592-021-01346-6; B. Reuter, K. Fackeldey and M. Weber,
"Generalized Markov modeling of nonreversible molecular kinetics", Journal of Chemical
Physics 150 (2019), 174103, https://doi.org/10.1063/1.5064530. -/
public theorem invariantSubspaceCoarseGraining
    (N n : ℕ) (hN : 0 < N) (hn : 0 < n)
    (P D : Matrix (Fin N) (Fin N) ℝ) (χ : Matrix (Fin N) (Fin n) ℝ)
    (Λ : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin N))
    (hD : D.PosDef) (hDdiag : D = diagonal (diag D))
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    let P_c := invariantCompression P D χ
    let S := LinearMap.range (χ.map (algebraMap ℝ ℂ)).mulVecLin
    P_c = Λ ∧
      (∀ D' : Matrix (Fin N) (Fin N) ℝ,
        D'.PosDef → D' = diagonal (diag D') → invariantCompression P D' χ = P_c) ∧
      (∀ (ρ : Fin N → ℝ) (t : ℕ),
        (ρ ᵥ* (P ^ t)) ᵥ* χ = (ρ ᵥ* χ) ᵥ* (P_c ^ t)) ∧
      (∃ f : S →ₗ[ℂ] S,
        (∀ v : S, (f v : Fin N → ℂ) = (P.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin N → ℂ)) ∧
          spectrum ℂ (P_c.map (algebraMap ℝ ℂ)) = spectrum ℂ f) ∧
      (χ *ᵥ 1 = 1 →
        (∀ i : Fin n, ∑ j : Fin n, P_c i j = 1) ∧
          ((∀ i j : Fin n, 0 ≤ P_c i j) → P_c ∈ rowStochastic ℝ (Fin n))) := by
  have hPc : invariantCompression P D χ = Λ :=
    Matrix.invariantCompression_eq_of_mul_eq hD hχ hInv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hPc
  · intro D' hD' _
    calc invariantCompression P D' χ
        = Λ := Matrix.invariantCompression_eq_of_mul_eq hD' hχ hInv
      _ = invariantCompression P D χ := hPc.symm
  · intro ρ t
    exact Matrix.vecMul_pow_invariantCompression hD hχ hInv ρ t
  · obtain ⟨f, hf, hspec⟩ := exists_invariantRestrict_spectrum N n P χ Λ hχ hInv
    refine ⟨f, hf, ?_⟩
    rw [hPc]
    exact hspec
  · intro hχ₁
    have hP1 : P *ᵥ 1 = 1 := (mem_rowStochastic.mp hP).2
    have hPc1 : invariantCompression P D χ *ᵥ 1 = 1 :=
      Matrix.invariantCompression_mulVec_one hD hχ hP1 hχ₁
    refine ⟨?_, ?_⟩
    · intro i
      have hi := congrFun hPc1 i
      simpa [Matrix.mulVec, dotProduct] using hi
    · intro hnonneg
      exact Matrix.invariantCompression_mem_rowStochastic hD hχ hP1 hχ₁ hnonneg

end Domains.Biology.InvariantSubspaceCoarseGraining
