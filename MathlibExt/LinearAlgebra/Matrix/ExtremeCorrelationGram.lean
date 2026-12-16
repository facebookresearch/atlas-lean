/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Extreme complex correlation matrices

For a spanning family of unit columns, perturbations of its Gram matrix come from Hermitian
forms on the column space. The diagonal constraints detect all such forms exactly when the
rank-one projectors of the columns span the Hermitian matrices over the reals.
-/

open Matrix
open scoped ComplexOrder Matrix

/-- **Complex correlation matrices.** The complex correlation matrices of order $n$ are the
positive semidefinite matrices of order $n$ whose diagonal entries all equal one. -/
@[expose] public def Matrix.complexCorrelationSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {C | C.PosSemidef ∧ ∀ i, C i i = 1}

namespace CorrelationCriterion

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable abbrev Herm (r : ℕ) := selfAdjoint.submodule ℝ (Sq r)
private abbrev face {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) (H : Sq r) := Vᴴ * H * V
private abbrev frameAtom {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) (i : Fin n) : Sq r :=
  Matrix.vecMulVec (V.col i) (star (V.col i))
private def separates {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) :=
  ∀ H : Sq r, H.IsHermitian → (∀ i, face V H i i = 0) → H = 0

/- The real trace pairing on the ambient matrix space. -/
private noncomputable def tracePair {r : ℕ} : Sq r →ₗ[ℝ] Module.Dual ℝ (Sq r) :=
  LinearMap.compr₂ (LinearMap.mul ℝ (A := Sq r))
    (Complex.reLm.comp (Matrix.traceLinearMap (Fin r) ℝ ℂ))

private theorem eq_zero_of_trace_sq_re_eq_zero {r : ℕ} {H : Sq r} (hH : H.IsHermitian)
    (h : (H * H).trace.re = 0) : H = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · simpa only [hH.eq, Complex.zero_re] using h
  · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self H).trace_nonneg).2.symm

private theorem trace_mul_frameAtom_re_eq_zero_iff {r n : ℕ}
    (V : Matrix (Fin r) (Fin n) ℂ) {H : Sq r} (hH : H.IsHermitian) (i : Fin n) :
    (H * frameAtom V i).trace.re = 0 ↔ face V H i i = 0 := by
  have htrace : (H * frameAtom V i).trace = face V H i i := by
    rw [frameAtom, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, face, Matrix.mul_assoc]
    rfl
  rw [htrace]
  constructor
  · intro hre
    apply Complex.ext hre
    have hdiag := congrArg Complex.im ((isHermitian_conjTranspose_mul_mul V hH).apply i i)
    change -(face V H i i).im = (face V H i i).im at hdiag
    change (face V H i i).im = 0
    linarith only [hdiag]
  · intro hzero
    rw [hzero, Complex.zero_re]

/- The diagonal tests separate Hermitian matrices exactly when the frame atoms span
all Hermitian matrices over the reals. -/
private theorem separates_iff_span {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ) :
    separates V ↔ Submodule.span ℝ (Set.range (frameAtom V)) = Herm r := by
  let S := Submodule.span ℝ (Set.range (frameAtom V))
  have hS : S ≤ Herm r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (frameAtom V i)ᴴ = frameAtom V i
    simp [frameAtom]
  change separates V ↔ S = Herm r
  constructor
  · intro hsep
    -- Restricting the pairing to the atom span gives an injection into its real dual.
    let f : Herm r →ₗ[ℝ] Module.Dual ℝ S := S.dualRestrict.comp (tracePair.comp (Herm r).subtype)
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro H hH
      apply Subtype.ext
      apply hsep H H.property
      intro i
      apply (trace_mul_frameAtom_re_eq_zero_iff V H.property i).mp
      let a : S := ⟨frameAtom V i, Submodule.subset_span ⟨i, rfl⟩⟩
      exact DFunLike.congr_fun hH a
    exact Submodule.eq_of_le_of_finrank_le hS (by
      simpa using LinearMap.finrank_le_finrank_of_injective hf)
  · intro hspan H hH hdiag
    have hker : S ≤ LinearMap.ker (tracePair H) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (trace_mul_frameAtom_re_eq_zero_iff V hH i).mpr (hdiag i)
    apply eq_zero_of_trace_sq_re_eq_zero hH
    apply hker
    rw [hspan]
    exact hH

/- A positive semidefinite endpoint in a positive decomposition of `Vᴴ * V`
comes from a Hermitian form on the row space coordinates of `V`. -/
private theorem endpoint_factor {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ)
    (W : Matrix (Fin n) (Fin r) ℂ) (hVW : V * W = 1) (E F : Sq n)
    (hE : E.PosSemidef) (hF : F.PosSemidef) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (heq : a • E + b • F = Vᴴ * V) : ∃ H : Sq r, H.IsHermitian ∧ E = face V H := by
  have hker (x : Fin n → ℂ) (hx : V *ᵥ x = 0) : E *ᵥ x = 0 := by
    apply hE.dotProduct_mulVec_zero_iff.mp
    have hEx := Complex.nonneg_iff.mp (hE.dotProduct_mulVec_nonneg x)
    have hFx := Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg x)
    have hq := congrArg (fun A : Sq n ↦ (star x ⬝ᵥ A *ᵥ x).re) heq
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, ← mulVec_mulVec,
      hx, mulVec_zero, dotProduct_zero, Complex.zero_re, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at hq
    apply Complex.ext _ hEx.2.symm
    change _ = 0
    apply le_antisymm _ hEx.1
    by_contra! hpos
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg hb.le hFx.1))) hq
  have hright : E * (W * V) = E := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx : V *ᵥ (x - (W * V) *ᵥ x) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hVW, Matrix.one_mul, sub_self]
    have hEx := hker _ hx
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at hEx
    exact hEx.symm
  have hleft : (W * V)ᴴ * E = E := by
    rw [← hE.isHermitian.eq, ← conjTranspose_mul, hright]
  refine ⟨Wᴴ * E * W, isHermitian_conjTranspose_mul_mul W hE.isHermitian, ?_⟩
  calc
    E = (W * V)ᴴ * (E * (W * V)) := by rw [hright, hleft]
    _ = face V (Wᴴ * E * W) := by simp only [face, conjTranspose_mul, Matrix.mul_assoc]

/- In an eigenbasis, positivity of `1 + t • H` reduces to scalar inequalities. -/
private lemma posSemidef_one_add_of_eigenvalues {r : ℕ} {H : Sq r} (hH : H.IsHermitian)
    (t : ℝ) (ht : ∀ i, 0 ≤ 1 + t * hH.eigenvalues i) : (1 + t • H).PosSemidef := by
  let D : Sq r := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  let U : Sq r := hH.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hD : H = U * D * Uᴴ := hH.spectral_theorem
  have hp : (1 + t • D).PosSemidef := by
    change (diagonal (fun _ : Fin r ↦ (1 : ℂ)) + t • diagonal _).PosSemidef
    rw [← diagonal_smul, diagonal_add, posSemidef_diagonal_iff]
    intro i
    change (0 : ℂ) ≤ 1 + t • (hH.eigenvalues i : ℂ)
    rw [RCLike.real_smul_eq_coe_mul]
    change (0 : ℂ) ≤ 1 + (t : ℂ) * (hH.eigenvalues i : ℂ)
    simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
      (Complex.zero_le_real.mpr (ht i))
  have h := hp.mul_mul_conjTranspose_same U
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    hU, ← hD] using h

/- The same positive step works in both directions, even for an empty spectrum. -/
private lemma exists_posSemidef_perturbations {r : ℕ} {H : Sq r} (hH : H.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε • H).PosSemidef ∧ (1 + (-ε) • H).PosSemidef := by
  let d := 1 + ∑ i, |hH.eigenvalues i|
  have hd : 0 < d := by dsimp [d]; positivity
  have hb (i : Fin r) : |hH.eigenvalues i / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    have hi : |hH.eigenvalues i| ≤ ∑ j, |hH.eigenvalues j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (hH.eigenvalues j)) (Finset.mem_univ i)
    dsimp [d]
    linarith
  refine ⟨d⁻¹, inv_pos.mpr hd, posSemidef_one_add_of_eigenvalues hH _ fun i ↦ ?_,
    posSemidef_one_add_of_eigenvalues hH _ fun i ↦ ?_⟩
  · have hi := (abs_le.mp (hb i)).1
    rw [div_eq_inv_mul] at hi
    linarith
  · have hi := (abs_le.mp (hb i)).2
    rw [div_eq_inv_mul] at hi
    linarith

/- An extreme Gram matrix of a unit frame separates Hermitian quadratics. -/
private theorem separates_of_extreme {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ)
    (W : Matrix (Fin n) (Fin r) ℂ) (hVW : V * W = 1) (hunit : ∀ i, (Vᴴ * V) i i = 1)
    (hext : Vᴴ * V ∈ (Matrix.complexCorrelationSet n).extremePoints ℝ) : separates V := by
  intro H hH hdiag
  obtain ⟨ε, hε, hplus, hminus⟩ := exists_posSemidef_perturbations hH
  have hmem (t : ℝ) (ht : (1 + t • H).PosSemidef) :
      Vᴴ * V + t • face V H ∈ Matrix.complexCorrelationSet n := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa only [face, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul] using ht.conjTranspose_mul_mul_same V
    · simp only [Matrix.add_apply, Matrix.smul_apply, hunit, hdiag, smul_zero, add_zero]
  have hseg : Vᴴ * V ∈ openSegment ℝ (Vᴴ * V + ε • face V H) (Vᴴ * V + (-ε) • face V H) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hext.2 (hmem ε hplus) (hmem (-ε) hminus) hseg
  have hz : face V H = 0 := (smul_eq_zero.mp (add_eq_left.mp heq)).resolve_left hε.ne'
  have hstar : Wᴴ * Vᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hVW, Matrix.conjTranspose_one]
  calc
    H = (Wᴴ * Vᴴ) * H * (V * W) := by rw [hstar, hVW, one_mul, mul_one]
    _ = Wᴴ * face V H * W := by simp only [face, Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

private lemma right_inverse {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ)
    (hspan : Submodule.span ℂ (Set.range V.col) = ⊤) :
    ∃ W : Matrix (Fin n) (Fin r) ℂ, V * W = 1 := by
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  exact LinearMap.range_eq_top.mp (V.range_mulVecLin.trans hspan)

private lemma extreme_of_separates {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℂ)
    (hunit : ∀ i, (Vᴴ * V) i i = 1) (hsep : separates V)
    (hfactor : ∀ (E F : Sq n), E.PosSemidef → F.PosSemidef → ∀ (a b : ℝ),
      0 < a → 0 < b → a • E + b • F = Vᴴ * V → ∃ H : Sq r, H.IsHermitian ∧ E = face V H) :
    Vᴴ * V ∈ (Matrix.complexCorrelationSet n).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨⟨V.posSemidef_conjTranspose_mul_self, hunit⟩, ?_⟩
  rintro E ⟨hE, hEdiag⟩ F ⟨hF, _⟩ ⟨a, b, ha, hb, _, hsum⟩
  obtain ⟨H, hH, h⟩ := hfactor E F hE hF a b ha hb hsum
  have hdiff : ∀ i, face V (H - 1) i i = 0 := by
    intro i
    simp only [face, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_apply]
    change face V H i i - (Vᴴ * V) i i = 0
    rw [← h, hEdiag i, hunit i, sub_self]
  have hone : H = 1 := sub_eq_zero.mp (hsep (H - 1) (hH.sub Matrix.isHermitian_one) hdiff)
  simpa only [face, hone, Matrix.mul_one] using h

end CorrelationCriterion

open CorrelationCriterion in
/-- **Extremality criterion for a finite complex correlation matrix.** Let the columns $v_i$
of $V$ be unit vectors spanning $\mathbb C^r$. Their Gram matrix is an extreme point of the
complex correlation matrices if and only if the matrices $v_i v_i^*$ span the Hermitian
$r$-by-$r$ matrices over $\mathbb R$.

Source: C.-K. Li and B.-S. Tam, *A note on extreme correlation matrices*, SIAM J. Matrix Anal.
Appl. 15 (1994), no. 3, 903–908, Theorem 1(b), p. 904, the case $Q=I_r$ and $X=V^*$
(not read; unverified).

Source: J. Kiukas and J.-P. Pellonpää, *A note on infinite extreme correlation matrices*,
Linear Algebra Appl. 428 (2008), nos. 11–12, 2501–2508,
[DOI](https://doi.org/10.1016/j.laa.2007.12.001), read in
[arXiv:math/0612537v1](https://arxiv.org/pdf/math/0612537v1), p. 1, which attributes the
finite characterization to Li and Tam. -/
public theorem Matrix.gram_mem_extremePoints_complexCorrelationSet_iff {r n : ℕ}
    (V : Matrix (Fin r) (Fin n) ℂ) (hspan : Submodule.span ℂ (Set.range V.col) = ⊤)
    (hunit : ∀ i, (Vᴴ * V) i i = 1) :
    Vᴴ * V ∈ (Matrix.complexCorrelationSet n).extremePoints ℝ ↔
      Submodule.span ℝ (Set.range fun i ↦ Matrix.vecMulVec (V.col i) (star (V.col i))) =
        selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ) := by
  obtain ⟨W, hW⟩ := right_inverse V hspan
  change _ ↔ Submodule.span ℝ (Set.range (frameAtom V)) = Herm r
  rw [← separates_iff_span V]
  exact ⟨separates_of_extreme V W hW hunit, fun hsep ↦
    extreme_of_separates V hunit hsep (endpoint_factor V W hW)⟩
