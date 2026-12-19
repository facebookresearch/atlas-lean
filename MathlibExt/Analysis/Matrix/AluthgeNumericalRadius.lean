/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Yamazaki's Aluthge-transform bound for complex square matrices

For $T=U|T|$ put $D=|T|^{1/2}$. Write $T=(UD)D$; the reversed product is the Aluthge transform
$DUD$. Comparing the quadratic forms of a product and its reversed product gives the desired
bound. A unitary extension from the matrix polar decomposition can be restricted to the support
of $|T|$ to obtain a partial isometry with exactly the kernel of $T$.
-/

@[expose] public section

open MathlibExt.Analysis.InnerProductSpace.NumericalRadius ContinuousLinearMap Matrix
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator MatrixOrder

namespace Matrix
namespace Aluthge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sym_norm (D : H →L[ℂ] H) : ‖D + star D‖ ≤ 2 * numericalRadius D := by
  have hs : IsSelfAdjoint (D + star D) := by change star (D + star D) = _; simp [add_comm]
  rw [← numericalRadius_eq_norm_of_isSelfAdjoint hs]
  apply numericalRadius_le (by linarith [numericalRadius_nonneg D]); intro x hx
  rw [add_apply, inner_add_left]; apply (norm_add_le _ _).trans
  have h := norm_quadForm_adjoint D x
  change ‖⟪(star D) x, x⟫_ℂ‖ = _ at h
  rw [h]; linarith [le_numericalRadius (T := D) hx]

omit [CompleteSpace H] in
private lemma phase_radius (c : ℂ) (hc : ‖c‖ = 1) (D : H →L[ℂ] H) :
    numericalRadius (c • D) ≤ numericalRadius D := by
  apply numericalRadius_le (numericalRadius_nonneg D); intro x hx
  rw [smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj, hc, one_mul]
  exact le_numericalRadius hx

private lemma real_prod (A B : H →L[ℂ] H) (x : H) (hx : ‖x‖ = 1) :
    4 * (⟪(A * B) x, x⟫_ℂ).re ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * numericalRadius (B * A) := by
  let L := B + star A
  have he : ⟪(A * B) x, x⟫_ℂ = ⟪B x, (star A) x⟫_ℂ := (A.adjoint_inner_right _ _).symm
  have h4 : 4 * (⟪(A * B) x, x⟫_ℂ).re ≤ ‖L x‖ ^ 2 := by
    rw [he]; change _ ≤ ‖B x + (star A) x‖ ^ 2
    rw [norm_add_sq (𝕜 := ℂ)]
    have h := sq_nonneg ‖B x - (star A) x‖
    rw [norm_sub_sq (𝕜 := ℂ)] at h
    change _ ≤ ‖B x‖ ^ 2 + 2 * (⟪B x, (star A) x⟫_ℂ).re + ‖(star A) x‖ ^ 2
    change 0 ≤ ‖B x‖ ^ 2 - 2 * (⟪B x, (star A) x⟫_ℂ).re + ‖(star A) x‖ ^ 2 at h
    linarith
  have hLL : L * star L = B * star B + star A * A + (B * A + star (B * A)) := by
    dsimp [L]; rw [star_add, star_star, star_mul]; noncomm_ring
  have bound : ‖L‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * numericalRadius (B * A) := calc
    ‖L‖ ^ 2 = ‖L * star L‖ := by rw [sq]; exact (CStarRing.norm_self_mul_star (x := L)).symm
    _ = _ := congrArg norm hLL
    _ ≤ (‖B * star B‖ + ‖star A * A‖) + ‖B * A + star (B * A)‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ _ := by
      rw [CStarRing.norm_self_mul_star (x := B), CStarRing.norm_star_mul_self (x := A)]
      linarith [sym_norm (B * A)]
  apply h4.trans; apply le_trans _ bound
  apply pow_le_pow_left₀ (norm_nonneg _); simpa [hx] using L.le_opNorm x

private lemma prod_bound (A B : H →L[ℂ] H) :
    4 * numericalRadius (A * B) ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * numericalRadius (B * A) := by
  let C := ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * numericalRadius (B * A)
  suffices numericalRadius (A * B) ≤ C / 4 by dsimp [C] at this; linarith
  have hC : 0 ≤ C / 4 := by dsimp [C]; have h := numericalRadius_nonneg (B * A); positivity
  apply numericalRadius_le hC; intro x hx
  let z := ⟪(A * B) x, x⟫_ℂ
  by_cases hz : z = 0
  · change ‖z‖ ≤ _; rw [hz, norm_zero]; exact hC
  let c := z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by simp [c, hz]
  have hc' : conj c * z = (‖z‖ : ℂ) := by
    dsimp [c]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp [hz]
  have h := real_prod (c • A) B x hx
  rw [smul_mul_assoc, mul_smul_comm, smul_apply, inner_smul_left, norm_smul, hc, one_mul] at h
  change 4 * (conj c * z).re ≤ _ at h; rw [hc', Complex.ofReal_re] at h
  change ‖z‖ ≤ C / 4; dsimp only [C]; linarith [phase_radius c hc (B * A)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_le_one_of_partial {U : Matrix ι ι ℂ} (hU : U * Uᴴ * U = U) : ‖U‖ ≤ 1 := by
  have h : IsStarProjection (star U * U) := by
    constructor
    · change (star U * U) * (star U * U) = star U * U
      change U * star U * U = U at hU
      calc _ = star U * (U * star U * U) := by simp only [mul_assoc]
           _ = _ := by rw [hU]
    · exact IsSelfAdjoint.star_mul_self _
  have hle := IsStarProjection.norm_le _ h
  rw [CStarRing.norm_star_mul_self (x := U)] at hle; nlinarith [norm_nonneg U]

/-- **Yamazaki's numerical-radius bound for a supplied polar factor.**
Let $T=U|T|$ be a complex square matrix with a partial isometry $U$, and write
$|T|=(T^*T)^{1/2}$. Its numerical radius satisfies
$2w(T)\le\|T\|_2+w(|T|^{1/2}U|T|^{1/2})$, where $\|\cdot\|_2$ is the spectral norm.

Source: stated in S. Bag, P. Bhunia and K. Paul, *Bounds of numerical radius of bounded linear
operators using t-Aluthge transform*, Mathematical Inequalities & Applications 23 (2020),
991–1004, [DOI](https://doi.org/10.7153/mia-2020-23-76), read in
[arXiv:1904.12096v3, (1.3), p. 2](https://arxiv.org/pdf/1904.12096v3#page=2), attributing
it to Yamazaki [12, Theorem 2.1], not consulted here. Their statement is for bounded operators
on a complex Hilbert space with $\ker U=\ker T$. The version for any partial isometry giving the
displayed factorization, without the kernel condition, is proved here. -/
theorem yamazaki_numericalRadius_le (T U : Matrix ι ι ℂ) (hU : U * Uᴴ * U = U)
    (hT : T = U * CFC.sqrt (Tᴴ * T)) :
    let D := CFC.sqrt (CFC.sqrt (Tᴴ * T))
    2 * numericalRadius (toEuclideanCLM (𝕜 := ℂ) (n := ι) T) ≤
      ‖T‖ + numericalRadius (toEuclideanCLM (𝕜 := ℂ) (n := ι) (D * U * D)) := by
  intro D
  let P := CFC.sqrt (Tᴴ * T)
  let e := toEuclideanCLM (𝕜 := ℂ) (n := ι)
  have hp : P * P = Tᴴ * T := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg T)
  have hd : D * D = P := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have hPsa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hDsa : IsSelfAdjoint D := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hPnorm : ‖P‖ = ‖T‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hPsa.norm_mul_self, hp, sq]; exact CStarRing.norm_star_mul_self
  have hdNorm : ‖D‖ ^ 2 = ‖T‖ := by rw [← hDsa.norm_mul_self, hd, hPnorm]
  have hUD : ‖U * D‖ ≤ ‖D‖ := by
    apply (norm_mul_le ..).trans
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_le_one_of_partial hU) (norm_nonneg D)
  have h1 : (U * D) * D = T := by rw [mul_assoc, hd]; exact hT.symm
  have h2 := prod_bound (e (U * D)) (e D)
  rw [← map_mul, h1, ← map_mul, ← mul_assoc D U D] at h2
  change 4 * numericalRadius (e T) ≤ ‖U * D‖ ^ 2 + ‖D‖ ^ 2 + _ at h2
  linarith [pow_le_pow_left₀ (norm_nonneg (U * D)) hUD 2]

private lemma canonical_polar {κ : Type*} [Fintype κ] (T : Matrix κ κ ℂ) :
    open scoped Classical in
    let P := CFC.sqrt (Tᴴ * T)
    ∃ U : Matrix κ κ ℂ, U * Uᴴ * U = U ∧ T = U * P ∧ U.mulVecLin.ker = T.mulVecLin.ker := by
  classical
  intro P
  obtain ⟨V, Y, hY, hYY, hTY⟩ := exists_unitaryGroup_posSemidef T
  have hYP : Y = P := (CFC.sqrt_unique hYY hY.nonneg).symm
  rw [hYP] at hTY
  let e := toEuclideanCLM (𝕜 := ℂ) (n := κ)
  let K := (e P).range
  let Q := e.symm K.starProjection
  have he : e Q = K.starProjection := e.apply_symm_apply _
  have hQ : IsStarProjection Q := by
    constructor
    · change Q * Q = Q; apply e.injective; change e (Q * Q) = e Q
      rw [map_mul, he]; exact K.isIdempotentElem_starProjection.eq
    · change star Q = Q; apply e.injective; change e (star Q) = e Q
      rw [map_star, he]; exact (isSelfAdjoint_starProjection K).star_eq
  have hQP : Q * P = P := by
    apply e.injective; change e (Q * P) = e P; rw [map_mul, he]
    apply ContinuousLinearMap.ext; intro x; apply Submodule.starProjection_eq_self_iff.mpr
    exact ⟨x, rfl⟩
  have hV : star (V : Matrix κ κ ℂ) * V = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hu : ((V : Matrix κ κ ℂ) * Q) * star ((V : Matrix κ κ ℂ) * Q) * (V * Q) = V * Q := by
    rw [star_mul, hQ.isSelfAdjoint.star_eq]
    simp only [mul_assoc, ← mul_assoc (star (V : Matrix κ κ ℂ)) _ Q, hV, one_mul,
      hQ.isIdempotentElem.eq]
  refine ⟨(V : Matrix κ κ ℂ) * Q, hu, by rw [mul_assoc, hQP, hTY], ?_⟩
  have hinj : Function.Injective (V : Matrix κ κ ℂ).mulVec := by
    intro x y heq
    have := congrArg (fun w ↦ (star (V : Matrix κ κ ℂ)) *ᵥ w) heq
    simpa only [mulVec_mulVec, hV, one_mulVec] using this
  have hvzero (x : κ → ℂ) : (V : Matrix κ κ ℂ) *ᵥ x = 0 ↔ x = 0 :=
    ⟨fun h ↦ hinj (h.trans (mulVec_zero (V : Matrix κ κ ℂ)).symm), by rintro rfl; rw [mulVec_zero]⟩
  ext x; change ((V : Matrix κ κ ℂ) * Q) *ᵥ x = 0 ↔ T *ᵥ x = 0
  rw [hTY, ← mulVec_mulVec, ← mulVec_mulVec, hvzero, hvzero]
  let y : EuclideanSpace ℂ κ := WithLp.toLp 2 x
  have hzero (A : Matrix κ κ ℂ) : A *ᵥ x = 0 ↔ (e A) y = 0 := by
    change _ ↔ WithLp.toLp 2 (A *ᵥ x) = 0
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ congrArg WithLp.ofLp h⟩
  rw [hzero, hzero, he]
  change y ∈ K.starProjection.ker ↔ y ∈ (e P).ker
  rw [Submodule.ker_starProjection, ContinuousLinearMap.orthogonal_range]
  have hp : star P = P := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  rw [← star_eq_adjoint, ← map_star, hp]

/-- **Yamazaki bound with a kernel-matched polar partial isometry.**
For each complex square matrix $T$, including singular matrices, there exists a partial
isometry $U$ with $T=U|T|$ and $\ker U=\ker T$ such that twice the numerical radius of $T$ is
at most $\|T\|_2+w(|T|^{1/2}U|T|^{1/2})$.

Source: S. Bag, P. Bhunia and K. Paul, *Bounds of numerical radius of bounded linear operators
using t-Aluthge transform*, Mathematical Inequalities & Applications 23 (2020), 991–1004,
[DOI](https://doi.org/10.7153/mia-2020-23-76), read in
[arXiv:1904.12096v3, p. 2](https://arxiv.org/pdf/1904.12096v3#page=2), definition of the
Aluthge transform and (1.3), attributed there to Yamazaki [12, Theorem 2.1], not consulted
here. This is the finite-dimensional specialization of the operator inequality. -/
theorem exists_polar_yamazaki (T : Matrix ι ι ℂ) :
    let P := CFC.sqrt (Tᴴ * T)
    let D := CFC.sqrt P
    ∃ U : Matrix ι ι ℂ, U * Uᴴ * U = U ∧ T = U * P ∧ U.mulVecLin.ker = T.mulVecLin.ker ∧
      2 * numericalRadius (toEuclideanCLM (𝕜 := ℂ) (n := ι) T) ≤
        ‖T‖ + numericalRadius (toEuclideanCLM (𝕜 := ℂ) (n := ι) (D * U * D)) := by
  obtain ⟨U, hU, hT, hker⟩ := canonical_polar T
  exact ⟨U, hU, hT, hker, yamazaki_numericalRadius_le T U hU hT⟩

end Aluthge
end Matrix
