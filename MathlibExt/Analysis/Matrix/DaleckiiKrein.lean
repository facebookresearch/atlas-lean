/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Matrix.Basis

/-!
# The Daleckiĭ–Kreĭn derivative of a Hermitian matrix function

Freeze one eigenvalue $s$ of the base matrix. The divided difference with that fixed node is
continuous, including at $s$. Applying the scalar secant identity by functional calculus gives
an exact formula for the increment on the corresponding eigenvector. The sum over columns is
a continuous family of linear maps applied to the matrix increment. No smooth choice of an
eigenbasis for the perturbed matrix is required.
-/

public section

open Filter Topology Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix
namespace DaleckiiKrein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Mat (ι : Type*) := Matrix ι ι ℂ
private abbrev D (l : ι → ℝ) : Mat ι := diagonal (fun i ↦ (l i : ℂ))
private noncomputable abbrev K (s : ℝ) : Mat ι := algebraMap ℝ (Mat ι) s

-- On a finite spectrum even the auxiliary secant for a merely continuous function is a
-- legitimate input to the calculus. Continuity on the whole line is needed only later.
private lemma secant (f : ℝ → ℝ) (s : ℝ) (B : Mat ι) (hb : B.IsHermitian) :
    cfc f B - K (f s) = cfc (dslope f s) B * (B - K s) := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ B) := by
    rw [hb.spectrum_real_eq_range_eigenvalues]; exact (Set.finite_range _).continuousOn _
  have hfun (t : ℝ) : f t - f s = dslope f s t * (t - s) := by
    simpa only [smul_eq_mul, mul_comm] using (sub_smul_dslope f s t).symm
  calc
    _ = cfc (fun t ↦ f t - f s) B := by
      rw [cfc_sub f _ B (hc _) (hc _), cfc_const (p := IsSelfAdjoint) (f s) B hb]
    _ = cfc (fun t ↦ dslope f s t * (t - s)) B := congrArg (cfc · B) (funext hfun)
    _ = _ := by
      rw [cfc_mul _ _ B (hc _) (hc _), cfc_sub (fun t : ℝ ↦ t) _ B (hc _) (hc _),
        cfc_const (p := IsSelfAdjoint) _ B hb, cfc_id' (p := IsSelfAdjoint) ℝ B hb]

private lemma coeff_deriv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (T : V → V →L[ℝ] W) (a : V)
    (hT : ContinuousAt T a) (eq : ∀ y, f y - f a = T y (y - a)) : HasFDerivAt f (T a) a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have lim : Tendsto (fun y ↦ ‖T y - T a‖) (𝓝 a) (𝓝 0) := by
    simpa using (hT.tendsto.sub (tendsto_const_nhds (x := T a))).norm
  filter_upwards [lim.eventually (gt_mem_nhds hc)] with y hy
  rw [eq]; change ‖(T y - T a) (y - a)‖ ≤ _
  exact ((T y - T a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

end DaleckiiKrein

open DaleckiiKrein in
/-- **Daleckiĭ–Kreĭn derivative on Hermitian matrices.** Let $f$ be real and $C^1$, and let
$A=U\operatorname{diag}(\lambda)U^*$ be any unitary diagonalization. The real Fréchet
derivative $L$ of the matrix function on the Hermitian subspace satisfies
$(U^*L(E)U)_{ij}=f[\lambda_i,\lambda_j](U^*EU)_{ij}$ for every Hermitian $E$.
The factor is $(f(\lambda_i)-f(\lambda_j))/(\lambda_i-\lambda_j)$ for distinct nodes and
$f'(\lambda_i)$ whenever the eigenvalues agree, including off-diagonal entries.

Source: R. Y. Chen and J. A. Tropp, *Subadditivity of matrix φ-entropy and concentration of
random matrices*, Electronic J. Probab. 19 (2014), 1–30,
[DOI](https://doi.org/10.1214/EJP.v19-2964); read in
[arXiv:1308.2952v1](https://arxiv.org/pdf/1308.2952v1), §5.2, Definition 5.2 and
Proposition 5.3, p. 13, attributing the formula at a diagonal matrix to Daleckiĭ and Kreĭn.
Here $f$ is defined on the whole real line and the eigenbasis is arbitrary. -/
theorem hasFDerivAt_cfc_daleckiiKrein {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (A : selfAdjoint (Matrix ι ι ℂ))
    (U : unitaryGroup ι ℂ) (l : ι → ℝ)
    (hA : (A : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (l i : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ) :
    ∃ L : selfAdjoint (Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ,
      HasFDerivAt (fun B : selfAdjoint (Matrix ι ι ℂ) ↦ cfc f (B : Matrix ι ι ℂ)) L A ∧
      ∀ (E : selfAdjoint (Matrix ι ι ℂ)) (i j : ι),
        ((U : Matrix ι ι ℂ)ᴴ * L E * (U : Matrix ι ι ℂ)) i j =
          ((dslope f (l j) (l i) : ℝ) : ℂ) *
            ((U : Matrix ι ι ℂ)ᴴ * E.val * (U : Matrix ι ι ℂ)) i j := by
  classical
  let M := Mat ι
  let φ := Unitary.conjStarAlgAut ℝ M U
  let J (j : ι) : M := single j j 1
  let P (j : ι) := φ (J j)
  have scalar (s : ℝ) : φ (K s) = K s := φ.toAlgEquiv.commutes s
  have diag_single (v : ι → ℝ) (j : ι) : D v * J j = K (v j) * J j := by
    change diagonal _ * single j j 1 = diagonal (fun _ ↦ (v j : ℂ)) * single j j 1
    ext i k; by_cases e : i = j
    · subst i; simp [diagonal_mul]
    · simp [diagonal_mul, single, Ne.symm e]
  have base (j : ι) : A.val * P j = K (l j) * P j := by
    change A.val = φ (D l) at hA
    change A.val * φ (J j) = K (l j) * φ (J j)
    rw [hA, ← scalar (l j), ← map_mul, ← map_mul, diag_single]
  have res : ∑ j, P j = 1 := by
    change ∑ j, φ (single j j (1 : ℂ)) = 1; rw [← map_sum, sum_single_one, map_one]
  have reconstruct (H : M) : ∑ j, H * P j = H := by rw [← Matrix.mul_sum, res, Matrix.mul_one]
  have col (g : ℝ → ℝ) (j : ι) : cfc g A.val * P j = K (g (l j)) * P j := by
    have z := congrArg (· * P j) (secant g (l j) A.val A.prop)
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_mul, base, sub_self, Matrix.mul_zero] at z
    exact sub_eq_zero.mp z
  have inFrame (g : ℝ → ℝ) : φ.symm (cfc g A.val) = D (g ∘ l) := by
    apply φ.injective
    change φ (φ.symm (cfc g A.val)) = φ (D (g ∘ l))
    rw [φ.apply_symm_apply, ← reconstruct (cfc g A.val)]
    conv_rhs => rw [← reconstruct (φ (D (g ∘ l)))]
    apply sum_congr rfl; intro j _; rw [col, ← scalar]; change _ = φ _ * φ _
    rw [← map_mul, ← map_mul, diag_single]; rfl
  let incl : selfAdjoint M →L[ℝ] M := (selfAdjoint.submodule ℝ M).subtypeL
  let g (j : ι) := dslope f (l j)
  let T (B : selfAdjoint M) : selfAdjoint M →L[ℝ] M :=
    ∑ j, (ContinuousLinearMap.mulLeftRight ℝ M (cfc (g j) B.val) (P j)).comp incl
  have eval (B E : selfAdjoint M) : T B E = ∑ j, cfc (g j) B.val * E.val * P j := by
    simp only [T, _root_.sum_apply]; rfl
  have cg (j) : Continuous (g j) := by
    rw [← continuousOn_univ, continuousOn_dslope (s := Set.univ) univ_mem]
    exact ⟨hf.continuous.continuousOn, hf.differentiable (by simp) _⟩
  have cont (j) : Continuous (fun B : selfAdjoint M ↦ cfc (g j) B.val) :=
    Continuous.cfc_of_mem_nhdsSet (p := IsSelfAdjoint) (g j) (s := Set.univ) univ_mem
      continuous_subtype_val (fun B ↦ B.prop) (cg j).continuousOn
  have hT : Continuous T := by
    apply continuous_finsetSum; intro j _
    exact (((ContinuousLinearMap.mulLeftRight ℝ M).continuous.comp (cont j)).clm_apply
      continuous_const).clm_comp continuous_const
  refine ⟨T A, coeff_deriv _ T A hT.continuousAt ?_, ?_⟩
  · intro B; rw [eval, ← reconstruct (cfc f B.val - cfc f A.val)]
    apply sum_congr rfl; intro j _
    change (cfc f B.val - cfc f A.val) * P j = cfc (g j) B.val * (B.val - A.val) * P j
    rw [Matrix.sub_mul, col, ← Matrix.sub_mul, secant f (l j) B.val B.prop]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul B.val, Matrix.sub_mul B.val, base]
  · intro E i j
    change φ.symm (T A E) i j = _
    rw [eval, map_sum, Matrix.sum_apply, sum_eq_single j]
    · simp only [map_mul, P, φ.symm_apply_apply, inFrame, J]
      rw [mul_single_apply_same (1 : ℂ) j j i (D (g j ∘ l) * φ.symm E.val), mul_one]
      rw [Matrix.diagonal_mul]; rfl
    · intro k _ hkj
      simp only [map_mul, P, φ.symm_apply_apply, J]
      exact mul_single_apply_of_ne _ _ _ _ _ hkj.symm _
    · simp

end Matrix
