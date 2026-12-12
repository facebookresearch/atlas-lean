/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.EigenpairPerturbation
public import MathlibExt.Analysis.Calculus.SecondDifferential
public import MathlibExt.LinearAlgebra.Matrix.SimpleEigenvalueResolvent
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sensitivity of population growth to matrix entries

The two directions `single i j 1` and `single k l 1` distinguish mixed sensitivities from
pure second derivatives. Matrices act on column vectors; `v` represents a row functional.
-/

@[expose] public section

open Matrix Filter ContinuousLinearMap
open scoped Matrix.Norms.Elementwise Topology

namespace PopulationGrowth

variable {n : ℕ}

private noncomputable abbrev action : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

private theorem pair_single (v u : Fin n → ℝ) (i j : Fin n) :
    v ⬝ᵥ (Matrix.single i j 1 *ᵥ u) = v i * u j := by
  simp [Matrix.single_mulVec_eq, dotProduct_smul, mul_comm]

private theorem pair_two (v w : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    v ⬝ᵥ (Matrix.single i j 1 *ᵥ (Z *ᵥ (Matrix.single k l 1 *ᵥ w))) =
      v i * Z j k * w l := by
  rw [pair_single, Matrix.single_mulVec_eq, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  simp [Matrix.col, mul_comm, mul_left_comm]

/-- For a real stage projection matrix `A`, suppose `A w = lam w` and `vᵀ w = 1`.
Let `Z` be its reduced resolvent at `lam`, specified by `(lam I - A) Z = I - w vᵀ`
and `vᵀ Z = 0`. Then the eigenvalue admits a twice continuously differentiable branch `L`
in the matrix increment at zero. It has a locally normalized right eigenvector with base
value `w`; the entry sensitivity is `vᵢ wⱼ`, and the mixed entry sensitivity is
`vᵢ Zⱼₖ wₗ + vₖ Zₗᵢ wⱼ`. For the dominant simple eigenvalue this is the population-growth
sensitivity. No assumption about the other eigenvalues being simple or real is needed.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (12)–(25), doi:10.1111/2041-210X.12179;
H. Caswell, *Matrix Population Models*, 2nd ed. (2001), §9.7. The group-inverse entry
formula is derived here, not a literal transcription of equation (25). -/
theorem entry_sensitivities (A Z : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v w : Fin n → ℝ)
    (hw : A *ᵥ w = lam • w) (hn : v ⬝ᵥ w = 1)
    (hz : (lam • 1 - A) * Z = 1 - vecMulVec w v) (hvz : v ᵥ* Z = 0) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ),
      L 0 = lam ∧ W 0 = w ∧ ContDiffAt ℝ 2 L 0 ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ H in 𝓝 0, (A + H) *ᵥ W H = L H • W H ∧ v ⬝ᵥ W H = 1) ∧
      (∀ i j, fderiv ℝ L 0 (Matrix.single i j 1) = v i * w j) ∧
      ∀ i j k l, fderiv ℝ (fderiv ℝ L) 0 (Matrix.single i j 1) (Matrix.single k l 1) =
        v i * Z j k * w l + v k * Z l i * w j := by
  let T := @action n
  let p := (dotProductBilin ℝ ℝ v).toContinuousLinearMap
  have hZ (u : Fin n → ℝ) : lam • Z *ᵥ u - A *ᵥ Z *ᵥ u = u - (v ⬝ᵥ u) • w := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ u) hz
    simpa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec] using hh
  have hp (u : Fin n → ℝ) : v ⬝ᵥ Z *ᵥ u = 0 := by rw [dotProduct_mulVec, hvz, zero_dotProduct]
  obtain ⟨l, W, l0, W0, hl, hW, eqn, first, second⟩ :=
    EigenpairPerturbation.exists_branch (T A) (T Z) lam w p hw hn hZ hp
  have hl' : ContDiffAt ℝ 2 l (T 0) := by simpa using hl
  have hW' : ContDiffAt ℝ 2 W (T 0) := by simpa using hW
  have dT : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.hasFDerivAt.fderiv
  refine ⟨l ∘ T, W ∘ T, by simpa using l0, by simpa using W0,
    hl'.comp 0 T.contDiff.contDiffAt, hW'.comp 0 T.contDiff.contDiffAt, ?_, ?_, ?_⟩
  · have tend : Tendsto T (𝓝 0) (𝓝 0) := by
      simpa using (T.continuous.continuousAt : ContinuousAt (⇑T) 0).tendsto
    filter_upwards [tend eqn] with H hH
    change (T (A + H)) (W (T H)) = l (T H) • W (T H) ∧ p (W (T H)) = 1
    rw [map_add]
    exact hH
  · intro i j
    have dx := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ => M (Matrix.single i j 1))
      ((hl'.differentiableAt (by simp)).hasFDerivAt.comp 0 T.hasFDerivAt).fderiv
    refine dx.trans ?_
    change fderiv ℝ l (T 0) (T (Matrix.single i j 1)) = _
    rw [map_zero]
    exact (first (T (Matrix.single i j 1))).1.trans (pair_single v w i j)
  · intro i j k l'
    refine (SecondDifferential.comp_apply (f := ⇑T) T.contDiff.contDiffAt hl'
      (Matrix.single i j 1) (Matrix.single k l' 1)).trans ?_
    erw [dT, fderiv_const_apply, map_zero, second]
    simp only [zero_apply, map_zero, add_zero]
    exact congrArg₂ (· + ·) (pair_two v w Z i j k l') (pair_two v w Z k l' i j)

private theorem on_entries (D : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    D M = ∑ i, ∑ j, M i j * D (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  congr 1
  funext i
  congr 1
  funext j
  have eq : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) := by
    simp [Matrix.smul_single]
  rw [eq, map_smul, smul_eq_mul]

/-- For a simple real eigenvalue `lam` of a finite stage matrix `A`, suppose the left and
right eigenvectors satisfy `vᵀ A = lam vᵀ`, `A w = lam w`, and `vᵀw = 1`. Put
`Z = (lam I - A + w vᵀ)⁻¹ - w vᵀ`. There is a twice continuously differentiable local
branch `L` of eigenvalues of `A + H`, with the stated entry gradient and mixed Hessian.
For a matrix increment `B` vanishing at `x`, differentiable nearby with its first derivative
differentiable at `x`, the parameter Hessian on two directions is the entry Hessian on the first
variations plus the sum of entry sensitivities times entry curvatures. If `lam > 0`, the logarithm
of this eigenvalue branch has the indicated Hessian. Simplicity and positivity alone do not
identify this branch with the demographic growth rate.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (12), (25), (38), (42) and (44),
doi:10.1111/2041-210X.12179; H. Caswell, *Matrix Population Models*, 2nd ed. (2001), §9.7.
The group-inverse and direction-pair formulations are derived here. -/
theorem simple_eigenvalue_sensitivities (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v w : Fin n → ℝ)
    (hs : A.charpoly.rootMultiplicity lam = 1) (hw : A *ᵥ w = lam • w)
    (hv : v ᵥ* A = lam • v) (hn : v ⬝ᵥ w = 1) :
    let P := vecMulVec w v
    let Z := (lam • 1 - A + P)⁻¹ - P
    ∃ (L : Matrix (Fin n) (Fin n) ℝ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ),
      L 0 = lam ∧ W 0 = w ∧ ContDiffAt ℝ 2 L 0 ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ H in 𝓝 0, (A + H) *ᵥ W H = L H • W H ∧ v ⬝ᵥ W H = 1) ∧
      (∀ i j, fderiv ℝ L 0 (Matrix.single i j 1) = v i * w j) ∧
      (∀ i j k l, fderiv ℝ (fderiv ℝ L) 0 (Matrix.single i j 1) (Matrix.single k l 1) =
        v i * Z j k * w l + v k * Z l i * w j) ∧
      ∀ {s : ℕ} (B : (Fin s → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x h k : Fin s → ℝ),
        B x = 0 → (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ B y) → DifferentiableAt ℝ (fderiv ℝ B) x →
        fderiv ℝ (fderiv ℝ (L ∘ B)) x h k =
          fderiv ℝ (fderiv ℝ L) 0 (fderiv ℝ B x h) (fderiv ℝ B x k) +
            ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ B) x h k) i j * (v i * w j) ∧
        (0 < lam → fderiv ℝ (fderiv ℝ (fun y => Real.log (L (B y)))) x h k =
          fderiv ℝ (fderiv ℝ (L ∘ B)) x h k / lam -
          fderiv ℝ (L ∘ B) x h * fderiv ℝ (L ∘ B) x k / lam ^ 2) := by
  obtain ⟨_, hz, _, hvz, _, _⟩ := EigenpairPerturbation.reduced_resolvent A lam v w hs hw hv hn
  obtain ⟨L, W, hl, hw₀, hlreg, hwreg, heig, hd, hh⟩ :=
    entry_sensitivities A _ lam v w hw hn hz hvz
  refine ⟨L, W, hl, hw₀, hlreg, hwreg, heig, hd, hh, ?_⟩
  intro s B x h k h0 hB dB
  have hL : ContDiffAt ℝ 2 L (B x) := h0 ▸ hlreg
  have ld : ∀ᶠ z in 𝓝 (B x), DifferentiableAt ℝ L z :=
    (hL.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
  obtain ⟨dcomp, hcomp⟩ := SecondDifferential.comp_at hB dB ld
    ((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
  constructor
  · rw [hcomp, h0]
    apply congrArg (_ + ·)
    have hsum := on_entries (fderiv ℝ L 0) (fderiv ℝ (fderiv ℝ B) x h k)
    simp only [hd] at hsum
    exact hsum
  · intro pos
    have dB₀ : DifferentiableAt ℝ B x := mem_of_mem_nhds hB
    have cont := dB₀.continuousAt
    have d : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (L ∘ B) y := by
      filter_upwards [hB, cont ld] with y hdB hdL
      exact (show DifferentiableAt ℝ L (B y) from hdL).comp y hdB
    simpa only [Function.comp_apply, h0, hl] using
      SecondDifferential.log_at d dcomp (by simpa [h0, hl] using pos) h k

/-- For a simple real eigenvalue of a stage matrix with right and left eigenvectors at the
base point satisfying `vᵀw = eᵀw = 1` (`e` is all ones), there are twice continuously
differentiable local right and left eigenvector branches of `A + H` for the same eigenvalue
branch. Both normalizations hold throughout a neighborhood, not just at its center.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (12)–(14), doi:10.1111/2041-210X.12179.
The simultaneous local construction justifying differentiation is derived here. -/
theorem normalized_branches (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v w : Fin n → ℝ)
    (hs : A.charpoly.rootMultiplicity lam = 1) (hw : A *ᵥ w = lam • w)
    (hv : v ᵥ* A = lam • v) (hn : v ⬝ᵥ w = 1) (he : (1 : Fin n → ℝ) ⬝ᵥ w = 1) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ → ℝ) (W V : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ),
      L 0 = lam ∧ W 0 = w ∧ V 0 = v ∧ ContDiffAt ℝ 2 L 0 ∧ ContDiffAt ℝ 2 W 0 ∧
      ContDiffAt ℝ 2 V 0 ∧ ∀ᶠ H in 𝓝 0, (A + H) *ᵥ W H = L H • W H ∧
        V H ᵥ* (A + H) = L H • V H ∧ (1 : Fin n → ℝ) ⬝ᵥ W H = 1 ∧ V H ⬝ᵥ W H = 1 := by
  obtain ⟨L, W, l0, w0, hl, hwreg, right, _⟩ :=
    simple_eigenvalue_sensitivities A lam v w hs hw hv hn
  obtain ⟨J, Y, _, y0, _, hyreg, left, _⟩ := simple_eigenvalue_sensitivities Aᵀ lam w v
    (by simpa using hs) (by simpa [mulVec_transpose] using hv)
    (by simpa [vecMul_transpose] using hw) ((dotProduct_comm w v).trans hn)
  let T := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let Q := Y ∘ T
  have q0 : Q 0 = v := by simpa [Q] using y0
  have hy' : ContDiffAt ℝ 2 Y (T 0) := by simpa using hyreg
  have qreg : ContDiffAt ℝ 2 Q 0 := hy'.comp 0 T.contDiff.contDiffAt
  let S := (dotProductBilin ℝ ℝ (m := Fin n) (A := ℝ)).toContinuousBilinearMap
  let e : Fin n → ℝ := 1
  let a := fun H => (S e) (W H)
  let b := fun H => (S (Q H)) (W H)
  have a0 : a 0 = 1 := by change e ⬝ᵥ W 0 = 1; rw [w0]; exact he
  have b0 : b 0 = 1 := by change Q 0 ⬝ᵥ W 0 = 1; rw [q0, w0]; exact hn
  have ha : ContDiffAt ℝ 2 a 0 := (S e).contDiff.contDiffAt.comp 0 hwreg
  have hb : ContDiffAt ℝ 2 b 0 := (S.contDiff.contDiffAt.comp 0 qreg).clm_apply hwreg
  have za : a 0 ≠ 0 := a0.trans_ne one_ne_zero
  have zb : b 0 ≠ 0 := b0.trans_ne one_ne_zero
  refine ⟨L, fun H => (a H)⁻¹ • W H, fun H => (a H / b H) • Q H, l0, by simp [a0, w0],
    by simp [a0, b0, q0], hl, (ha.inv za).smul hwreg, (ha.div hb zb).smul qreg, ?_⟩
  have tend : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa using (T.continuous.continuousAt : ContinuousAt (⇑T) 0).tendsto
  filter_upwards [right, tend left, ha.continuousAt.eventually_ne za,
    hb.continuousAt.eventually_ne zb] with H hr ht hna hnb
  have lt' : Q H ᵥ* (A + H) = J (T H) • Q H := by
    have ht' : (Aᵀ + Hᵀ) *ᵥ Q H = J (T H) • Q H := ht.1
    simpa only [← transpose_add, mulVec_transpose] using ht'
  have vals : J (T H) = L H := by
    have ident := dotProduct_mulVec (Q H) (A + H) (W H)
    rw [hr.1, lt', dotProduct_smul, smul_dotProduct] at ident
    exact mul_right_cancel₀ hnb ident.symm
  rw [vals] at lt'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mulVec_smul, hr.1, smul_comm]
  · rw [smul_vecMul, lt', smul_comm]
  · rw [dotProduct_smul]; change (a H)⁻¹ * a H = 1; exact inv_mul_cancel₀ hna
  · rw [smul_dotProduct, dotProduct_smul]
    change (a H / b H) * ((a H)⁻¹ * b H) = 1
    field_simp

end PopulationGrowth
