/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.QuantumInformation.Circuit.PauliRotation
public import MathlibExt.QuantumInformation.Finite.PartialTrace
public import MathlibExt.QuantumInformation.Steering.LocalHiddenState

import MathlibExt.QuantumInformation.Finite.ProjectiveMeasurement
import MathlibExt.QuantumInformation.Steering.Measurement

/-!
# Two-projective steering of Bell-diagonal states

A physical two-qubit Bell-diagonal state is steerable by two projective
measurements exactly when the two largest eigenvalues of its correlation Gram
matrix sum to more than one. The criterion uses the finite steering assemblage
and local hidden-state API. A witness-level equivalence regroups arbitrary
summable hidden operators into the four deterministic response strategies.

This adapts this repository's formalization of Quan Quan, Huangjun Zhu,
Si-Yuan Liu, Shao-Ming Fei, Heng Fan and Wen-Li Yang's paper
*Steering Bell-diagonal states* (arXiv:1601.00113v2), Theorem 1,
`FormalizedPapers/QuantumInformation/QuanZhuLiuFeiFanYang2016/SteeringBellDiagonal/Main.lean`.
The producer of the supplied legacy proof is unknown.
-/

noncomputable section

open scoped ComplexOrder
open Matrix QuantumInformation.Circuit QuantumInformation.Finite

namespace QuantumInformation.Steering

private abbrev BlochSpace := EuclideanSpace ℝ (Fin 3)
private abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def qubitMatrix (a : ℝ) (v : BlochSpace) : QubitMatrix :=
  !![((a + v 2 : ℝ) : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
     (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, ((a - v 2 : ℝ) : ℂ)]

private def pauliMatrices : Fin 3 → QubitMatrix :=
  ![pauliMatrix .X, pauliMatrix .Y, pauliMatrix .Z]

/-- The two-qubit density operator `(I ⊗ I + ∑ᵢⱼ Tᵢⱼ σᵢ ⊗ σⱼ) / 4`.
Positive semidefiniteness is the physicality condition on the correlation matrix `T`. -/
@[expose] public def bellDensity (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliMatrix .X, pauliMatrix .Y, pauliMatrix .Z]
  (1 / 4 : ℂ) • (1 + ∑ i, ∑ j, (T i j : ℂ) • Matrix.kronecker (σ i) (σ j))

private lemma bellDensity_eq (T : Matrix (Fin 3) (Fin 3) ℝ) :
    bellDensity T = (1 / 4 : ℂ) • (1 + ∑ i, ∑ j, (T i j : ℂ) •
      Matrix.kronecker (pauliMatrices i) (pauliMatrices j)) :=
  rfl

private def aliceProjector (e : BlochSpace) (a : Bool) : QubitMatrix :=
  qubitMatrix (1 / 2) ((if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • e)

/-- Bob's subnormalized conditional state `ρ_{±|e} = tr_A[(A_{±|e} ⊗ I) ρ]`. -/
private def conditionalState (T : Matrix (Fin 3) (Fin 3) ℝ) (e : BlochSpace) (a : Bool) : QubitMatrix :=
  partialTraceRight (Matrix.kronecker (aliceProjector e a) (1 : QubitMatrix) * bellDensity T)

/-- Eigenvalues of the real correlation Gram matrix `T Tᵀ`, in decreasing order. -/
@[expose] public def correlationEigenvalues (T : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self T).eigenvalues₀

private def conditionalQubit (r : BlochSpace) (a : Bool) : QubitMatrix :=
  qubitMatrix (1 / 4) ((if a then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • r)

private lemma bloch_norm_sq (v : BlochSpace) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  simpa [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq v

private lemma qubit_hermitian (a : ℝ) (v : BlochSpace) :
    (qubitMatrix a v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitMatrix, Matrix.conjTranspose_apply, Complex.conj_ofReal,
      Complex.conj_I, sub_eq_add_neg]

private lemma qubit_trace (a : ℝ) (v : BlochSpace) :
    (qubitMatrix a v).trace = ((2 * a : ℝ) : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two, qubitMatrix]
  ring

private lemma qubit_det (a : ℝ) (v : BlochSpace) :
    (qubitMatrix a v).det = ((a ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [bloch_norm_sq]
  simp only [Matrix.det_fin_two, qubitMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  apply Complex.ext <;> simp [pow_two] <;> ring

private lemma qubit_positive_iff (a : ℝ) (v : BlochSpace) :
    (qubitMatrix a v).PosSemidef ↔ ‖v‖ ≤ a := by
  constructor
  · intro h
    have ht := h.trace_nonneg
    have hd := h.det_nonneg
    rw [qubit_trace] at ht
    rw [qubit_det] at hd
    have ht' : 0 ≤ 2 * a := by exact_mod_cast ht
    have hd' : 0 ≤ a ^ 2 - ‖v‖ ^ 2 := by exact_mod_cast hd
    nlinarith [norm_nonneg v]
  · intro h
    let H := qubit_hermitian a v
    have hs := H.trace_eq_sum_eigenvalues
    have hp := H.det_eq_prod_eigenvalues
    rw [qubit_trace, Fin.sum_univ_two] at hs
    rw [qubit_det, Fin.prod_univ_two] at hp
    have hs' : H.eigenvalues 0 + H.eigenvalues 1 = 2 * a := by
      simpa using congrArg Complex.re hs.symm
    have hp' : H.eigenvalues 0 * H.eigenvalues 1 = a ^ 2 - ‖v‖ ^ 2 := by
      simpa [pow_two] using congrArg Complex.re hp.symm
    have ha : 0 ≤ a := (norm_nonneg v).trans h
    have hd : 0 ≤ H.eigenvalues 0 * H.eigenvalues 1 := by
      nlinarith [norm_nonneg v]
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    change 0 ≤ H.eigenvalues i
    rcases mul_nonneg_iff.mp hd with hpos | hneg
    · fin_cases i
      · exact hpos.1
      · exact hpos.2
    · fin_cases i
      · change 0 ≤ H.eigenvalues 0
        linarith [hneg.1, hneg.2]
      · change 0 ≤ H.eigenvalues 1
        linarith [hneg.1, hneg.2]

private def qubitCoordinates (M : QubitMatrix) : ℝ × BlochSpace :=
  ((M 0 0).re / 2 + (M 1 1).re / 2,
    WithLp.toLp 2 ![(M 0 1).re, -(M 0 1).im,
      (M 0 0).re / 2 - (M 1 1).re / 2])

private lemma coordinates_qubit (a : ℝ) (v : BlochSpace) :
    qubitCoordinates (qubitMatrix a v) = (a, v) := by
  apply Prod.ext
  · simp [qubitCoordinates, qubitMatrix]
    ring
  · ext i
    fin_cases i <;> simp [qubitCoordinates, qubitMatrix]
    ring

private lemma qubit_coordinates (M : QubitMatrix) (hM : M.IsHermitian) :
    qubitMatrix (qubitCoordinates M).1 (qubitCoordinates M).2 = M := by
  have h00 := congrArg Complex.im (congrFun (congrFun hM.eq 0) 0)
  have h11 := congrArg Complex.im (congrFun (congrFun hM.eq 1) 1)
  have h01r := congrArg Complex.re (congrFun (congrFun hM.eq 0) 1)
  have h01i := congrArg Complex.im (congrFun (congrFun hM.eq 0) 1)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
    Complex.conj_re] at h00 h11 h01r h01i
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qubitMatrix, qubitCoordinates] <;> linarith

private def qubitLinear : (ℝ × BlochSpace) →ₗ[ℝ] QubitMatrix where
  toFun z := qubitMatrix z.1 z.2
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitMatrix] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitMatrix, Complex.real_smul] <;> ring

private def coordinatesLinear : QubitMatrix →ₗ[ℝ] (ℝ × BlochSpace) where
  toFun := qubitCoordinates
  map_add' x y := by
    apply Prod.ext
    · simp [qubitCoordinates]
      ring
    · ext i
      fin_cases i <;> simp [qubitCoordinates] <;> ring
  map_smul' c x := by
    apply Prod.ext
    · simp [qubitCoordinates, Complex.real_smul]
      ring
    · ext i
      fin_cases i <;> simp [qubitCoordinates, Complex.real_smul]
      ring

private lemma coordinates_positive (M : QubitMatrix) (hM : M.PosSemidef) :
    ‖(qubitCoordinates M).2‖ ≤ (qubitCoordinates M).1 := by
  apply (qubit_positive_iff _ _).mp
  rwa [qubit_coordinates M hM.isHermitian]

private lemma qubit_identity : qubitMatrix (1 / 2) 0 = (1 / 2 : ℝ) • (1 : QubitMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitMatrix]

private lemma partial_trace_tensor (A B : QubitMatrix) :
    partialTraceRight (Matrix.kronecker A B) = A.trace • B := by
  ext i j
  simp [partialTraceRight, Matrix.trace]
  ring

private lemma partial_trace_identity :
    partialTraceRight (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = (2 : ℂ) •
      (1 : QubitMatrix) := by
  rw [← Matrix.one_kronecker_one]
  change partialTraceRight (Matrix.kronecker (1 : QubitMatrix) (1 : QubitMatrix)) = _
  rw [partial_trace_tensor]
  simp

private lemma pauliMatrices_eq (j : Fin 3) :
    pauliMatrices j =
      (![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] :
        Fin 3 → QubitMatrix) j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrices, pauliMatrix]

private lemma pauli_trace (j : Fin 3) : (pauliMatrices j).trace = 0 := by
  fin_cases j <;> simp [pauliMatrices_eq, Matrix.trace, Fin.sum_univ_two]

private lemma qubit_pauli_expansion (a : ℝ) (v : BlochSpace) :
    qubitMatrix a v = (a : ℂ) • (1 : QubitMatrix) +
      ∑ j, (v j : ℂ) • pauliMatrices j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitMatrix, pauliMatrices_eq, Fin.sum_univ_three] <;> ring

private lemma qubit_pauli_trace (a : ℝ) (v : BlochSpace) (j : Fin 3) :
    (qubitMatrix a v * pauliMatrices j).trace = ((2 * v j : ℝ) : ℂ) := by
  fin_cases j <;> rw [pauliMatrices_eq]
  all_goals
    apply Complex.ext <;>
      simp [qubitMatrix, Matrix.trace, Fin.sum_univ_two]; ring

private lemma bell_trace (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (bellDensity T).trace = 1 := by
  have htrace (i j : Fin 3) :
      (Matrix.kronecker (pauliMatrices i) (pauliMatrices j)).trace = 0 := by
    calc
      _ = (pauliMatrices i).trace * (pauliMatrices j).trace := Matrix.trace_kronecker _ _
      _ = 0 := by rw [pauli_trace, zero_mul]
  simp only [bellDensity_eq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, htrace,
    smul_zero, Finset.sum_const_zero, add_zero, Matrix.trace_one]
  norm_num

private lemma bell_marginal (T : Matrix (Fin 3) (Fin 3) ℝ) :
    partialTraceRight (bellDensity T) = (1 / 2 : ℝ) • (1 : QubitMatrix) := by
  change partialTraceRightLinear (bellDensity T) = _
  simp only [bellDensity_eq, map_smul, map_add, map_sum]
  change (1 / 4 : ℂ) • (partialTraceRight 1 +
    ∑ i, ∑ j, (T i j : ℂ) • partialTraceRight (Matrix.kronecker (pauliMatrices i) (pauliMatrices j))) = _
  simp only [partial_trace_tensor, pauli_trace, zero_smul, partial_trace_identity]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private lemma conditional_tensor_expansion (T : Matrix (Fin 3) (Fin 3) ℝ) (A : QubitMatrix) :
    partialTraceRight (Matrix.kronecker A (1 : QubitMatrix) * bellDensity T) =
      (1 / 4 : ℂ) • (A.trace • (1 : QubitMatrix) +
        ∑ i, ∑ j, (T i j : ℂ) • ((A * pauliMatrices i).trace • pauliMatrices j)) := by
  have hmul (i j : Fin 3) :
      Matrix.kronecker A (1 : QubitMatrix) * Matrix.kronecker (pauliMatrices i) (pauliMatrices j) =
        Matrix.kronecker (A * pauliMatrices i) (pauliMatrices j) := by
    simpa only [Matrix.kronecker, Matrix.one_mul] using
      (Matrix.mul_kronecker_mul A (pauliMatrices i) (1 : QubitMatrix) (pauliMatrices j)).symm
  simp only [bellDensity_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
    partialTraceRight_smul, partialTraceRight_add, partialTraceRight_sum, hmul, partial_trace_tensor]

private lemma conditional_qubit_expansion (T : Matrix (Fin 3) (Fin 3) ℝ)
    (a : ℝ) (v : BlochSpace) :
    partialTraceRight (Matrix.kronecker (qubitMatrix a v) (1 : QubitMatrix) * bellDensity T) =
      qubitMatrix (a / 2) ((1 / 2 : ℝ) • T.transpose.toEuclideanLin v) := by
  rw [conditional_tensor_expansion, qubit_trace]
  simp only [qubit_pauli_trace]
  rw [qubit_pauli_expansion, smul_add, Finset.smul_sum]
  congr 1
  · ext i j
    simp
    ring
  · simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [smul_smul, Matrix.toLpLin_apply, PiLp.smul_apply,
      mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul]
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

private lemma conditional_formula (T : Matrix (Fin 3) (Fin 3) ℝ) (e : BlochSpace) (a : Bool) :
    conditionalState T e a = conditionalQubit (T.transpose.toEuclideanLin e) a := by
  unfold conditionalState aliceProjector
  rw [conditional_qubit_expansion]
  unfold conditionalQubit
  congr 1
  · norm_num
  · rw [map_smul, smul_smul]
    cases a <;> norm_num

private lemma alice_projector_positive (e : BlochSpace) (a : Bool) (he : ‖e‖ = 1) :
    (aliceProjector e a).PosSemidef := by
  unfold aliceProjector
  rw [qubit_positive_iff, norm_smul, he]
  cases a <;> norm_num

private lemma alice_projector_sum (e : BlochSpace) :
    aliceProjector e false + aliceProjector e true = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [aliceProjector, qubitMatrix]
  ring

private def bellDensityState (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) : DensityMatrix (Fin 2 × Fin 2) where
  mat := bellDensity T
  posSemidef := hstate
  trace_one := bell_trace T

private lemma qubit_square (a : ℝ) (v : BlochSpace) :
    qubitMatrix a v * qubitMatrix a v = qubitMatrix (a ^ 2 + ‖v‖ ^ 2) ((2 * a) • v) := by
  rw [bloch_norm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qubitMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> ring

private def aliceMeasurement (e : BlochSpace) (he : ‖e‖ = 1) :
    {M : POVM (Fin 2) Bool // M.IsProjective} := by
  refine ⟨{ toFun := aliceProjector e
            posSemidef := fun a => alice_projector_positive e a he
            sum_eq_one := ?_ }, ?_⟩
  · rw [Fintype.sum_bool, add_comm, alice_projector_sum]
  · intro a
    change aliceProjector e a * aliceProjector e a = aliceProjector e a
    unfold aliceProjector
    rw [qubit_square, norm_smul, he, smul_smul]
    cases a <;> norm_num

/-- Bob's assemblage for the two projective measurements along the unit Bloch
directions `e` (setting `false`) and `f` (setting `true`). The outcome `true`
selects the positive axis. -/
public def conditionalAssemblage (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) (e f : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) : Assemblage Bool Bool (Fin 2) :=
  inducedAssemblage (bellDensityState T hstate)
    (fun x => (aliceMeasurement (if x then f else e) (by cases x <;> assumption)).val)

/-- The conditional operator is the partial trace of the density operator
multiplied on Alice's side by the selected Bloch projector. -/
public theorem conditionalAssemblage_sigma (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) (e f : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (x a : Bool) :
    (conditionalAssemblage T hstate e f he hf).sigma x a =
      let v : EuclideanSpace ℝ (Fin 3) :=
        (if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (if x then f else e)
      partialTraceRight (Matrix.kronecker
        !![((1 / 2 + v 2 : ℝ) : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
           (v 0 : ℂ) + (v 1 : ℂ) * Complex.I, ((1 / 2 - v 2 : ℝ) : ℂ)]
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * bellDensity T) := by
  rfl

/-- Both settings have Bob's reduced density operator as their marginal. -/
public theorem conditionalAssemblage_marginal (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) (e f : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (x : Bool) :
    (conditionalAssemblage T hstate e f he hf).marginal x =
      partialTraceRight (bellDensity T) := by
  let ρ := bellDensityState T hstate
  let M (y : Bool) := (aliceMeasurement (if y then f else e) (by cases y <;> assumption)).val
  change marginalMat (steeredMatrix ρ M) x = partialTraceRight ρ.mat
  exact marginalMat_steeredMatrix ρ M x

private lemma conditionalAssemblage_bloch (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) (e f : BlochSpace)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (x a : Bool) :
    (conditionalAssemblage T hstate e f he hf).sigma x a =
      conditionalQubit (if x then T.transpose.toEuclideanLin f else T.transpose.toEuclideanLin e)
        a := by
  change conditionalState T (if x then f else e) a = _
  rw [conditional_formula, apply_ite (T.transpose.toEuclideanLin : BlochSpace → BlochSpace)]

private lemma summable_weighted_psd {Λ : Type} {σ : Λ → QubitMatrix} {m : QubitMatrix}
    (hσ : ∀ l, (σ l).PosSemidef) (hsum : HasSum σ m) {w : Λ → ℝ}
    (hw : ∀ l, |w l| ≤ 1) : Summable (fun l => w l • σ l) := by
  let C := coordinatesLinear.toContinuousLinearMap
  let F := (LinearMap.fst ℝ ℝ BlochSpace).toContinuousLinearMap
  have hfirst : Summable (fun l => (qubitCoordinates (σ l)).1) :=
    (F.hasSum (C.hasSum hsum)).summable
  have hweights : Summable (fun l => w l • qubitCoordinates (σ l)) := by
    refine Summable.of_norm_bounded hfirst fun l => ?_
    have hvec := coordinates_positive (σ l) (hσ l)
    have hfirst_nonneg := (norm_nonneg _).trans hvec
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |w l| * ‖qubitCoordinates (σ l)‖ ≤ 1 * ‖qubitCoordinates (σ l)‖ :=
        mul_le_mul_of_nonneg_right (hw l) (norm_nonneg _)
      _ = (qubitCoordinates (σ l)).1 := by
        rw [one_mul, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hfirst_nonneg, max_eq_left hvec]
  convert qubitLinear.toContinuousLinearMap.summable hweights using 1
  funext l
  rw [map_smul]
  exact congrArg (w l • ·) (qubit_coordinates _ (hσ l).isHermitian).symm

private def deterministicResponse (d : Fin 4) (x : Bool) : Bool :=
  if x then ![false, true, false, true] d else ![false, false, true, true] d

/-- For two binary settings on a qubit, finite local hidden states are equivalent
to summable hidden operators indexed by an arbitrary type. The reverse direction
groups the operators by the four deterministic response functions. -/
public theorem isLHS_iff_exists_hasSum (S : Assemblage Bool Bool (Fin 2)) :
    IsLHS S ↔
      ∃ (Λ : Type) (σ : Λ → Matrix (Fin 2) (Fin 2) ℂ) (p : Bool → Bool → Λ → ℝ),
        (∀ l, (σ l).PosSemidef) ∧ HasSum σ (S.marginal false) ∧
        (∀ x a l, 0 ≤ p x a l) ∧ (∀ x l, p x false l + p x true l = 1) ∧
        (∀ x a, HasSum (fun l => p x a l • σ l) (S.sigma x a)) := by
  constructor
  · rintro ⟨k, H, response, hS⟩
    refine ⟨Fin k, H.state, fun x a l => (response l x).weights a, H.posSemidef, ?_,
      fun x a l => (response l x).weights_nonneg a, ?_, ?_⟩
    · have hmarginal : S.marginal false = marginalMat (lhsSigma H response) false := by
        change (∑ a : Bool, S.sigma false a) = ∑ a : Bool, lhsSigma H response false a
        exact Finset.sum_congr rfl fun a _ => hS false a
      rw [hmarginal, marginalMat_lhsSigma]
      exact hasSum_fintype _
    · intro x l
      rw [add_comm]
      simpa only [Fintype.sum_bool] using (response l x).total_of_fintype
    · intro x a
      rw [hS x a, lhsSigma_apply]
      exact hasSum_fintype _
  · rintro ⟨Λ, σ, p, hσ, hsum, hp, hnorm, hresponse⟩
    have hp_le (x a : Bool) (l : Λ) : p x a l ≤ 1 := by
      cases a
      · linarith [hnorm x l, hp x true l]
      · linarith [hnorm x l, hp x false l]
    let weight (d : Fin 4) (l : Λ) :=
      p false (deterministicResponse d false) l * p true (deterministicResponse d true) l
    have hweight_nonneg (d : Fin 4) (l : Λ) : 0 ≤ weight d l :=
      mul_nonneg (hp _ _ _) (hp _ _ _)
    have hweight_sum (l : Λ) : ∑ d, weight d l = 1 := by
      calc
        ∑ d, weight d l = (p false false l + p false true l) *
            (p true false l + p true true l) := by
          simp [Fin.sum_univ_four, weight, deterministicResponse]
          ring
        _ = 1 := by rw [hnorm, hnorm, one_mul]
    let τ (d : Fin 4) := ∑' l, weight d l • σ l
    have hτ (d : Fin 4) : HasSum (fun l => weight d l • σ l) (τ d) := by
      refine (summable_weighted_psd hσ hsum fun l => ?_).hasSum
      rw [abs_of_nonneg (hweight_nonneg d l)]
      exact ((mul_le_mul_of_nonneg_right (hp_le false _ l) (hp true _ l)).trans_eq
        (one_mul _)).trans (hp_le true _ l)
    have hτ_total : ∑ d, τ d = S.marginal false := by
      refine (hasSum_sum fun d _ => hτ d).unique ?_
      simpa only [← Finset.sum_smul, hweight_sum, one_smul] using hsum
    let H : HiddenStateEnsemble (Fin 4) (Fin 2) :=
      { state := τ
        posSemidef := fun d => _root_.PosSemidef.of_hasSum (hτ d) fun l => (hσ l).smul (hweight_nonneg d l)
        trace_one := by rw [hτ_total]; exact S.trace_one false }
    let response (d : Fin 4) (x : Bool) := Convexity.StdSimplex.single (R := ℝ)
      (deterministicResponse d x)
    refine ⟨4, H, response, fun x a => ?_⟩
    let indicator (d : Fin 4) : ℝ := if deterministicResponse d x = a then 1 else 0
    have hweights : ∀ d, (response d x).weights a = indicator d := by
      intro d
      simp [response, indicator, Convexity.StdSimplex.single, Finsupp.single_apply]
    have hsum_response (l : Λ) : ∑ d, indicator d * weight d l = p x a l := by
      cases x <;> cases a <;>
        simp [Fin.sum_univ_four, indicator, weight, deterministicResponse, ← mul_add, ← add_mul,
          hnorm]
    rw [lhsSigma_apply]
    change S.sigma x a = ∑ d, (response d x).weights a • τ d
    simp_rw [hweights]
    refine (hresponse x a).unique ?_
    have regrouped := hasSum_sum (fun d (_ : d ∈ Finset.univ) => (hτ d).const_smul (indicator d))
    simpa only [smul_smul, ← Finset.sum_smul, hsum_response] using regrouped

private lemma norm_signed_add (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u + v| + |u - v| ≤ 2 := by
  rcases le_total 0 (u + v) with ha | ha <;>
    rcases le_total 0 (u - v) with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [(abs_le.mp hu).2]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    linarith [(abs_le.mp hv).2]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith [(abs_le.mp hv).1]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith [(abs_le.mp hu).1]

private lemma local_model_bound (r s : BlochSpace) {Λ : Type} {σ : Λ → QubitMatrix}
    {p : Bool → Bool → Λ → ℝ} (hσ : ∀ l, (σ l).PosSemidef)
    (hs : HasSum σ ((1 / 2 : ℝ) • (1 : QubitMatrix))) (hp : ∀ x a l, 0 ≤ p x a l)
    (hpn : ∀ x l, p x false l + p x true l = 1)
    (hm : ∀ x a, HasSum (fun l => p x a l • σ l)
      (conditionalQubit (if x then s else r) a)) :
    ‖r + s‖ + ‖r - s‖ ≤ 2 := by
  let C := coordinatesLinear.toContinuousLinearMap
  let F := (LinearMap.fst ℝ ℝ BlochSpace).toContinuousLinearMap
  let V := (LinearMap.snd ℝ ℝ BlochSpace).toContinuousLinearMap
  let w : Λ → ℝ := fun l => (qubitCoordinates (σ l)).1
  let v : Λ → BlochSpace := fun l => (qubitCoordinates (σ l)).2
  let d : Bool → Λ → ℝ := fun x l => p x true l - p x false l
  have hw : HasSum w (1 / 2) := by
    have h' := F.hasSum (C.hasSum hs)
    have hid : F (C ((1 / 2 : ℝ) • (1 : QubitMatrix))) = (1 / 2 : ℝ) := by
      norm_num [F, C, coordinatesLinear, qubitCoordinates]
    rw [hid] at h'
    exact h'
  have hv : ∀ l, ‖v l‖ ≤ w l := fun l => coordinates_positive _ (hσ l)
  have hw0 : ∀ l, 0 ≤ w l := fun l => (norm_nonneg _).trans (hv l)
  have hd : ∀ x l, |d x l| ≤ 1 := by
    intro x l
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith [hp x true l, hp x false l, hpn x l]
  have hvsum (x : Bool) : HasSum (fun l => d x l • v l)
      ((1 / 2 : ℝ) • (if x then s else r)) := by
    have ht := V.hasSum (C.hasSum (hm x true))
    have hf := V.hasSum (C.hasSum (hm x false))
    have ht' : HasSum (fun l => p x true l • v l)
        ((1 / 4 : ℝ) • (if x then s else r)) := by
      simpa [V, C, coordinatesLinear, v, conditionalQubit, coordinates_qubit,
        ← LinearMap.map_smul] using ht
    have hf' : HasSum (fun l => p x false l • v l)
        (-(1 / 4 : ℝ) • (if x then s else r)) := by
      simpa [V, C, coordinatesLinear, v, conditionalQubit, coordinates_qubit,
        ← LinearMap.map_smul] using hf
    convert ht'.sub hf' using 1
    · funext l
      exact sub_smul _ _ _
    · module
  have ha : HasSum (fun l => (d false l + d true l) • v l)
      ((1 / 2 : ℝ) • (r + s)) := by
    convert (hvsum false).add (hvsum true) using 1
    · funext l
      exact add_smul _ _ _
    · simp only [Bool.false_eq_true, ↓reduceIte]
      module
  have hb : HasSum (fun l => (d false l - d true l) • v l)
      ((1 / 2 : ℝ) • (r - s)) := by
    convert (hvsum false).sub (hvsum true) using 1
    · funext l
      exact sub_smul _ _ _
    · simp only [Bool.false_eq_true, ↓reduceIte]
      module
  have hpoint (l : Λ) : ‖(d false l + d true l) • v l‖ +
      ‖(d false l - d true l) • v l‖ ≤ 2 * w l := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul]
    exact (mul_le_mul_of_nonneg_right
      (norm_signed_add _ _ (hd false l) (hd true l)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hv l) (by norm_num))
  have hab : (∑' l, ‖(d false l + d true l) • v l‖) +
      (∑' l, ‖(d false l - d true l) • v l‖) ≤ 1 := by
    have ht := hasSum_le hpoint (ha.summable.norm.hasSum.add hb.summable.norm.hasSum)
      (hw.mul_left 2)
    norm_num at ht
    exact ht
  have hna := norm_tsum_le_tsum_norm ha.summable.norm
  have hnb := norm_tsum_le_tsum_norm hb.summable.norm
  rw [ha.tsum_eq, norm_smul] at hna
  rw [hb.tsum_eq, norm_smul] at hnb
  norm_num at hna hnb
  linarith

private lemma local_model_of_bound (S : Assemblage Bool Bool (Fin 2)) (r s : BlochSpace)
    (hmarginal : S.marginal false = (1 / 2 : ℝ) • (1 : QubitMatrix))
    (hsigma : ∀ x a, S.sigma x a = conditionalQubit (if x then s else r) a)
    (h : ‖r + s‖ + ‖r - s‖ ≤ 2) : IsLHS S := by
  apply (isLHS_iff_exists_hasSum S).mpr
  rw [hmarginal]
  let c : ℝ := ‖r + s‖ / 2
  let z : Bool × Bool → ℝ × BlochSpace := fun l =>
    if l.1 then
      if l.2 then (c / 4, (1 / 8 : ℝ) • (r + s))
      else ((1 - c) / 4, (1 / 8 : ℝ) • (r - s))
    else
      if l.2 then ((1 - c) / 4, -(1 / 8 : ℝ) • (r - s))
      else (c / 4, -(1 / 8 : ℝ) • (r + s))
  let p : Bool → Bool → Bool × Bool → ℝ := fun x a l =>
    if (if x then l.2 else l.1) = a then 1 else 0
  let Q := qubitLinear.toContinuousLinearMap
  have hz : ∀ l, (Q (z l)).PosSemidef := by
    rintro ⟨a, b⟩
    change (qubitMatrix (z (a, b)).1 (z (a, b)).2).PosSemidef
    rw [qubit_positive_iff]
    cases a <;> cases b <;>
      simp only [z, Bool.false_eq_true, ↓reduceIte]
    all_goals rw [norm_smul]
    all_goals norm_num only [Real.norm_eq_abs, abs_neg, abs_div, one_div]
    all_goals dsimp [c]; linarith
  have hsum : HasSum z ((1 / 2 : ℝ), (0 : BlochSpace)) := by
    convert hasSum_fintype z using 1
    symm
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, z, Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add]
      module
  refine ⟨Bool × Bool, fun l => Q (z l), p, hz, ?_, ?_, ?_, ?_⟩
  · simpa only [Q, LinearMap.coe_toContinuousLinearMap', qubitLinear,
      LinearMap.coe_mk, AddHom.coe_mk, qubit_identity] using Q.hasSum hsum
  · intro x a l
    exact ite_nonneg (by norm_num) (by norm_num)
  · intro x l
    rcases l with ⟨a, b⟩
    cases x <;> cases a <;> cases b <;> norm_num [p]
  · intro x a
    rw [hsigma x a]
    have hc : HasSum (fun l => p x a l • z l)
        ((1 / 4 : ℝ), (if a then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) •
          (if x then s else r)) := by
      convert hasSum_fintype (fun l => p x a l • z l) using 1
      symm
      cases x <;> cases a <;>
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, p, z, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, one_smul, zero_smul,
          add_zero, zero_add]
      all_goals apply Prod.ext
      all_goals simp only [Prod.fst_add, Prod.snd_add]
      all_goals first | (solve | ring) | module
    simpa only [map_smul, Q, LinearMap.coe_toContinuousLinearMap', qubitLinear,
      LinearMap.coe_mk, AddHom.coe_mk, conditionalQubit] using Q.hasSum hc

private lemma gram_inner (T : Matrix (Fin 3) (Fin 3) ℝ) (x y : BlochSpace) :
    inner ℝ (T.transpose.toEuclideanLin x) (T.transpose.toEuclideanLin y) =
      inner ℝ x ((T * T.conjTranspose).toEuclideanLin y) := by
  simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]

private lemma spectral_representation (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ BlochSpace,
      Antitone (correlationEigenvalues T) ∧
      (∀ i, 0 ≤ correlationEigenvalues T i) ∧
      (∀ x y : BlochSpace,
        inner ℝ (T.transpose.toEuclideanLin x) (T.transpose.toEuclideanLin y) =
          ∑ i, correlationEigenvalues T i * B.repr x i * B.repr y i) := by
  let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_mul_conjTranspose_self T)
  let B := H.eigenvectorBasis finrank_euclideanSpace
  refine ⟨B, (Matrix.isHermitian_mul_conjTranspose_self T).eigenvalues₀_antitone, ?_, ?_⟩
  · intro i
    have he := H.apply_eigenvectorBasis finrank_euclideanSpace i
    change (T * T.conjTranspose).toEuclideanLin (B i) =
      correlationEigenvalues T i • B i at he
    have hn := B.orthonormal.1 i
    have hi := gram_inner T (B i) (B i)
    rw [he, real_inner_smul_right] at hi
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hi
    rw [← hi]
    exact sq_nonneg _
  · intro x y
    rw [gram_inner]
    rw [← B.repr.inner_map_map x ((T * T.conjTranspose).toEuclideanLin y)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    have he := H.eigenvectorBasis_apply_self_apply finrank_euclideanSpace y i
    change B.repr ((T * T.conjTranspose).toEuclideanLin y) i =
      correlationEigenvalues T i * B.repr y i at he
    rw [he]
    exact mul_right_comm _ _ _

private lemma repr_sq_sum (B : OrthonormalBasis (Fin 3) ℝ BlochSpace) (x : BlochSpace) :
    ∑ i, (B.repr x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq, B.repr.norm_map]

private lemma pair_bessel (c d z : BlochSpace) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hcd : inner ℝ c d = 0) :
    (inner ℝ c z) ^ 2 + (inner ℝ d z) ^ 2 ≤ ‖z‖ ^ 2 := by
  have hdc : inner ℝ d c = 0 := by rw [real_inner_comm, hcd]
  have hcz : inner ℝ z c = inner ℝ c z := real_inner_comm _ _
  have hdz : inner ℝ z d = inner ℝ d z := real_inner_comm _ _
  have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
  have hd2 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
  have hr := real_inner_self_nonneg (x := z - (inner ℝ c z • c + inner ℝ d z • d))
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hcd, hdc, hcz, hdz,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_zero, zero_add, add_zero] at hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg (inner ℝ c z)),
    mul_nonneg (sub_nonneg.mpr hd2) (sq_nonneg (inner ℝ d z))]

private lemma two_energy_bound (L : BlochSpace →ₗ[ℝ] BlochSpace)
    (B : OrthonormalBasis (Fin 3) ℝ BlochSpace) (ev : Fin 3 → ℝ)
    (horder : Antitone ev) (hpos : ∀ i, 0 ≤ ev i)
    (he : ∀ x : BlochSpace, ‖L x‖ ^ 2 = ∑ i, ev i * (B.repr x i) ^ 2)
    (c d : BlochSpace) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hcd : inner ℝ c d = 0) :
    ‖L c‖ ^ 2 + ‖L d‖ ^ 2 ≤ ev 0 + ev 1 := by
  have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
  have hd2 : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
  have hs : ∑ i, ((B.repr c i) ^ 2 + (B.repr d i) ^ 2) ≤ 2 := by
    rw [Finset.sum_add_distrib, repr_sq_sum, repr_sq_sum]
    linarith
  have h0 : (B.repr c 0) ^ 2 + (B.repr d 0) ^ 2 ≤ 1 := by
    have h := pair_bessel c d (B 0) hc hd hcd
    simpa only [B.repr_apply_apply, real_inner_comm c, real_inner_comm d,
      B.orthonormal.1, one_pow] using h
  have h01 : 0 ≤ ev 0 - ev 1 := sub_nonneg.mpr (horder (by norm_num))
  have h12 : 0 ≤ ev 1 - ev 2 := sub_nonneg.mpr (horder (by norm_num))
  have h2 : 0 ≤ (B.repr c 2) ^ 2 + (B.repr d 2) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh0 := mul_nonneg h01 (sub_nonneg.mpr h0)
  have hh2 := mul_nonneg h12 h2
  have hhs := mul_nonneg (hpos 1) (sub_nonneg.mpr hs)
  rw [he c, he d]
  simp only [Fin.sum_univ_three] at hs hhs ⊢
  nlinarith

private lemma normalized_norm_le (x : BlochSpace) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_smul_inv_norm (𝕜 := ℝ) hx).le

private lemma norm_smul_normalized (x : BlochSpace) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma perimeter_bound (L : BlochSpace →ₗ[ℝ] BlochSpace)
    (B : OrthonormalBasis (Fin 3) ℝ BlochSpace) (ev : Fin 3 → ℝ)
    (horder : Antitone ev) (hpos : ∀ i, 0 ≤ ev i)
    (he : ∀ x : BlochSpace, ‖L x‖ ^ 2 = ∑ i, ev i * (B.repr x i) ^ 2)
    (hs : ev 0 + ev 1 ≤ 1) (e f : BlochSpace) (he1 : ‖e‖ = 1) (hf1 : ‖f‖ = 1) :
    ‖L e + L f‖ + ‖L e - L f‖ ≤ 2 := by
  let u := e + f
  let v := e - f
  let c := ‖u‖⁻¹ • u
  let d := ‖v‖⁻¹ • v
  have huv : inner ℝ u v = 0 := by
    dsimp [u, v]
    simp only [inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
      he1, hf1, one_pow, real_inner_comm f e]
    ring
  have hcd : inner ℝ c d = 0 := by
    simp only [c, d, real_inner_smul_left, real_inner_smul_right, huv, mul_zero]
  have hE : ‖L c‖ ^ 2 + ‖L d‖ ^ 2 ≤ 1 :=
    (two_energy_bound L B ev horder hpos he c d (normalized_norm_le _) (normalized_norm_le _)
      hcd).trans hs
  have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 4 := by
    dsimp [u, v]
    rw [norm_add_sq_real, norm_sub_sq_real, he1, hf1]
    ring
  have hLu : ‖L u‖ = ‖u‖ * ‖L c‖ := by
    conv_lhs => rw [← norm_smul_normalized u]
    rw [map_smul, norm_smul, norm_norm]
  have hLv : ‖L v‖ = ‖v‖ * ‖L d‖ := by
    conv_lhs => rw [← norm_smul_normalized v]
    rw [map_smul, norm_smul, norm_norm]
  have hsq : (‖L u‖ + ‖L v‖) ^ 2 ≤ 4 := by
    rw [hLu, hLv]
    have hcs := sq_nonneg (‖u‖ * ‖L d‖ - ‖v‖ * ‖L c‖)
    nlinarith [sq_nonneg ‖L c‖, sq_nonneg ‖L d‖]
  rw [← map_add, ← map_sub]
  change ‖L u‖ + ‖L v‖ ≤ 2
  nlinarith [norm_nonneg (L u), norm_nonneg (L v)]

private lemma perimeter_witness (L : BlochSpace →ₗ[ℝ] BlochSpace)
    (B : OrthonormalBasis (Fin 3) ℝ BlochSpace) (ev : Fin 3 → ℝ)
    (he : ∀ x y : BlochSpace, inner ℝ (L x) (L y) =
      ∑ i, ev i * B.repr x i * B.repr y i)
    (hs : 1 < ev 0 + ev 1) :
    ∃ e f : BlochSpace, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ 2 < ‖L e + L f‖ + ‖L e - L f‖ := by
  have h00 : ‖L (B 0)‖ ^ 2 = ev 0 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp [B.repr_self]
  have h11 : ‖L (B 1)‖ ^ 2 = ev 1 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp [B.repr_self]
  have h01 : inner ℝ (L (B 0)) (L (B 1)) = 0 := by
    rw [he]
    simp [B.repr_self]
  have ha : 1 < ‖L (B 0) + L (B 1)‖ := by
    have h := norm_add_sq_real (L (B 0)) (L (B 1))
    rw [h00, h11, h01] at h
    nlinarith [norm_nonneg (L (B 0) + L (B 1))]
  have hb : 1 < ‖L (B 0) - L (B 1)‖ := by
    have h := norm_sub_sq_real (L (B 0)) (L (B 1))
    rw [h00, h11, h01] at h
    nlinarith [norm_nonneg (L (B 0) - L (B 1))]
  exact ⟨B 0, B 1, B.orthonormal.1 0, B.orthonormal.1 1, by linarith⟩

/-- A physical Bell-diagonal state admits two projective measurements whose
assemblage has no local hidden-state model precisely when the two largest
eigenvalues of `T Tᵀ` sum to more than one. -/
public theorem twoProjectiveSteerable_iff (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hstate : (bellDensity T).PosSemidef) :
    (∃ (e f : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (hf : ‖f‖ = 1),
      ¬ IsLHS (conditionalAssemblage T hstate e f he hf)) ↔
    1 < correlationEigenvalues T 0 + correlationEigenvalues T 1 := by
  obtain ⟨B, hord, hpos, hrep⟩ := spectral_representation T
  have hsq (x : BlochSpace) : ‖T.transpose.toEuclideanLin x‖ ^ 2 =
      ∑ i, correlationEigenvalues T i * (B.repr x i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hrep]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  constructor
  · rintro ⟨e, f, he, hf, hn⟩
    by_contra hs
    apply hn
    apply local_model_of_bound (conditionalAssemblage T hstate e f he hf)
    · rw [conditionalAssemblage_marginal, bell_marginal]
    · exact conditionalAssemblage_bloch T hstate e f he hf
    · exact perimeter_bound _ B _ hord hpos hsq (le_of_not_gt hs) e f he hf
  · intro hs
    obtain ⟨e, f, he, hf, hperimeter⟩ := perimeter_witness _ B _ hrep hs
    refine ⟨e, f, he, hf, ?_⟩
    intro hLHS
    obtain ⟨Λ, σ, p, hσ, hsum, hp, htotal, hresponse⟩ := (isLHS_iff_exists_hasSum _).mp hLHS
    rw [conditionalAssemblage_marginal, bell_marginal] at hsum
    simp_rw [conditionalAssemblage_bloch] at hresponse
    exact (not_le.mpr hperimeter) (local_model_bound _ _ hσ hsum hp htotal hresponse)

end QuantumInformation.Steering
