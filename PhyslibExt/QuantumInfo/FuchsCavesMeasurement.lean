/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BhattacharyyaCoeff
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.Fidelity
import MathlibExt.LinearAlgebra.Matrix.OrthogonalCompact
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Fidelity as a minimum over measurements

## i. Overview

The unsquared fidelity is a lower bound on the classical overlap of the distributions of any
measurement. One orthonormal basis measurement attains equality, even for singular states.

## ii. Proof

For positive definite $A$, solve $GAG=B$ with $G$ positive. Positivity of the quadratic form
obtained from $(G+tI)A(G+tI)$ gives the inequality at each effect. An eigenbasis of $G$ attains
equality. Approximate singular $A$ by $A+tI$; compactness of the unitary group keeps the set
of matrices where a basis attains equality closed.
-/

noncomputable section

open Matrix Set Filter MathlibExt.Quantum.ClassicalFuchsVanDeGraaf
open scoped Matrix ComplexOrder Topology RealInnerProductSpace

namespace PhyslibExt.QuantumInfo.FuchsCaves

variable {d X : Type*} [Fintype d] [DecidableEq d] [Fintype X]

/-- Hermitian matrices in the state and measurement APIs. -/
private abbrev H (d : Type*) := HermitianMat d ℂ
/-- The underlying square complex matrices. -/
private abbrev M (d : Type*) := Matrix d d ℂ

/-- The real trace pairing, also used with products that are not Hermitian. -/
private def pair (E A : M d) : ℝ := (E * A).trace.re

/-- The overlap of the Born weights of two Hermitian matrices, without normalization. -/
private def cost (L : POVM X d) (A B : H d) :=
  ∑ i, Real.sqrt (pair (L.mats i).mat A.mat * pair (L.mats i).mat B.mat)

/-- The unsquared fidelity expression for unnormalized positive matrices. -/
private def fid (A B : H d) := (B.conj A.sqrt.mat).sqrt.trace

omit [DecidableEq d] in
private lemma pair_nonneg {E A : H d} (e : 0 ≤ E) (a : 0 ≤ A) : 0 ≤ pair E.mat A.mat := by
  change 0 ≤ RCLike.re (E.mat * A.mat).trace
  rw [← HermitianMat.inner_eq_re_trace]; exact HermitianMat.inner_ge_zero e a

/-- The coordinate projector on the basis vector with index `i`. -/
private def coord (i : d) : H d := HermitianMat.diagonal ℂ (Pi.single i 1)

omit [Fintype d] in
private lemma coord_mat (i : d) : (coord i).mat = single i i 1 := by
  ext a b; by_cases h : a = b <;> by_cases g : a = i <;>
    simp_all [coord, HermitianMat.diagonal, single, Pi.single_apply, eq_comm]

/-- **Measurement in the columns of a unitary matrix.** Its effect at index $i$ is the
orthogonal projector $U|i\rangle\langle i|U^*$ onto the corresponding basis vector.

Source: C. A. Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
University of New Mexico dissertation (1995),
[p. 116, after (4.72)](https://arxiv.org/pdf/quant-ph/9601020#page=125), for measurement in an
orthonormal basis. -/
@[expose] public def basisMeasurement (U : unitaryGroup d ℂ) : POVM d d where
  mats i := (HermitianMat.diagonal ℂ (Pi.single i 1)).conj U.val
  nonneg i := by
    apply HermitianMat.conj_nonneg; apply HermitianMat.diagonal_nonneg.mpr
    intro j; simp [Pi.single_apply]; split <;> norm_num
  normalized := by
    apply Subtype.ext
    calc
      _ = ∑ i : d, ((coord i).conj U.val).mat := HermitianMat.mat_finset_sum _ _
      _ = U.val * U.valᴴ := by
        simp only [HermitianMat.conj_apply, HermitianMat.mat_mk, coord_mat, ← Finset.sum_mul,
          ← Finset.mul_sum, sum_single_one, mul_one]
      _ = _ := by
        exact mem_unitaryGroup_iff.mp U.2

private lemma basis_pair (U : unitaryGroup d ℂ) (A : M d) (i : d) :
    pair ((basisMeasurement U).mats i).mat A = ((U.valᴴ * A * U.val) i i).re := by
  change ((U.val * (coord i).mat * U.valᴴ) * A).trace.re = _
  rw [coord_mat]; congr 1
  calc _ = ((single i i 1) * (U.valᴴ * A * U.val)).trace := by
             rw [mul_assoc U.val, trace_mul_cycle, trace_mul_cycle]; simp only [mul_assoc]
       _ = _ := by simp [trace_single_mul]

-- The positive Riccati solution provides a common certificate for all measurements.
private lemma riccati (A B : H d) (a : A.mat.PosDef) (b : 0 ≤ B) :
    ∃ G : H d, 0 ≤ G ∧ G.mat * A.mat * G.mat = B.mat ∧ pair A.mat G.mat = fid A B := by
  let S := A.sqrt
  let D := (B.conj S.mat).sqrt
  let T := S⁻¹
  let G := D.conj T.mat
  have ds : D.mat * D.mat = (B.conj S.mat).mat := HermitianMat.sqrt_sq (B.conj_nonneg _ b)
  have det : IsUnit S.mat.det := isUnit_iff_ne_zero.mpr (HermitianMat.sqrt_posDef a).det_pos.ne'
  have st : S.mat * T.mat = 1 := Matrix.mul_nonsing_inv S.mat det
  have ts : T.mat * S.mat = 1 := Matrix.nonsing_inv_mul S.mat det
  have ss : S.mat * S.mat = A.mat :=
    HermitianMat.sqrt_sq (HermitianMat.zero_le_iff.mpr a.posSemidef)
  have gm : G.mat = T.mat * D.mat * T.mat := by simp [G, HermitianMat.conj_apply]
  refine ⟨G, HermitianMat.conj_nonneg _ (HermitianMat.sqrt_nonneg _), ?_, ?_⟩
  · have mid : T.mat * A.mat * T.mat = 1 := by rw [← ss, ← mul_assoc, ts, one_mul, st]
    have lhs : G.mat * A.mat * G.mat = T.mat * (D.mat * D.mat) * T.mat := by
      rw [gm]; calc
        _ = T.mat * D.mat * (T.mat * A.mat * T.mat) * D.mat * T.mat := by simp only [mul_assoc]
        _ = _ := by rw [mid, mul_one]; simp only [mul_assoc]
    rw [lhs, ds]; change T.mat * (S.mat * B.mat * S.matᴴ) * T.mat = _
    rw [HermitianMat.conjTranspose_mat, ← mul_assoc, ← mul_assoc, ts, one_mul,
      mul_assoc, st, mul_one]
  · change (A.mat * G.mat).trace.re = D.trace
    have ag : A.mat * G.mat = S.mat * D.mat * T.mat := by
      rw [← ss, gm]; calc
        _ = S.mat * (S.mat * T.mat) * D.mat * T.mat := by simp only [mul_assoc]
        _ = _ := by rw [st, mul_one]
    rw [ag, trace_mul_cycle, ts, one_mul]; exact (HermitianMat.trace_eq_re_trace D).symm

omit [DecidableEq d] in
private lemma local_bound (G A E : H d) (a : 0 ≤ A) (e : 0 ≤ E) :
    (pair E.mat (G.mat * A.mat) + pair E.mat (A.mat * G.mat)) / 2 ≤
      Real.sqrt (pair E.mat A.mat * pair E.mat (G.mat * A.mat * G.mat)) := by
  classical
  let p := pair E.mat A.mat
  let q := pair E.mat (G.mat * A.mat * G.mat)
  let b := pair E.mat (G.mat * A.mat) + pair E.mat (A.mat * G.mat)
  have disc : discrim p b q ≤ 0 := discrim_le_zero (by
    intro t
    let T := G.mat + (t : ℂ) • (1 : M d)
    have h := pair_nonneg e (A.conj_nonneg T a)
    have ht : Tᴴ = T := by simp [T, conjTranspose_add, conjTranspose_smul]
    change 0 ≤ (E.mat * (T * A.mat * Tᴴ)).trace.re at h
    rw [ht] at h
    simp only [T, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.mul_im, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at h
    dsimp only [p, b, q, pair]; convert h using 1; ring)
  have hp := pair_nonneg e a
  have hq := pair_nonneg e (A.conj_nonneg G.mat a)
  change 0 ≤ pair E.mat (G.mat * A.mat * G.matᴴ) at hq; rw [HermitianMat.conjTranspose_mat] at hq
  change b/2 ≤ Real.sqrt (p*q)
  have rt := Real.sq_sqrt (mul_nonneg hp hq); have pos := Real.sqrt_nonneg (p*q)
  unfold discrim at disc; nlinarith

private lemma weights_sum (L : POVM X d) (Y : M d) : ∑ i, pair (L.mats i).mat Y = Y.trace.re := by
  simp only [pair, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul,
    ← HermitianMat.mat_finset_sum, L.normalized, HermitianMat.mat_one, one_mul]

private lemma lower_pd (A B : H d) (a : A.mat.PosDef) (b : 0 ≤ B) (L : POVM X d) :
    fid A B ≤ cost L A B := by
  obtain ⟨G, g, eq, tr⟩ := riccati A B a b
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ local_bound G A (L.mats i)
    (HermitianMat.zero_le_iff.mpr a.posSemidef) (L.nonneg i))
  simp only [← Finset.sum_div, Finset.sum_add_distrib, weights_sum, eq,
    trace_mul_comm G.mat A.mat] at h
  rw [← tr]; change (A.mat * G.mat).trace.re ≤ _; dsimp only [cost]; linarith

private lemma attain_pd (A B : H d) (a : A.mat.PosDef) (b : 0 ≤ B) :
    ∃ U : unitaryGroup d ℂ, cost (basisMeasurement U) A B = fid A B := by
  obtain ⟨G, g, eq, tr⟩ := riccati A B a b
  let U := G.H.eigenvectorUnitary
  let D := diagonal (fun i ↦ (G.H.eigenvalues i : ℂ))
  have sp : G.mat = U.val * D * U.valᴴ := G.H.spectral_theorem
  have uu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
  have left : U.valᴴ * G.mat = D * U.valᴴ := by
    rw [sp, ← mul_assoc, ← mul_assoc, uu, one_mul]
  have right : G.mat * U.val = U.val * D := by rw [sp, mul_assoc _ U.valᴴ, uu, mul_one]
  let T := U.valᴴ * A.mat * U.val
  have rot : U.valᴴ * B.mat * U.val = D * T * D := by
    rw [← eq, ← mul_assoc, ← mul_assoc, left, mul_assoc _ _ U.val, right]
    simp only [T, mul_assoc]
  have ag : (A.mat * G.mat).trace = (T * D).trace := by
    rw [sp]; calc
      _ = (A.mat * U.val * D * U.valᴴ).trace := by simp only [mul_assoc]
      _ = _ := by rw [trace_mul_cycle]; simp only [T, mul_assoc]
  refine ⟨U, ?_⟩; rw [← tr]; change _ = (A.mat * G.mat).trace.re; rw [ag]
  simp only [cost, basis_pair, rot, D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.trace,
    diag_apply, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  apply Finset.sum_congr rfl; intro i _
  have pos := pair_nonneg ((basisMeasurement U).nonneg i)
    (HermitianMat.zero_le_iff.mpr a.posSemidef)
  rw [basis_pair] at pos; have hp := G.eigenvalues_nonneg g i
  change √((T i i).re * (G.H.eigenvalues i * (T i i).re * G.H.eigenvalues i)) =
    (T i i).re * G.H.eigenvalues i
  rw [show (T i i).re * (G.H.eigenvalues i * (T i i).re * G.H.eigenvalues i) =
      ((T i i).re * G.H.eigenvalues i)^2 by ring, Real.sqrt_sq (mul_nonneg pos hp)]

-- For singular input, closedness gives an attaining basis, not just an infimum over bases.
omit [Fintype d] [DecidableEq d] in
private lemma pass_to_psd [Finite d] (A : H d) (a : 0 ≤ A) (s : Set (H d)) (closed : IsClosed s)
    (pd : ∀ B : H d, B.mat.PosDef → B ∈ s) : A ∈ s := by
  classical
  let := Fintype.ofFinite d
  have cont : Continuous (fun t : ℝ ↦ A + t • (1 : H d)) := by fun_prop
  apply closed.mem_of_tendsto (f := fun t : ℝ ↦ A + t • (1 : H d)) (b := 𝓝[>] (0 : ℝ))
  · simpa using (cont.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply pd; simpa [add_comm] using ((Matrix.PosDef.one (n := d) (R := ℂ)).smul ht).add_posSemidef
      (HermitianMat.zero_le_iff.mp a)

private lemma cont_fid (B : H d) : Continuous (fun A : H d ↦ fid A B) := by
  have rt : Continuous (fun A : H d ↦ A.sqrt) := HermitianMat.cfc_continuous Real.continuous_sqrt
  exact HermitianMat.continuous_trace.comp (rt.comp ((HermitianMat.continuous_conj B).comp
    (HermitianMat.continuous_mat.comp rt)))

private lemma lower (A B : H d) (a : 0 ≤ A) (b : 0 ≤ B) (L : POVM X d) :
    fid A B ≤ cost L A B := by
  apply pass_to_psd A a {A | fid A B ≤ cost L A B}
  · apply isClosed_le (cont_fid B); unfold cost pair; fun_prop
  · exact fun C h ↦ lower_pd C B h b L

private lemma attain (A B : H d) (a : 0 ≤ A) (b : 0 ≤ B) :
    ∃ U : unitaryGroup d ℂ, cost (basisMeasurement U) A B = fid A B := by
  let s : Set (H d × unitaryGroup d ℂ) := {p | cost (basisMeasurement p.2) p.1 B = fid p.1 B}
  have closed : IsClosed s := by
    apply isClosed_eq _ ((cont_fid B).comp continuous_fst)
    unfold cost; simp_rw [basis_pair]; fun_prop
  have mem : A ∈ Prod.fst '' s := by
    apply pass_to_psd A a _ (isClosedMap_fst_of_compactSpace _ closed)
    intro C h; obtain ⟨U, e⟩ := attain_pd C B h b; exact ⟨(C, U), e, rfl⟩
  obtain ⟨⟨C, U⟩, h, rfl⟩ := mem; exact ⟨U, h⟩

private lemma cost_eq (L : POVM X d) (ρ σ : MState d) :
    cost L ρ.M σ.M = bhattacharyyaCoeff (fun i ↦ (L.measure ρ i : ℝ))
      (fun i ↦ (L.measure σ i : ℝ)) := by
  unfold cost bhattacharyyaCoeff; apply Finset.sum_congr rfl; intro i _
  change √(_ * _) = √(⟪L.mats i, ρ.M⟫ * ⟪L.mats i, σ.M⟫)
  simp only [HermitianMat.inner_eq_re_trace]; rfl

/-- **Fidelity lower-bounds every measurement overlap.** For any finite POVM, the classical
Bhattacharyya coefficient of its two outcome laws is at least the unsquared quantum fidelity.

Source: C. A. Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
University of New Mexico dissertation (1995),
[pp. 115–116, Eqs. (4.59), (4.61)–(4.68)](https://arxiv.org/pdf/quant-ph/9601020#page=124).
-/
public theorem fidelity_le_measurementOverlap (ρ σ : MState d) (L : POVM X d) :
    ρ.fidelity σ ≤ bhattacharyyaCoeff (fun i ↦ (L.measure ρ i : ℝ))
      (fun i ↦ (L.measure σ i : ℝ)) := by
  rw [← cost_eq]; exact lower ρ.M σ.M ρ.nonneg σ.nonneg L

/-- **An orthonormal basis measurement attains fidelity.** An orthogonal measurement with one
rank-one projector per basis vector attains the lower bound, also when either state is singular.

Source: C. A. Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
University of New Mexico dissertation (1995),
[p. 116, Eqs. (4.69)–(4.72)](https://arxiv.org/pdf/quant-ph/9601020#page=125).
Fuchs gives a rank-one basis measurement for invertible input and, for singular input, a single
kernel projector with a basis measurement on the support. Rank-one attainment in the whole space
for singular inputs is proved here. -/
public theorem exists_basisMeasurement_eq_fidelity (ρ σ : MState d) :
    ∃ U : unitaryGroup d ℂ, bhattacharyyaCoeff (fun i ↦ ((basisMeasurement U).measure ρ i : ℝ))
      (fun i ↦ ((basisMeasurement U).measure σ i : ℝ)) = ρ.fidelity σ := by
  obtain ⟨U, h⟩ := attain ρ.M σ.M ρ.nonneg σ.nonneg; exact ⟨U, (cost_eq _ _ _).symm.trans h⟩

/-- **Fidelity is the attained minimum of the classical measurement overlaps.** The set includes
POVMs of every finite outcome count, not only projective measurements or measurements with as
many outcomes as the Hilbert-space dimension. No invertibility assumption is made.

Source: C. A. Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
University of New Mexico dissertation (1995),
[p. 115, Eq. (4.59)](https://arxiv.org/pdf/quant-ph/9601020#page=124),
with the unsquared convention of Eq. (4.56), p. 114. Fuchs credits Fuchs and Caves, Ref. [149]
(original article not read). -/
public theorem isLeast_measurementOverlap (ρ σ : MState d) :
    IsLeast {x : ℝ | ∃ (n : ℕ) (L : POVM (Fin n) d),
      bhattacharyyaCoeff (fun i ↦ (L.measure ρ i : ℝ)) (fun i ↦ (L.measure σ i : ℝ)) = x}
      (ρ.fidelity σ) := by
  constructor
  · obtain ⟨U, h⟩ := exists_basisMeasurement_eq_fidelity ρ σ
    let e := (Fintype.equivFin d).symm
    let P := basisMeasurement U
    let L : POVM (Fin (Fintype.card d)) d := {
      mats i := P.mats (e i)
      nonneg i := P.nonneg _
      normalized := (e.sum_comp P.mats).trans P.normalized }
    refine ⟨_, L, ?_⟩
    exact (e.sum_comp (fun i ↦ Real.sqrt ((P.measure ρ i : ℝ) * (P.measure σ i : ℝ)))).trans h
  · rintro x ⟨n, L, rfl⟩; exact fidelity_le_measurementOverlap ρ σ L

end PhyslibExt.QuantumInfo.FuchsCaves
