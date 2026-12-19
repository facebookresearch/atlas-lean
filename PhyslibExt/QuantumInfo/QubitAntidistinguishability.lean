/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit

/-!
# Antidistinguishing pure qubit states

## i. The criterion

An exclusion measurement must never report the actual input's label, but must report each
label on at least one input from the family. Its qubit effects are positive multiples of
the complementary pure projectors.

## ii. Adding a new ray

The sum of the input projectors is either scalar already or can be made scalar by adding
weight on a lower eigenvector. A repeated ray would let us fold its new coefficient back
into the original family.
-/

noncomputable section
open Matrix HermitianMat Set
open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.QubitAntidistinguishability

variable {ι : Type*} [Fintype ι]
/-- Hermitian operators on a qubit. -/
private abbrev H := HermitianMat Qubit ℂ
/-- Projector of a normalized ket. -/
private abbrev ray (x : Ket Qubit) := (MState.pure x).M
/-- Complementary qubit projector. -/
private abbrev other (x : Ket Qubit) : H := 1 - ray x
/-- **Antidistinguishability.** A finite family of pure qubit states is antidistinguishable if
there is a POVM with one outcome per label such that, for each $j$, outcome $j$ has probability
zero on input $j$ and positive probability on at least one input from the family.

Source: T. Heinosaari and O. Kerppo, *Antidistinguishability of Pure Quantum States*,
J. Phys. A: Math. Theor. 51 (2018), 365303, [DOI](https://doi.org/10.1088/1751-8121/aad1fc),
read in [arXiv:1804.10457v2, Definition 1(b), p. 4](https://arxiv.org/pdf/1804.10457v2#page=4).
The authors explicitly add the occurrence condition to the formulation in Leifer [4]
(as attributed, not read). -/
@[expose] public def Antidistinguishable (x : ι → Ket Qubit) : Prop :=
  ∃ M : POVM ι Qubit, ∀ j, M.measure (MState.pure (x j)) j = 0 ∧
    ∃ k, 0 < (M.measure (MState.pure (x k)) j : ℝ)
private lemma tr_other (x : Ket Qubit) : (other x).trace = 1 := by
  rw [other, HermitianMat.trace_sub, HermitianMat.trace_one, (MState.pure x).tr]; norm_num [Qubit]
private lemma other_pos (x : Ket Qubit) : 0 ≤ other x := by
  apply sub_nonneg.mpr; simpa only [(MState.pure x).tr, one_smul] using
    HermitianMat.le_trace_smul_one (MState.pure x).nonneg
private lemma ray_sq (x : Ket Qubit) : (ray x).mat * (ray x).mat = (ray x).mat :=
  MState.pure_mul_self x
private lemma other_sq (x : Ket Qubit) : (other x).mat * (other x).mat = (other x).mat := by
  change (1 - (ray x).mat) * (1 - (ray x).mat) = 1 - (ray x).mat
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, ray_sq, sub_self, sub_zero]
private lemma other_pure (x : Ket Qubit) : ∃ y : Ket Qubit, other x = ray y := by
  let ρ : MState Qubit := ⟨other x, other_pos x, tr_other x⟩
  have eq : ρ.purity = 1 := by
    apply Subtype.ext
    change inner ℝ (other x) (other x) = 1
    rw [inner_eq_re_trace, other_sq]
    exact tr_other x
  obtain ⟨y, hy⟩ := (MState.pure_iff_purity_one ρ).2 eq; exact ⟨y, congrArg MState.M hy⟩
private lemma compress (x : Ket Qubit) (A : H) :
    (ray x).mat * A.mat * (ray x).mat = (inner ℝ A (ray x) : ℂ) • (ray x).mat := by
  change vecMulVec x.vec (star x.vec) * A.mat * vecMulVec x.vec (star x.vec) = _
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec]
  have e := HermitianMat.inner_eq_trace_rc A (ray x)
  change (inner ℝ A (ray x) : ℂ) = (A.mat * vecMulVec x.vec (star x.vec)).trace at e
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec] at e; rw [← e]; ext i j
  change x.vec i * ((inner ℝ A (ray x) : ℂ) * star (x.vec j)) =
    (inner ℝ A (ray x) : ℂ) * (x.vec i * star (x.vec j)); ring
private lemma scalar (x : Ket Qubit) (A : H) (ha : 0 ≤ A)
    (zero : inner ℝ A (ray x) = 0) : A = A.trace • other x := by
  have k := (inner_zero_iff ha (MState.pure x).nonneg).1 zero
  have pa : (ray x).mat * A.mat = 0 := by
    apply Matrix.toEuclideanLin.injective
    ext v : 1
    rw [map_zero, Matrix.toLpLin_mul_same]
    exact k (show A.mat.toEuclideanLin v ∈ A.support from ⟨v, rfl⟩)
  have ap : A.mat * (ray x).mat = 0 := by
    simpa only [conjTranspose_mul, (ray x).H.eq, A.H.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose pa
  have fixed : (other x).mat * A.mat * (other x).mat = A.mat := by
    change (1 - (ray x).mat) * A.mat * (1 - (ray x).mat) = _
    rw [Matrix.sub_mul, Matrix.one_mul, pa, sub_zero, Matrix.mul_sub, Matrix.mul_one, ap, sub_zero]
  obtain ⟨y, hy⟩ := other_pure x; have eq := compress y A; rw [← hy, fixed] at eq
  have tr : inner ℝ A (other x) = A.trace := by
    rw [other, inner_sub_right, zero, sub_zero, inner_one]
  rw [tr] at eq; ext1; exact eq
private lemma weights_sum (x : ι → Ket Qubit) (t : ι → ℝ)
    (h : ∑ i, t i • ray (x i) = 1) : ∑ i, t i = 2 := by
  have tr := congrArg HermitianMat.trace h; simpa [HermitianMat.trace_smul, Qubit] using tr
private lemma orth_prob (x : Ket Qubit) : inner ℝ (other x) (ray x) = 0 := by
  rw [inner_eq_re_trace]; change ((1 - (ray x).mat) * (ray x).mat).trace.re = 0
  rw [Matrix.sub_mul, Matrix.one_mul, ray_sq, sub_self]; simp

/-- **Qubit exclusion criterion.** A finite family of pure qubit states is
antidistinguishable exactly when a strictly positive weighted sum of its projectors is
the identity. The weights need not be probabilities: their sum is two.

Source: Heinosaari and Kerppo, J. Phys. A: Math. Theor. 51 (2018), 365303,
[DOI](https://doi.org/10.1088/1751-8121/aad1fc), read in
[arXiv:1804.10457v2, Prop. 6, (17)–(19), pp. 12–13](https://arxiv.org/pdf/1804.10457v2#page=12).
The paper relates the Bloch-vector formulation (20) to Caves, Fuchs and Schack [9]
(as attributed, not read). -/
public theorem iff_positive_resolution (x : ι → Ket Qubit) :
    Antidistinguishable x ↔ ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ ∑ i, t i • (MState.pure (x i)).M = 1 := by
  constructor
  · rintro ⟨M, hm⟩; let t i := (M.mats i).trace
    have z (i) : inner ℝ (M.mats i) (ray (x i)) = 0 := congrArg (fun y:Prob ↦ (y : ℝ)) (hm i).1
    have e i := scalar (x i) (M.mats i) (M.nonneg i) (z i)
    have pt i : 0 < t i := by
      obtain ⟨k, hk⟩ := (hm i).2
      have ub := HermitianMat.inner_mono (MState.pure (x k)).nonneg
        (HermitianMat.le_trace_smul_one (M.nonneg i))
      change 0 < inner ℝ (M.mats i) (ray (x k)) at hk
      rw [real_inner_comm (M.mats i) (ray (x k)), HermitianMat.inner_smul_right, inner_one,
        (MState.pure (x k)).tr, mul_one] at ub
      exact hk.trans_le ub
    have tot : ∑ i, t i • other (x i) = 1 := by
      rw [← M.normalized]
      apply Finset.sum_congr rfl; intro i _; exact (e i).symm
    have tr := congrArg HermitianMat.trace M.normalized
    have ts : ∑ i, t i = 2 := by simpa [t, Qubit] using tr
    refine ⟨t, pt, ?_⟩
    simp only [other, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ts] at tot
    have two : (2 : ℝ) • (1 : H) = 1 + 1 := by norm_num [two_smul]
    rw [two] at tot
    exact (add_left_cancel (a := 1) (show 1 + ∑ i, t i • ray (x i) = 1 + 1 from
      (sub_eq_iff_eq_add.mp tot).symm))
  · rintro ⟨t, tp, h⟩; have ts := weights_sum x t h
    let M : POVM ι Qubit := ⟨fun i ↦ t i • other (x i),
      fun i ↦ smul_nonneg (tp i).le (other_pos _), by
      simp only [other, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ts, h]
      rw [show (2 : ℝ) • (1 : H) = 1 + 1 by norm_num [two_smul]]
      abel⟩
    use M; intro j; constructor
    · apply Subtype.ext
      change inner ℝ (t j • other (x j)) (ray (x j)) = 0
      rw [HermitianMat.inner_smul_left, orth_prob, mul_zero]
    · by_contra! fail
      have all (k) : inner ℝ (M.mats j) (ray (x k)) = 0 :=
        le_antisymm (fail k) (M.measure (MState.pure (x k)) j).2.1
      have tr : inner ℝ (M.mats j) (∑ k, t k • ray (x k)) = 0 := by
        rw [inner_sum]
        simp [HermitianMat.inner_smul_right, all]
      rw [h, inner_one] at tr
      change (t j • other (x j)).trace = 0 at tr
      rw [HermitianMat.trace_smul, tr_other, mul_one] at tr
      exact (tp j).ne' tr

/-- Column k of a unitary is a normalized ket. -/
private def col (U : unitaryGroup Qubit ℂ) (k : Qubit) : Ket Qubit :=
  ⟨U.val.col k, unitaryGroup_row_norm U k⟩
private lemma col_proj (U : unitaryGroup Qubit ℂ) (k : Qubit) :
    (ray (col U k)).mat = U.val * Matrix.single k k 1 * U.valᴴ := by
  ext i j; change U.val i k * star (U.val j k) = _
  fin_cases k <;> simp [Matrix.mul_apply, Matrix.single, conjTranspose_apply]
private lemma col_sum (U : unitaryGroup Qubit ℂ) : ray (col U 0) + ray (col U 1) = 1 := by
  ext1; rw [mat_add, mat_one, col_proj, col_proj, ← Matrix.add_mul, ← Matrix.mul_add]
  have e : (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 1 1 : Matrix Qubit Qubit ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.single, Matrix.one_apply]
  rw [e, Matrix.mul_one]; exact mem_unitaryGroup_iff.mp U.2
private lemma spectral_pair (F : H) : ∃ (a b : ℝ) (v w : Ket Qubit), a ≤ b ∧
    ray v + ray w = 1 ∧ F = a • ray v + b • ray w := by
  let U := F.H.eigenvectorUnitary; let eig := F.H.eigenvalues
  have dec : F = eig 0 • ray (col U 0) + eig 1 • ray (col U 1) := by
    apply HermitianMat.ext
    have e := HermitianMat.cfc_toMat_eq_sum_smul_proj F id
    rw [HermitianMat.cfc_id, Fin.sum_univ_two] at e
    rw [mat_add, mat_smul, mat_smul, col_proj, col_proj]; exact e
  by_cases h : eig 0 ≤ eig 1
  · exact ⟨_, _, _, _, h, col_sum U, dec⟩
  · exact ⟨_, _, _, _, le_of_not_ge h, (add_comm ..).trans (col_sum U), dec.trans (add_comm ..)⟩
private lemma fold_weight [DecidableEq ι] (x : ι → Ket Qubit) (k : ι) (t c : ℝ) :
    ∑ j, (t + (if j = k then c else 0)) • ray (x j)=
    t • (∑ j, ray (x j)) + c • ray (x k) := by
  simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum]; congr 1
  rw [Finset.sum_eq_single k]; · simp
  · intro j _ ne; simp [ne]
  · simp

/-- **One genuinely new pure state suffices.** If a nonempty finite family of pure qubit
states cannot be antidistinguished, another pure state can be added so that the resulting
family can. The original family may contain repeated rays; the added projector differs from
every original projector.

Source: T. Heinosaari and O. Kerppo, J. Phys. A: Math. Theor. 51 (2018), 365303,
[DOI](https://doi.org/10.1088/1751-8121/aad1fc), read in
[arXiv:1804.10457v2, (20), p. 13](https://arxiv.org/pdf/1804.10457v2#page=13) and
[Proposition 7, (21)–(22), p. 14](https://arxiv.org/pdf/1804.10457v2#page=14). -/
public theorem exists_new_completion [Nonempty ι] (x : ι → Ket Qubit)
    (h : ¬Antidistinguishable x) : ∃ y : Ket Qubit,
    (∀ j, (MState.pure y).M ≠ (MState.pure (x j)).M) ∧
    Antidistinguishable (fun i : Option ι ↦ i.elim y x) := by
  classical
  let F := ∑ j, ray (x j)
  obtain ⟨a, b, v, w, ab, vw, dec⟩ := spectral_pair F
  have tr : F.trace = (Fintype.card ι : ℝ) := by simp [F]
  have sum : a + b = (Fintype.card ι : ℝ) := by
    rw [dec] at tr; simpa [HermitianMat.trace_smul] using tr
  have bp : 0 < b := by
    have cp : (0 : ℝ) < Fintype.card ι := by positivity
    linarith
  have base : F + (b - a) • ray v = b • (1 : H) := by rw [dec, ← vw, smul_add, sub_smul]; abel
  let t := b⁻¹; let c := t * (b - a)
  have pos : 0 < t := inv_pos.mpr bp
  have scale : t • F + c • ray v = 1 := by
    change b⁻¹ • F + (b⁻¹ * (b - a)) • ray v = _
    rw [← smul_smul, ← smul_add, base, smul_smul, inv_mul_cancel₀ bp.ne', one_smul]
  have lt : a < b := by
    by_contra! no; have z : b - a = 0 := by linarith
    have c0 : c = 0 := by simp [c, z]
    apply h; apply (iff_positive_resolution x).2
    refine ⟨fun _ ↦ t, fun _ ↦ pos, ?_⟩
    rw [← Finset.smul_sum]
    simpa only [c0, zero_smul, add_zero] using scale
  have cp : 0 < c := mul_pos pos (sub_pos.mpr lt)
  refine ⟨v, ?_, ?_⟩
  · intro k same; apply h; apply (iff_positive_resolution x).2
    refine ⟨fun j ↦ t + (if j = k then c else 0),
      fun j ↦ add_pos_of_pos_of_nonneg pos (by split_ifs <;> positivity), ?_⟩
    change ray v = ray (x k) at same; rw [fold_weight, ← same]; exact scale
  · apply (iff_positive_resolution _).2
    refine ⟨fun i ↦ i.elim c (fun _ ↦ t), ?_, ?_⟩
    · rintro (_ | j)
      · exact cp
      · exact pos
    · rw [Fintype.sum_option]; change c • ray v + (∑ j, t • ray (x j)) = 1
      rw [← Finset.smul_sum, add_comm]; exact scale

end PhyslibExt.QuantumInfo.QubitAntidistinguishability
