/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Verifying a maximally entangled state in conjugate bases

## i. Overview

Alice measures in an orthonormal basis and Bob in its entrywise conjugate. The test passes
on matching labels. Removing the target projector leaves a projector of trace one less
than the local dimension.

The largest passing probability on inputs orthogonal to the target is at least the
reciprocal of the number of settings. Equality depends on both the sampling probabilities
and the overlaps between the bases.

## ii. Key results

* `verification_bound`: in local dimension at least two, `worstPass` is at least $1/g$ for
  $g$ settings, with equality exactly when every weight is $1/g$ and every two distinct
  settings are mutually unbiased.
* `worstPass_eq_second`: `worstPass` is the second largest eigenvalue of
  `verificationOperator`, counting multiplicity.

## iii. Table of contents

* Passing and residual projectors: `basisTest`, `verificationOperator`, `worstPass`
* The orthogonal-input bound: `verification_bound`
* The spectral form of the bound: `worstPass_eq_second`

## iv. References

H. Zhu and M. Hayashi, *Optimal verification and fidelity estimation of maximally entangled
states*, Phys. Rev. A 99 (2019), 052346, [DOI](https://doi.org/10.1103/PhysRevA.99.052346),
read in [arXiv:1901.09772v2](https://arxiv.org/pdf/1901.09772v2): (1), p. 2; Lemma 3 and
(27), p. 4; Propositions 1–2 and (43)–(45), p. 5.
-/

noncomputable section
open Matrix Set
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace
namespace PhyslibExt.QuantumInfo.ConjugateBasisVerification

variable {n g : Type} [Fintype n] [DecidableEq n] [Fintype g]
/-- The joint system. -/
private abbrev M (n : Type) := Matrix (n × n) (n × n) ℂ
/-- Columns are the vectors $b_k\otimes\bar b_k$ accepted by a single test. -/
private abbrev frame (u : unitaryGroup n ℂ) : Matrix (n × n) n ℂ :=
  of fun x k ↦ u.val x.1 k * star (u.val x.2 k)
/-- **Conjugate-basis test projector.** Alice measures in the columns of a unitary $U$ and
Bob in their complex conjugates. The projector for matching outcomes is the sum of the
projectors onto $b_k\otimes\bar b_k$ over all columns.

Source: H. Zhu and M. Hayashi, *Optimal verification and fidelity estimation of maximally
entangled states*, Phys. Rev. A 99 (2019), 052346,
[DOI](https://doi.org/10.1103/PhysRevA.99.052346), read in
[arXiv:1901.09772v2, (43), p. 5](https://arxiv.org/pdf/1901.09772v2#page=5). -/
@[expose] public def basisTest (u : unitaryGroup n ℂ) : Matrix (n × n) (n × n) ℂ :=
  let Z : Matrix (n × n) n ℂ := of fun x k ↦ u.val x.1 k * star (u.val x.2 k)
  Z * Zᴴ
/-- Squared transition amplitude between two basis columns. -/
private abbrev ov (u v : unitaryGroup n ℂ) (i j : n) := Complex.normSq ((u.valᴴ * v.val) i j)
private lemma gram (u v : unitaryGroup n ℂ) (i j : n) :
    ((frame u)ᴴ * frame v) i j = (ov u v i j : ℂ) := by
  let a (k : n) := star (u.val k i) * v.val k j
  have e : (u.valᴴ * v.val) i j = ∑ k, a k := rfl
  rw [ov, e, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, frame, of_apply]
  apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
  simp [a, RCLike.star_def]; ring
private lemma iso (u : unitaryGroup n ℂ) : (frame u)ᴴ * frame u = 1 := by
  ext i j; rw [gram]; have uu : u.valᴴ * u.val = 1 := mem_unitaryGroup_iff'.mp u.2
  by_cases h : i = j <;> simp [ov, uu, Matrix.one_apply, h]
private lemma PH (u : unitaryGroup n ℂ) : (basisTest u).IsHermitian :=
  isHermitian_mul_conjTranspose_self _
private lemma PP (u : unitaryGroup n ℂ) : basisTest u * basisTest u = basisTest u := by
  change (frame u * (frame u)ᴴ) * (frame u * (frame u)ᴴ) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frame u)ᴴ (frame u), iso, Matrix.one_mul]
  rfl
private lemma trP (u : unitaryGroup n ℂ) : (basisTest u).trace = Fintype.card n := by
  change (frame u * (frame u)ᴴ).trace = _; rw [trace_mul_comm, iso, trace_one]
variable [Nonempty n]
/-- The maximally entangled ket in the shared computational basis. -/
private abbrev φ := (Ket.MES n).vec
/-- The projector onto the shared maximally entangled ket. -/
private abbrev target := (MState.pure (Ket.MES n)).m
private lemma target_sq : (target (n := n)) * target = target := MState.pure_mul_self _
private lemma fix (u : unitaryGroup n ℂ) : basisTest u *ᵥ φ = φ := by
  let h : ℂ := 1 / (Real.sqrt (Fintype.card n) : ℂ)
  have cols (k : n) : ∑ i, star (u.val i k) * u.val i k = 1 :=
    (congrFun₂ (mem_unitaryGroup_iff'.mp u.2) k k).trans (Matrix.one_apply_eq ..)
  have same : (frame u)ᴴ *ᵥ φ = (fun _ ↦ h) := by
    funext k; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, frame, φ, Ket.MES,
      conjTranspose_apply, of_apply, star_mul', star_star, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]; change ∑ i, star (u.val i k) * u.val i k * h = h
    rw [← Finset.sum_mul, cols, one_mul]
  change (frame u * (frame u)ᴴ) *ᵥ φ = _; rw [← mulVec_mulVec, same]
  funext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, frame, of_apply, φ, Ket.MES]
  rw [← Finset.sum_mul]; have z := congrFun₂ (mem_unitaryGroup_iff.mp u.2) i j
  change ∑ k, u.val i k * star (u.val j k) = (1 : Matrix n n ℂ) i j at z
  rw [z, Matrix.one_apply]; by_cases e : i = j <;> simp [e, h]
private lemma fixes_target (u : unitaryGroup n ℂ) : basisTest u * target = target := by
  change basisTest u * vecMulVec φ (star φ) = _; rw [mul_vecMulVec, fix]; rfl
private lemma target_fixes (u : unitaryGroup n ℂ) : target * basisTest u = target := by
  simpa only [conjTranspose_mul, (PH _).eq, (MState.pure (Ket.MES n)).Hermitian.eq] using
    congrArg Matrix.conjTranspose (fixes_target u)
/-- Projector onto the part of the passing space orthogonal to the target. -/
private abbrev Q (u : unitaryGroup n ℂ) := basisTest u - target
private lemma qH (u : unitaryGroup n ℂ) : (Q u).IsHermitian :=
  (PH u).sub (MState.pure (Ket.MES n)).Hermitian
private lemma qSq (u : unitaryGroup n ℂ) : Q u * Q u = Q u := by
  simp only [Q, Matrix.sub_mul, Matrix.mul_sub, PP, fixes_target, target_fixes, target_sq,
    sub_self, sub_zero]
private lemma qPos (u : unitaryGroup n ℂ) : (Q u).PosSemidef := by
  simpa only [(qH u).eq, qSq] using posSemidef_conjTranspose_mul_self (Q u)
private lemma qTr (u : unitaryGroup n ℂ) : (Q u).trace = (Fintype.card n : ℂ) - 1 := by
  rw [Q, trace_sub, trP, (MState.pure (Ket.MES n)).tr']
private lemma qOrth (u : unitaryGroup n ℂ) : Q u * target = 0 := by
  rw [Q, Matrix.sub_mul, fixes_target, target_sq, sub_self]
private lemma qPair (u v : unitaryGroup n ℂ) :
    ((Q u * Q v).trace).re = ∑ i, ∑ j, (ov u v i j - 1 / (Fintype.card n : ℝ)) ^ 2 := by
  let D : ℝ := Fintype.card n; have dn : D ≠ 0 := by dsimp [D]; positivity
  have rows (i) : ∑ j, ov u v i j = 1 := by
    let U : unitaryGroup n ℂ := (star u) * v
    have h := congrFun₂ (mem_unitaryGroup_iff.mp U.2) i i
    change ∑ j, U.val i j * star (U.val i j) = (1 : Matrix n n ℂ) i i at h
    rw [Matrix.one_apply_eq] at h; have b := congrArg Complex.re h
    change ∑ j, Complex.normSq (U.val i j) = 1
    simpa only [RCLike.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Complex.one_re] using b
  have pair : (basisTest u * basisTest v).trace = ∑ i, ∑ j, ((ov u v i j) ^ 2 : ℝ) := by
    let C := (frame u)ᴴ * frame v
    have he : (basisTest u * basisTest v).trace = (C * Cᴴ).trace := by
      change ((frame u * (frame u)ᴴ) * (frame v * (frame v)ᴴ)).trace = _
      rw [Matrix.mul_assoc, trace_mul_comm (frame u)]
      simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [he]; simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]; push_cast
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [show C i j = (ov u v i j : ℂ) from gram ..]; simp [RCLike.star_def, sq]
  have expand (i) : ∑ j, (ov u v i j - 1 / D) ^ 2 = (∑ j, (ov u v i j) ^ 2) - 1 / D := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, rows]
    simp [D]
    field_simp [dn, D]
    ring
  rw [Q, Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, fixes_target, target_fixes, target_sq,
    sub_self, sub_zero, trace_sub, pair, (MState.pure (Ket.MES n)).tr']
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  change _ = ∑ i, ∑ j, (ov u v i j - 1 / D) ^ 2
  simp_rw [expand]; rw [Finset.sum_sub_distrib]; simp [D]

/-- **Verification operator.** Choose a basis with its specified probability, measure it
on Alice and its entrywise conjugate on Bob, and accept on matching outcomes.

Source: H. Zhu and M. Hayashi, Phys. Rev. A 99 (2019), 052346,
[DOI](https://doi.org/10.1103/PhysRevA.99.052346), read in
[arXiv:1901.09772v2, (43)–(44), p. 5](https://arxiv.org/pdf/1901.09772v2#page=5). -/
@[expose] public def verificationOperator (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    Matrix (n × n) (n × n) ℂ := ∑ i, (p i : ℝ) • basisTest (u i)
/-- **Worst orthogonal-input passing probability.** Take the supremum, over unit kets
orthogonal to the standard maximally entangled ket, of the expected verification outcome.

Source: Zhu and Hayashi, Phys. Rev. A 99 (2019), 052346,
[DOI](https://doi.org/10.1103/PhysRevA.99.052346), read in
[arXiv:1901.09772v2, (1), p. 2](https://arxiv.org/pdf/1901.09772v2#page=2) and
[Lemma 3, (27), p. 4](https://arxiv.org/pdf/1901.09772v2#page=4). The paper credits (1) to
Pallister, Linden and Montanaro [8] and Zhu and Hayashi [16]. -/
@[expose] public def worstPass (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) : ℝ :=
  sSup {t | ∃ v : Ket (n × n), star (Ket.MES n).vec ⬝ᵥ v.vec = 0 ∧
    t = (star v.vec ⬝ᵥ (verificationOperator u p *ᵥ v.vec)).re}

/-- Hermitian residual of one basis test. -/
private abbrev R (u : unitaryGroup n ℂ) : HermitianMat (n × n) ℂ := ⟨Q u, qH u⟩
/-- Remove the target eigendirection before maximizing the Rayleigh quotient. -/
private def T (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) := ∑ i, (p i : ℝ) • R (u i)
private lemma positive (u : unitaryGroup n ℂ) : 0 ≤ R u := HermitianMat.zero_le_iff.mpr (qPos u)
private lemma res_tr (u : unitaryGroup n ℂ) : (R u).trace = (Fintype.card n : ℝ) - 1 := by
  change (Q u).trace.re = _; rw [qTr]; simp
private lemma res_inner (u v : unitaryGroup n ℂ) : inner ℝ (R u) (R v) =
    ∑ i, ∑ j, (ov u v i j - 1 / (Fintype.card n : ℝ)) ^ 2 := qPair u v
private lemma res_self (u : unitaryGroup n ℂ) : inner ℝ (R u) (R u) = (Fintype.card n : ℝ) - 1 := by
  change (Q u * Q u).trace.re = _; rw [qSq, qTr]; simp
private lemma t_tr (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    (T u p).trace = (Fintype.card n : ℝ) - 1 := by
  simp [T, HermitianMat.trace_eq_re_trace,
    show ∀ i, (R (u i)).mat.trace = ((Fintype.card n : ℂ) - 1) from fun i ↦ qTr _, ← Finset.sum_mul]
private lemma decomp (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    (T u p).mat = verificationOperator u p - target := by
  rw [T, HermitianMat.mat_finset_sum, verificationOperator]
  simp_rw [HermitianMat.mat_smul]
  change (∑ i, (p i : ℝ) • (basisTest (u i) - target)) = _
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, p.normalized, one_smul]
private lemma t_kill (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    target * (T u p).mat = 0 := by
  have h (i) : target * Q (u i) = 0 := by
    simpa only [conjTranspose_mul, (qH _).eq,
      (MState.pure (Ket.MES n)).Hermitian.eq, conjTranspose_zero] using
       congrArg Matrix.conjTranspose (qOrth (u i))
  rw [T, HermitianMat.mat_finset_sum, Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [HermitianMat.mat_smul, Matrix.mul_smul]
  change (p i : ℝ) • (target * Q (u i)) = 0
  rw [h, smul_zero]
/-- Largest eigenvalue of a Hermitian operator. -/
private abbrev top (A : HermitianMat (n × n) ℂ) :=
  Finset.univ.sup' Finset.univ_nonempty A.H.eigenvalues
private lemma le_top (A : HermitianMat (n × n) ℂ) : A ≤ top A • 1 :=
  A.eigenvalues_le_imp_le_smul_one _ (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i))
private lemma top_vec (A : HermitianMat (n × n) ℂ) :
    ∃ v : Ket (n × n), A.mat *ᵥ v.vec = (top A : ℂ) • v.vec := by
  let h := A.H; obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
  let v : Ket (n × n) :=
    ⟨h.eigenvectorUnitary.val.col i, Matrix.unitaryGroup_row_norm h.eigenvectorUnitary i⟩
  have eg : A.mat *ᵥ v.vec = h.eigenvalues i • v.vec := h.mulVec_eigenvectorBasis i
  refine ⟨v, ?_⟩
  change _ = ((Finset.univ.sup' _ h.eigenvalues : ℝ) : ℂ) • v.vec
  rw [hi, eg]
  funext j
  rfl
private lemma unit_norm {a : Type} [Fintype a] (v : Ket a) : star v.vec ⬝ᵥ v.vec = 1 := by
  classical
  have h := (MState.pure v).tr'
  change (vecMulVec v.vec (star v.vec)).trace = 1 at h
  rwa [trace_vecMulVec, dotProduct_comm] at h
private lemma qform {a : Type} [Fintype a] [DecidableEq a] (A : HermitianMat a ℂ) (v : Ket a) :
    inner ℝ (MState.pure v).M A = (star v.vec ⬝ᵥ (A.mat *ᵥ v.vec)).re := by
  rw [HermitianMat.inner_eq_re_trace, trace_mul_comm]
  change (A.mat * vecMulVec v.vec (star v.vec)).trace.re = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
private lemma ray (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) (hd : 2 ≤ Fintype.card n) :
    IsGreatest {t : ℝ | ∃ v : Ket (n × n), star (Ket.MES n).vec ⬝ᵥ v.vec = 0 ∧
      t = (star v.vec ⬝ᵥ (verificationOperator u p *ᵥ v.vec)).re} (top (T u p)) := by
  let A := T u p; let b := top A; have ub := le_top A
  have trpos : 0 < A.trace := by
    rw [t_tr]
    exact sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card n by omega))
  have pos : 0 < b := by
    have e := HermitianMat.inner_mono (show 0 ≤ (1 : HermitianMat (n × n) ℂ) by positivity) ub
    rw [HermitianMat.one_inner, HermitianMat.inner_smul_right, HermitianMat.one_inner] at e
    exact pos_of_mul_pos_left (trpos.trans_le e) (HermitianMat.trace_nonneg (by positivity))
  have equal (v : Ket (n × n)) (orth : star (Ket.MES n).vec ⬝ᵥ v.vec = 0) :
      verificationOperator u p *ᵥ v.vec = A.mat *ᵥ v.vec := by
    have h : target *ᵥ v.vec = 0 := by
      change vecMulVec φ (star φ) *ᵥ v.vec = 0
      rw [vecMulVec_mulVec, orth]; simp
    rw [decomp, Matrix.sub_mulVec, h, sub_zero]
  constructor
  · obtain ⟨v, hv⟩ := top_vec A
    have kill := congrArg (fun M : M n ↦ M *ᵥ v.vec) (t_kill u p)
    change (target * A.mat) *ᵥ v.vec = (0 : M n) *ᵥ v.vec at kill
    rw [← mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.zero_mulVec] at kill
    have z : target *ᵥ v.vec = 0 := (smul_eq_zero.mp kill).resolve_left (by exact_mod_cast pos.ne')
    change vecMulVec φ (star φ) *ᵥ v.vec = 0 at z; rw [vecMulVec_mulVec] at z
    have ort := (smul_eq_zero.mp z).resolve_right (fun h ↦ by
      have a := unit_norm (Ket.MES n)
      change star φ ⬝ᵥ φ = 1 at a; rw [h] at a; simp at a)
    have orth : star φ ⬝ᵥ v.vec = 0 := congrArg MulOpposite.unop ort
    refine ⟨v, orth, ?_⟩
    rw [equal v orth, hv, dotProduct_smul, unit_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  · rintro _ ⟨v, hv, rfl⟩
    rw [equal v hv, ← qform]
    simpa only [HermitianMat.inner_smul_right, HermitianMat.inner_one,
      (MState.pure v).tr, mul_one] using
      HermitianMat.inner_mono (MState.pure v).nonneg ub
private lemma worst_top (u : g → unitaryGroup n ℂ) (p : ProbDistribution g)
    (hd : 2 ≤ Fintype.card n) : worstPass u p = top (T u p) :=
  (ray u p hd).csSup_eq

private lemma inner_sum_right {a : Type} [Fintype a] [DecidableEq a] (A : HermitianMat a ℂ)
    (B : g → HermitianMat a ℂ) : inner ℝ A (∑ j, B j) = ∑ j, inner ℝ A (B j) := by
  simp only [HermitianMat.inner_eq_re_trace, HermitianMat.mat_finset_sum, Matrix.mul_sum, trace_sum]
  exact Complex.re_sum ..
private lemma row (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) (i : g) :
    ∑ j, (p j : ℝ) * inner ℝ (R (u i)) (R (u j)) ≤ top (T u p) * ((Fintype.card n : ℝ) - 1) := by
  -- Pair the spectral upper bound with the residual projector of one setting.
  have h := HermitianMat.inner_mono (positive (u i)) (le_top (T u p))
  rw [T, inner_sum_right, HermitianMat.inner_smul_right, HermitianMat.inner_one, res_tr] at h
  simpa only [T, HermitianMat.inner_smul_right] using h
private lemma weight_le (u : g → unitaryGroup n ℂ) (p : ProbDistribution g)
    (hd : 2 ≤ Fintype.card n) (i : g) :
    (p i : ℝ) ≤ top (T u p) := by
  have small := Finset.single_le_sum (s := Finset.univ)
    (f := fun j ↦ (p j : ℝ) * inner ℝ (R (u i)) (R (u j)))
    (fun j _ ↦ mul_nonneg (p j).2.1 (HermitianMat.inner_ge_zero (positive _) (positive _)))
    (Finset.mem_univ i)
  rw [res_self] at small
  have pos : (0 : ℝ) < Fintype.card n - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card n by omega))
  exact le_of_mul_le_mul_right (small.trans (row u p i)) pos
private lemma orth_res (u v : unitaryGroup n ℂ)
    (h : ∀ i j, ov u v i j = 1 / (Fintype.card n : ℝ)) : Q u * Q v = 0 := by
  have inn : inner ℝ (R u) (R v) = 0 := by rw [res_inner]; simp [h]
  have z := HermitianMat.inner_eq_trace_rc (R u) (R v); rw [inn] at z
  change (0 : ℂ) = (Q u * Q v).trace at z
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [conjTranspose_mul, (qH _).eq, (qH _).eq, ← Matrix.mul_assoc (Q v * Q u) (Q u) (Q v),
    Matrix.mul_assoc (Q v) (Q u) (Q u), qSq]
  rw [trace_mul_cycle, qSq, trace_mul_comm]; exact z.symm
private lemma top_of_unbiased (u : g → unitaryGroup n ℂ) (p : ProbDistribution g)
    (hp : ∀ i, (p i : ℝ) = 1 / (Fintype.card g : ℝ))
    (hu : ∀ i j, i ≠ j → ∀ a b, ov (u i) (u j) a b = 1 / (Fintype.card n : ℝ)) :
    top (T u p) ≤ 1 / (Fintype.card g : ℝ) := by
  classical
  let S : HermitianMat (n × n) ℂ := ∑ i, R (u i)
  have matS : S.mat = ∑ i, Q (u i) := HermitianMat.mat_finset_sum ..
  have sq : S.mat * S.mat = S.mat := by
    rw [matS, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum, Finset.sum_eq_single i, qSq]
    · intro j _ h; exact orth_res _ _ (hu i j h.symm)
    · simp
  have su : S ≤ 1 := by
    apply sub_nonneg.mp; apply HermitianMat.zero_le_iff.mpr
    have z := posSemidef_conjTranspose_mul_self ((1 : M n) - S.mat)
    rw [conjTranspose_sub, conjTranspose_one, S.H.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, sq, sub_self, sub_zero] at z
    exact z
  have de : T u p = (1 / (Fintype.card g : ℝ)) • S := by rw [T]; simp_rw [hp]; rw [Finset.smul_sum]
  have h : T u p ≤ (1 / (Fintype.card g : ℝ)) • 1 :=
    de ▸ smul_le_smul_of_nonneg_left su (by positivity)
  exact Finset.sup'_le _ _ (fun i _ ↦ HermitianMat.le_smul_one_imp_eigenvalues_le _ _ h i)

/-- **Sharp verification bound for conjugate-basis tests.** In local dimension $d\ge2$,
the worst passing probability on inputs orthogonal to the maximally entangled target is
at least $1/g$ for $g$ basis settings. Equality holds exactly when all settings have weight
$1/g$ and every two distinct settings are mutually unbiased: every squared column overlap
is $1/d$. No existence of mutually unbiased bases is assumed.

Source: H. Zhu and M. Hayashi, *Optimal verification and fidelity estimation of maximally
entangled states*, Phys. Rev. A 99 (2019), 052346,
[DOI](https://doi.org/10.1103/PhysRevA.99.052346), read in
[arXiv:1901.09772v2, Lemma 3, (27), p. 4](https://arxiv.org/pdf/1901.09772v2#page=4) and
[Propositions 1–2, (43)–(45), p. 5](https://arxiv.org/pdf/1901.09772v2#page=5). The authors
cite Durt, Englert, Bengtsson and Życzkowski [10] for mutual unbiasedness. -/
public theorem verification_bound [Nonempty g] (hd : 2 ≤ Fintype.card n) (u : g → unitaryGroup n ℂ)
    (p : ProbDistribution g) : 1 / (Fintype.card g : ℝ) ≤ worstPass u p ∧
      (worstPass u p = 1 / (Fintype.card g : ℝ) ↔ (∀ i, (p i : ℝ) = 1 / (Fintype.card g : ℝ)) ∧
        ∀ i j, i ≠ j → ∀ a b, Complex.normSq (((u i).valᴴ * (u j).val) a b) =
          1 / (Fintype.card n : ℝ)) := by
  classical
  rw [worst_top u p hd]
  let G : ℝ := Fintype.card g
  let D : ℝ := Fintype.card n
  let t := top (T u p)
  have gp : 0 < G := by dsimp [G]; positivity
  have norm : ∑ _ : g, 1 / G = 1 := by simp [G, one_div]
  have bound : 1 / G ≤ t := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ weight_le u p hd i)
    change (∑ i, (p i : ℝ)) ≤ ∑ _ : g, t at h
    rw [p.normalized, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact (div_le_iff₀ gp).mpr (by simpa [G, mul_comm] using h)
  refine ⟨bound, ⟨fun eq ↦ ?_, fun ⟨hw, hm⟩ ↦ le_antisymm (top_of_unbiased u p hw hm) bound⟩⟩
  change t = 1 / G at eq
  have le (i : g) : (p i : ℝ) ≤ 1 / G := (weight_le u p hd i).trans_eq eq
  have zer : ∑ i, (1 / G - (p i : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, norm, p.normalized, sub_self]
  have allw (i : g) : (p i : ℝ) = 1 / G := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (le i))).mp zer i
       (Finset.mem_univ _)
    linarith
  refine ⟨allw, ?_⟩; intro i j ne
  let q k := inner ℝ (R (u i)) (R (u k))
  have hn k : 0 ≤ q k := HermitianMat.inner_ge_zero (positive _) (positive _)
  -- The diagonal term alone exhausts the bound. All the other terms are nonnegative.
  have budget := row u p i; change (∑ k, (p k : ℝ) * q k) ≤ t * (D - 1) at budget
  simp_rw [allw, ← Finset.mul_sum] at budget; rw [eq] at budget
  have b : ∑ k, q k ≤ q i := by
    rw [show q i = D - 1 from res_self _]
    exact le_of_mul_le_mul_left budget (by positivity)
  have joint : q i + q j ≤ ∑ k, q k := by
    calc _ = ∑ k ∈ ({i, j} : Finset g), q k := by simp [ne]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦ hn k)
  have z : q j = 0 := by linarith [hn j]
  change inner ℝ (R (u i)) (R (u j)) = 0 at z; rw [res_inner] at z
  intro a b
  have za := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ sq_nonneg _))).mp z a
     (Finset.mem_univ _)
  have zb := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp za b (Finset.mem_univ _)
  change ov (u i) (u j) a b = 1 / D; nlinarith [zb]

private lemma opH (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    (verificationOperator u p).IsHermitian := by
  have eq : verificationOperator u p = (T u p).mat + target := by rw [decomp]; abel
  rw [eq]; exact (T u p).H.add (MState.pure (Ket.MES n)).Hermitian
omit [Nonempty n] in
private lemma op_le (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    verificationOperator u p ≤ 1 := by
  have le i : basisTest (u i) ≤ 1 := by
    apply sub_nonneg.mp
    apply Matrix.nonneg_iff_posSemidef.mpr
    have z := posSemidef_conjTranspose_mul_self ((1 : M n) - basisTest (u i))
    rw [conjTranspose_sub, conjTranspose_one, (PH _).eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, PP, sub_self, sub_zero] at z
    exact z
  calc _ ≤ ∑ i, (p i : ℝ) • (1 : M n) :=
         Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_left (le i) (p i).2.1
       _ = 1 := by rw [← Finset.sum_smul, p.normalized, one_smul]
private lemma op_fix (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    verificationOperator u p *ᵥ φ = φ := by
  rw [verificationOperator, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, fix, ← Finset.sum_smul, p.normalized, one_smul]

open MathlibExt.Analysis.InnerProductSpace.CourantFischer in
private lemma second_eq {a : Type} [Fintype a] [DecidableEq a] (hd : 1 < Fintype.card a)
    (A : Matrix a a ℂ) (ha : A.IsHermitian) (w v : Ket a) (b : ℝ) (bw : A *ᵥ w.vec = w.vec)
    (bv : A *ᵥ v.vec = (b : ℂ) • v.vec) (perp : star w.vec ⬝ᵥ v.vec = 0) (bl : b ≤ 1)
    (bound : ∀ z : Ket a, star w.vec ⬝ᵥ z.vec = 0 → (star z.vec ⬝ᵥ (A *ᵥ z.vec)).re ≤ b) :
    ha.eigenvalues₀ ⟨1, hd⟩ = b := by
  classical
  let E := EuclideanSpace ℂ a
  let L := A.toEuclideanLin
  let W : E := WithLp.toLp 2 w.vec
  let V : E := WithLp.toLp 2 v.vec
  have symm : L.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr ha
  have dim : Module.finrank ℂ E = Fintype.card a := finrank_euclideanSpace
  have ip (x y : E) : inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := dotProduct_comm ..
  have hv : inner ℂ W V = 0 := (ip ..).trans perp
  have hwv : inner ℂ V W = 0 := inner_eq_zero_symm.mp hv
  have ww : inner ℂ W W = 1 := (ip ..).trans (unit_norm w)
  have vv : inner ℂ V V = 1 := (ip ..).trans (unit_norm v)
  have lW : L W = W := congrArg (WithLp.toLp 2) bw
  have lV : L V = (b : ℂ) • V := congrArg (WithLp.toLp 2) bv
  have rq (x : E) : rayleighForm L x = (star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)).re := by
    change (inner ℂ (L x) x).re = _; rw [← Complex.conj_re, inner_conj_symm]; rw [ip]; rfl
  apply le_antisymm
  -- The target complement has codimension one; all its Rayleigh quotients are at most b.
  · let U := (Submodule.span ℂ {W})ᗮ
    have nw : W ≠ 0 := fun h ↦ by simp [h] at ww
    have dU : Module.finrank ℂ U = Fintype.card a - 1 := by
      have m := (Submodule.span ℂ {W}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton nw, dim] at m; change _ + Module.finrank ℂ U = _ at m; omega
    obtain ⟨x, hx, unit, ge⟩ := exists_unit_ge_of_submodule symm dim hd U dU
    let z : Ket a := ⟨x.ofLp, by
      change ∑ i, ‖x i‖ ^ 2 = 1
      rw [← EuclideanSpace.norm_sq_eq, unit, one_pow]⟩
    have hz : star w.vec ⬝ᵥ z.vec = 0 :=
      (ip W x).symm.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx)
    exact ge.trans ((rq x).trans_le (bound z hz))
  -- The target and an orthogonal maximizer span a plane with every quotient at least b.
  · let U := Submodule.span ℂ ({W, V} : Set E)
    have on : Orthonormal ℂ (![W, V] : Fin 2 → E) := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
        first | exact ww | exact vv | exact hv | exact hwv
    have rg : Set.range (![W, V] : Fin 2 → E) = {W, V} := Matrix.range_cons_cons_empty W V _
    have dU : Module.finrank ℂ U = 2 := by
      change Module.finrank ℂ (Submodule.span ℂ {W, V}) = 2
      rw [← rg]
      exact finrank_span_eq_card on.linearIndependent
    obtain ⟨x, hx, unit, le⟩ := exists_unit_le_of_submodule symm dim hd U dU
    obtain ⟨s, t, st⟩ := Submodule.mem_span_pair.mp hx
    have nx : inner ℂ x x = 1 := by simp [unit]
    rw [← st] at nx
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ww, vv, hv,
      hwv, mul_zero, mul_one, zero_add, add_zero] at nx
    have weight : Complex.normSq s + Complex.normSq t = 1 := by
      simpa [Complex.normSq_apply] using congrArg Complex.re nx
    have q : rayleighForm L x = Complex.normSq s + b * Complex.normSq t := by
      rw [← st]; change (inner ℂ (L (s • W + t • V)) (s • W + t • V)).re = _
      rw [map_add, map_smul, map_smul, lW, lV]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ww, vv, hv,
        hwv, mul_zero, mul_one, zero_add, add_zero]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
    rw [q] at le
    apply le_trans _ le
    nlinarith [mul_nonneg (sub_nonneg.mpr bl) (Complex.normSq_nonneg s)]

/-- **Spectral meaning of the orthogonal-input supremum.** The worst passing probability
is the second largest eigenvalue of the verification operator, counting multiplicity. A
passing eigenvalue of one need not be simple.

Source: Zhu and Hayashi, Phys. Rev. A 99 (2019), 052346,
[DOI](https://doi.org/10.1103/PhysRevA.99.052346), read in
[arXiv:1901.09772v2, (1), p. 2](https://arxiv.org/pdf/1901.09772v2#page=2) and
[(27), p. 4](https://arxiv.org/pdf/1901.09772v2#page=4). The paper credits (1) to Pallister,
Linden and Montanaro [8] and Zhu and Hayashi [16]. -/
public theorem worstPass_eq_second (hd : 2 ≤ Fintype.card n)
    (u : g → unitaryGroup n ℂ) (p : ProbDistribution g) :
    ∃ H : (verificationOperator u p).IsHermitian,
      worstPass u p = H.eigenvalues₀ ⟨1, by
        rw [Fintype.card_prod]; nlinarith⟩ := by
  let A := T u p; let B := verificationOperator u p; let b := top A
  have hm := ray u p hd; obtain ⟨v, orth, qv⟩ := hm.1
  have hb := le_top A
  have eq : B *ᵥ v.vec = A.mat *ᵥ v.vec := by
    have t : target *ᵥ v.vec = 0 := by
      change vecMulVec φ (star φ) *ᵥ v.vec = 0
      rw [vecMulVec_mulVec, orth]; simp
    rw [decomp, Matrix.sub_mulVec, t, sub_zero]
  change b = (star v.vec ⬝ᵥ (B *ᵥ v.vec)).re at qv
  have D : (b • (1 : M n) - A.mat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)
  have z := D.dotProduct_mulVec_nonneg v.vec
  have zr : (star v.vec ⬝ᵥ ((b • (1 : M n) - A.mat) *ᵥ v.vec)).re = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      unit_norm, ← eq]
    simp [Complex.real_smul, qv]
  have zz := D.dotProduct_mulVec_zero_iff.mp (Complex.ext zr (Complex.nonneg_iff.mp z).2.symm)
  have eig : B *ᵥ v.vec = (b : ℂ) • v.vec := by
    rw [eq]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at zz
    exact zz.symm
  have b1 : b ≤ 1 := by
    have cmp :=
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (op_le u p))).re_dotProduct_nonneg v.vec
    change 0 ≤ (star v.vec ⬝ᵥ ((1 - B) *ᵥ v.vec)).re at cmp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, unit_norm, Complex.sub_re,
      Complex.one_re, ← qv] at cmp
    linarith
  refine ⟨opH u p, ?_⟩; rw [worst_top u p hd]; symm
  exact second_eq _ B (opH u p) (Ket.MES n) v b (op_fix ..) eig orth b1
    (fun w hw ↦ hm.2 ⟨w, hw, rfl⟩)

end PhyslibExt.QuantumInfo.ConjugateBasisVerification
