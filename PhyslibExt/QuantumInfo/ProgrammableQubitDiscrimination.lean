/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Pure.Qubit
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Universal programmable discrimination of two unknown qubits

Two program qubits specify possible inputs without a classical description of either state.

## i. Overview

Registers $A,B$ hold one copy each of unknown pure qubits $p,q$. With equal probabilities the
data qubit in register $C$ is another copy of $p$ or of $q$. A three-outcome joint measurement
can announce a match with the first program, a match with the second, or an inconclusive result.
It must never announce a wrong match for **any** pair. Averaged over independent Haar-distributed
pure programs, its success is at most $1/6$. A universal measurement attains this average.

## ii. Key results

* `ProgrammableQubit.haar_first_moment` gives the normalized qubit average of a quadratic form.
* `ProgrammableQubit.singlet_success` proves universal absence of errors and the conditional
  probability $(1-|\langle p,q\rangle|^2)/3$ on each of the two inputs.
* `ProgrammableQubit.optimal_identification` proves that $1/6$ is the greatest mean success
  probability over all universally unambiguous POVMs, not just scalar multiples of singlet tests.

## iii. Table of contents

* A. The two singlet supports
* B. Independent uniform qubit programs
* C. Feasibility and compression of arbitrary effects
* D. Conditional and average Born probabilities
* E. The programmable discriminator and its optimality

## iv. References

J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in arXiv:quant-ph/0504201v1,
(1)–(9), p. 2, (17)–(19), p. 3, and the discussion of the all-input average and Fig. 1, p. 4.
They give the prior-dependent optimum and the attaining singlet effects; for equal priors (19)
gives coefficient $2/3$. They explicitly report the optimal mean $1/6$ after Fig. 1. Their
discussion of (7) refers to Bergou, Hillery and Bužek [17], listed as in preparation, for the
scalar choice of the free-qubit operators; [17] was not consulted here. Only equal priors are
formalized here. No assumption about covariance is made in the measurement class.
-/

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory Finset
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate

namespace ProgrammableQubit

/-! ## A. The two singlet supports -/

/-- Single-qubit computational labels. -/
private abbrev Q :=
  Qubit

/-- The two program registers followed by the data register. -/
private abbrev T :=
  Q × Q × Q

/-- Complex coordinate matrices. -/
private abbrev Mat (A B : Type*) :=
  Matrix A B ℂ

/-- Amplitudes of the unnormalized singlet, with values $+1$ on 01 and $-1$ on 10. -/
private def eps (j k : Q) : ℂ :=
  !![0, 1; -1, 0] j k

/-- Entry of the insertion of the $BC$ singlet at a fixed $A$ coordinate. -/
private def S (v : T) (i : Q) : ℂ :=
  if v.1 = i then eps v.2.1 v.2.2 else 0

/-- Matrix inserting the unnormalized singlet on $BC$. -/
private def V : Mat T Q :=
  .of S

/-- Exchange the two program slots without moving the data slot. -/
private def flip (v : T) : T :=
  (v.2.1, v.1, v.2.2)

/-- Matrix inserting the unnormalized singlet on $AC$. -/
private def U : Mat T Q :=
  V.submatrix flip id

/-- Coordinate vector of a three-qubit product, in program-program-data order. -/
private def vec (a b c : Q → ℂ) (i : T) :=
  a i.1 * b i.2.1 * c i.2.2

/-- Alternating product of two qubit amplitude vectors. -/
private def det2 (a b : Q → ℂ) :=
  a 0 * b 1 - a 1 * b 0

private lemma vvec (a b c : Q → ℂ) : Vᴴ *ᵥ vec a b c = det2 b c • a := by
  funext i
  fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, V, S, vec,
        eps, det2] <;>
    ring

private lemma uvec (a b c : Q → ℂ) : Uᴴ *ᵥ vec a b c = det2 a c • b := by
  funext i
  fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, V, S, U, flip,
        vec, eps, det2] <;>
    ring

private lemma grams :
    Vᴴ * V = (2 : ℂ) • (1 : Mat Q Q) ∧
      Uᴴ * U = (2 : ℂ) • (1 : Mat Q Q) ∧ Vᴴ * U = 1 ∧ Uᴴ * V = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [V, S, U, flip, eps, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Complex.star_def]

/-- Sum of the two insertions, used to compress the completeness equation. -/
private def W : Mat T Q :=
  V + U

private lemma gramW :
    Wᴴ * W = (6 : ℂ) • (1 : Mat Q Q) ∧
      Wᴴ * V = (3 : ℂ) • (1 : Mat Q Q) ∧
        Wᴴ * U = (3 : ℂ) • (1 : Mat Q Q) ∧
          Vᴴ * W = (3 : ℂ) • (1 : Mat Q Q) ∧ Uᴴ * W = (3 : ℂ) • (1 : Mat Q Q) := by
  obtain ⟨hv, hu, hvu, huv⟩ := grams
  simp only [W, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hv, hu, hvu, huv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> by_cases h : i = j <;>
    norm_num [Matrix.one_apply, h]

-- Testing a zero-error effect on |00⟩, |11⟩ and |++⟩ in the repeated pair
-- kills the symmetric columns, including their mixed sum. The remaining columns are singlets.
private lemma support_aux (F : Mat T T) (kill : ∀ a b : Ket Q, F *ᵥ vec a b b = 0) :
    F * V * Vᴴ = (2 : ℂ) • F := by
  have diag (i j : Q) (o : T) : F o (i, j, j) = 0 := by
    have h := congrFun (kill (Ket.basis i) (Ket.basis j)) o
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vec, Ket.basis, Ket.apply,
      ite_mul, mul_ite, Finset.sum_ite_irrel, eq_comm] using h
  let p : Ket Q :=
    ⟨fun _ ↦ (Real.sqrt (1 / 2) : ℝ), by
      norm_num [Fin.sum_univ_two, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt]⟩
  have coeff : ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (Real.sqrt (1 / 2) : ℝ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have anti (i : Q) (o : T) : F o (i, 0, 1) + F o (i, 1, 0) = 0 := by
    have h := congrFun (kill (Ket.basis i) p) o
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vec, Ket.basis, Ket.apply, p,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at h
    simp only [Fin.sum_univ_two, diag, coeff, zero_mul, Pi.zero_apply] at h
    fin_cases i <;> norm_num at h ⊢ <;> linear_combination 2 * h
  ext o ⟨i, j, k⟩
  fin_cases j <;> fin_cases k <;>
      simp only [V, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, S, eps, cons_val',
        cons_val_fin_one, mul_ite, mul_zero, Fintype.sum_prod_type, sum_ite_irrel,
        Fin.sum_univ_two, cons_val_zero, cons_val_one, diag, mul_one, zero_add, mul_neg,
        add_zero, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte, conjTranspose_apply,
        ite_self, star_zero, Matrix.smul_apply, smul_eq_mul, Fin.mk_one, RCLike.star_def,
        MonoidWithZeroHom.map_ite_one_zero, sum_ite_eq] <;>
        fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte, map_neg, map_one, mul_neg,
        mul_one, neg_add_rev, neg_neg, zero_ne_one, map_zero, mul_zero, add_zero, one_ne_zero,
        zero_add] <;>
    first
    | linear_combination anti _ o
    | linear_combination -anti _ o

/-- Relabel the input columns by swapping the two program slots. -/
private def flipF (F : Mat T T) :=
  F.submatrix id flip

private lemma support2 (F : Mat T T) (kill : ∀ a b : Ket Q, F *ᵥ vec a b a = 0) :
    F * U * Uᴴ = (2 : ℂ) • F := by
  have eq (o : T) (a b : Q → ℂ) : (flipF F *ᵥ vec b a a) o = (F *ᵥ vec a b a) o := by
    simp only [flipF, mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply, id_eq, vec,
      flip]
    rw [Finset.sum_comm]; congr 1; funext i; congr 1; funext j; congr 1; funext k; ring
  have hf :=
    support_aux (flipF F) (fun b a ↦ funext fun o ↦ (eq o a b).trans (congrFun (kill a b) o))
  let e : T ≃ T := ⟨flip, flip, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmat : flipF F * V = F * U := by
    ext o j
    exact (Equiv.sum_comp e (fun t ↦ F o t * U t j))
  ext o j; have he := congrFun₂ hf o (flip j); rw [hmat] at he; exact he

/-! ## B. Independent uniform qubit programs -/

/-- Unitary group of a single qubit. -/
private abbrev G :=
  Matrix.unitaryGroup Q ℂ

/-- Unit ket consisting of the first column of a qubit unitary. -/
private def col (u : G) : Ket Q :=
  ⟨fun i ↦ u.val i 0,
    by
    have h := congrArg (fun X : Mat Q Q ↦ (X 0 0).re) (Matrix.UnitaryGroup.star_mul_self u)
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using
      h⟩

private instance compG : CompactSpace G := by
  change CompactSpace (↑(unitary (Mat Q Q)) : Set (Mat Q Q))
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary ?_
  intro U hU i j; rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

private instance measurableG : MeasurableSpace G :=
  borel G

private instance borelG : BorelSpace G :=
  ⟨rfl⟩

/-- Haar measure normalized on the whole compact unitary group. -/
private def μ : Measure G :=
  Measure.haarMeasure
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)

private instance probG : IsProbabilityMeasure μ :=
  ⟨Measure.haarMeasure_self (K₀ :=
      (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G))⟩

private instance haarG : μ.IsHaarMeasure := by unfold μ; infer_instance

/-- Integration of continuous complex functions against normalized Haar measure. -/
private def avg : C(G, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ u, f u ∂μ
  map_add' f
    g :=
    integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' _ _ := integral_const_mul ..

/-- Continuous coordinate function of the sampled first column. -/
private def e (i : Q) : C(G, ℂ) :=
  ⟨fun u ↦ u.val i 0,
    (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)⟩

/-- Entry of the first-column projector, with its first coordinate conjugated. -/
private def mon (i j : Q) :=
  star (e i) * e j

/-- Mean of one complex projector entry. -/
private def mom (i j : Q) :=
  avg (mon i j)

private lemma evalX (u : G) (i : Q) : (Qubit.X * u).val i 0 = u.val (1 - i) 0 := by
  fin_cases i <;> norm_num [Qubit.X, Matrix.mul_apply, Fin.sum_univ_two]

private lemma evalZ (u : G) (i : Q) :
    (Qubit.Z * u).val i 0 = (if i = 0 then 1 else -1) * u.val i 0 := by
  fin_cases i <;> norm_num [Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mom_eq (i j : Q) : mom i j = if i = j then 1 / 2 else 0 := by
  have dg : mom 0 0 = mom 1 1 := by
    change (∫ u, mon 0 0 u ∂μ) = _
    rw [← integral_mul_left_eq_self (fun u ↦ mon 0 0 u) Qubit.X]; apply integral_congr_ae
    filter_upwards with u
    change star ((Qubit.X * u).val 0 0) * (Qubit.X * u).val 0 0 = _; rw [evalX]; rfl
  have tot : mom 0 0 + mom 1 1 = 1 := by
    change avg (mon 0 0) + avg (mon 1 1) = _; rw [← map_add]
    have hh : mon 0 0 + mon 1 1 = 1 := by
      ext u; have h := congrFun₂ (Matrix.UnitaryGroup.star_mul_self u) 0 0
      change star (u.val 0 0) * u.val 0 0 + star (u.val 1 0) * u.val 1 0 = 1
      simpa only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq] using h
    rw [hh]; change (∫ _ : G, (1 : ℂ) ∂μ) = 1; simp
  have off (i j : Q) (hij : i ≠ j) : mom i j = 0 := by
    have hn : mom i j = -mom i j :=
      by
      change (∫ u, mon i j u ∂μ) = -(∫ u, mon i j u ∂μ)
      conv_lhs => rw [← integral_mul_left_eq_self (fun u ↦ mon i j u) Qubit.Z]
      rw [← integral_neg]; apply integral_congr_ae; filter_upwards with u
      change
        star ((Qubit.Z * u).val i 0) * (Qubit.Z * u).val j 0 = -(star (u.val i 0) * u.val j 0)
      rw [evalZ, evalZ]; fin_cases i <;> fin_cases j <;> norm_num at *
    linear_combination hn / 2
  fin_cases i <;> fin_cases j <;> norm_num [off] <;>
    first
    | linear_combination (tot + dg) / 2
    | linear_combination (tot - dg) / 2

/-- Complex quadratic form of an effect at an amplitude vector. -/
private def quad {D : Type*} [Fintype D] (F : Mat D D) (x : D → ℂ) :=
  star x ⬝ᵥ (F *ᵥ x)

private lemma haarQuad (F : Mat Q Q) : (∫ u, quad F (col u) ∂μ) = F.trace / 2 := by
  let f := ∑ i, ∑ j, (F i j) • mon i j
  have hf (u : G) : quad F (col u) = f u := by
    simp [f, quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mon, e, col, Ket.apply]; ring
  have h (i j : Q) : avg (mon i j) = if i = j then 1 / 2 else 0 := mom_eq i j
  simp_rw [hf]; change avg f = _; simp only [f, map_sum, map_smul, smul_eq_mul, h]
  norm_num [Matrix.trace, Fin.sum_univ_two]; ring

/-- Rank-one matrix expressing the squared alternating product with a fixed qubit. -/
private def Dmat (p : Q → ℂ) : Mat Q Q :=
  Matrix.vecMulVec ![star (p 1), -star (p 0)] ![p 1, -p 0]

private lemma det_quad (q p : Q → ℂ) : (Complex.normSq (det2 q p) : ℂ) = quad (Dmat p) q := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp [quad, Dmat, vecMulVec, dotProduct, mulVec, Fin.sum_univ_two, det2]; ring

private lemma det_avg (p : Ket Q) : (∫ u, (Complex.normSq (det2 (col u) p) : ℂ) ∂μ) = 1 / 2 := by
  simp_rw [det_quad, haarQuad]; congr 1
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Dmat, vecMulVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h := congrArg Complex.ofReal p.normalized
  simp only [Fin.sum_univ_two, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one] at h
  simp only [Complex.star_def]; linear_combination h

/-! ## C. Feasibility and compression of arbitrary effects -/

/-- Coefficient matrix on the free qubit, using an insertion with squared norm two. -/
private def M0 (S : Mat T Q) (E : Mat T T) :=
  ((1 / 4 : ℂ) • (Sᴴ * E * S))

private lemma decomp (S : Mat T Q) (E : Mat T T) (hE : E.IsHermitian)
    (h : E * S * Sᴴ = (2 : ℂ) • E) : E = S * M0 S E * Sᴴ := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hE.eq, conjTranspose_smul] at h'
  norm_num at h'
  rw [← Matrix.mul_assoc] at h'; unfold M0; rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [← Matrix.mul_assoc]; rw [h', Matrix.smul_mul, Matrix.smul_mul, h]
  norm_num [smul_smul]

private lemma qconj {A B : Type*} [Fintype A] [Fintype B] (S : Mat A B) (D : Mat B B)
    (x : A → ℂ) : quad (S * D * Sᴴ) x = quad D (Sᴴ *ᵥ x) := by
  unfold quad
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]; congr 1
  rw [star_mulVec, conjTranspose_conjTranspose]

private lemma qscale (D : Mat Q Q) (a : ℂ) (x : Q → ℂ) :
    quad D (a • x) = (Complex.normSq a : ℂ) * quad D x := by
  simp only [quad, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- First conclusive effect, equal to two thirds of the $BC$ singlet projector. -/
private def A0 :=
  ((1 / 3 : ℂ) • (V * Vᴴ))

/-- Second conclusive effect, equal to two thirds of the $AC$ singlet projector. -/
private def A1 :=
  ((1 / 3 : ℂ) • (U * Uᴴ))

/-- Inconclusive effect completing the two conclusive effects to the identity. -/
private def failure : Mat T T :=
  1 - A0 - A1

private lemma masses : A0.PosSemidef ∧ A1.PosSemidef :=
  ⟨(posSemidef_self_mul_conjTranspose _).smul
      (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 3),
    (posSemidef_self_mul_conjTranspose _).smul
      (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 3)⟩

-- The inconclusive effect is a sum of two positive squares, using the difference
-- of the two singlet insertions for the residual term.
private lemma failure_psd : failure.PosSemidef := by
  let F := failure; let L := V - U
  have iden : F = F * Fᴴ + (1 / 9 : ℂ) • (L * Lᴴ) := by
    dsimp only [F, failure, A0, A1, L]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have e (A B C D : Mat T Q) : (A * Bᴴ) * (C * Dᴴ) = A * (Bᴴ * C) * Dᴴ := by
      simp only [Matrix.mul_assoc]
    simp only [e, grams.1, grams.2.1, grams.2.2.1, grams.2.2.2, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num; module
  rw [show failure = F from rfl, iden]
  exact
    (posSemidef_self_mul_conjTranspose _).add
      ((posSemidef_self_mul_conjTranspose _).smul
        (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 9))

/-- The feasible three-outcome joint singlet measurement. -/
private def pov : POVM (Fin 3) T where
  mats := ![⟨A0, masses.1.1⟩, ⟨A1, masses.2.1⟩, ⟨failure, failure_psd.1⟩]
  nonneg i := by
    fin_cases i
    · exact HermitianMat.zero_le_iff.mpr masses.1
    · exact HermitianMat.zero_le_iff.mpr masses.2
    · exact HermitianMat.zero_le_iff.mpr failure_psd
  normalized := by
    ext1; rw [HermitianMat.mat_finset_sum]
    change ∑ i : Fin 3, _ = (1 : Mat T T); rw [Fin.sum_univ_three]
    change A0 + A1 + (1 - A0 - A1) = 1; abel

/-- Operator-annihilation form of the no-error condition on both labels. -/
private def exactP (P : POVM (Fin 3) T) :=
  (∀ p q : Ket Q, (P.mats 0).mat *ᵥ vec p q q = 0) ∧
    (∀ p q : Ket Q, (P.mats 1).mat *ᵥ vec p q p = 0)

private lemma admissible : exactP pov := by
  constructor <;> intro p q
  · change ((1 / 3 : ℂ) • (V * Vᴴ)) *ᵥ vec p q q = 0
    rw [Matrix.smul_mulVec, ← mulVec_mulVec, vvec]; simp [det2, mul_comm]
  · change ((1 / 3 : ℂ) • (U * Uᴴ)) *ᵥ vec p q p = 0
    rw [Matrix.smul_mulVec, ← mulVec_mulVec, uvec]; simp [det2, mul_comm]

-- Compress completeness by W = V + U. In these unnormalized coordinates W†W = 6I
-- but W†V = W†U = 3I, so positivity of the third compressed effect gives the trace bound.
private lemma constraint (P : POVM (Fin 3) T) (h : exactP P) :
    ((M0 V (P.mats 0).mat).trace).re + ((M0 U (P.mats 1).mat).trace).re ≤ 4 / 3 := by
  let E := fun i ↦ (P.mats i).mat; let M := M0 V (E 0); let N := M0 U (E 1)
  have h1 : E 0 = V * M * Vᴴ := decomp _ _ (P.mats 0).property (support_aux _ h.1)
  have h2 : E 1 = U * N * Uᴴ := decomp _ _ (P.mats 1).property (support2 _ h.2)
  have hn := congrArg HermitianMat.mat P.normalized
  rw [HermitianMat.mat_finset_sum, Fin.sum_univ_three] at hn
  change E 0 + E 1 + E 2 = 1 at hn
  have iden := congrArg (fun Z : Mat T T ↦ Wᴴ * Z * W) hn
  have obj (S : Mat T Q) (D : Mat Q Q) : Wᴴ * (S * D * Sᴴ) * W = (Wᴴ * S) * D * (Sᴴ * W) := by
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, h2, obj, gramW.1, gramW.2.1,
    gramW.2.2.1, gramW.2.2.2.1, gramW.2.2.2.2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul] at iden
  have ht := congrArg (fun Z : Mat Q Q ↦ Z.trace.re) iden
  have hpos := (HermitianMat.zero_le_iff.mp (P.nonneg 2)).conjTranspose_mul_mul_same W
  have hh := hpos.trace_nonneg; change 0 ≤ (Wᴴ * E 2 * W).trace at hh
  have hr := Complex.nonneg_iff.mp hh
  simp [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul] at ht
  change M.trace.re + N.trace.re ≤ 4 / 3; linarith

/-! ## D. Conditional and average Born probabilities -/

private lemma normalized (p : Ket Q) : (star (p 0) * p 0 + star (p 1) * p 1 : ℂ) = 1 := by
  have h := congrArg Complex.ofReal p.normalized
  simpa only [Fin.sum_univ_two, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one, Complex.star_def] using h

private lemma lagrange (p q : Ket Q) :
    Complex.normSq (det2 q p) = 1 - Complex.normSq (Braket.dot p q) := by
  apply Complex.ofReal_injective; push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  change _ = 1 - conj (∑ j, conj (p j) * q j) * (∑ j, conj (p j) * q j)
  have hpq := congrArg₂ (· * ·) (normalized p) (normalized q); rw [mul_one] at hpq
  rw [← hpq]
  simp only [det2, Fin.sum_univ_two, map_add, map_mul, map_sub, Complex.conj_conj,
    Complex.star_def]
  ring

/-- Unit product ket containing the two programs and the data. -/
private def input (p q r : Ket Q) : Ket T :=
  p ⊗ᵠ (q ⊗ᵠ r)

/-- One outcome probability when measuring the pure product input. -/
private def born (P : POVM (Fin 3) T) (j : Fin 3) (p q r : Ket Q) : ℝ :=
  P.measure (MState.pure (input p q r)) j

private lemma born_eq (P : POVM (Fin 3) T) (j : Fin 3) (p q r : Ket Q) :
    born P j p q r = (quad (P.mats j).mat (vec p q r)).re := by
  change inner ℝ (P.mats j) (MState.pure (input p q r)).M = _
  rw [HermitianMat.inner_eq_re_trace]
  change
    ((P.mats j).mat *
          Matrix.vecMulVec (fun i ↦ (input p q r) i)
            (fun i ↦ star ((input p q r) i))).trace.re =
      _
  rw [mul_vecMulVec, trace_vecMulVec]
  change _ = (star (vec p q r) ⬝ᵥ (P.mats j).mat *ᵥ vec p q r).re
  have hh : ((input p q r) : T → ℂ) = vec p q r := by
    funext ⟨a, b, c⟩
    change p a * (q b * r c) = (p a * q b) * r c; ring
  simp_rw [show ∀ i, (input p q r) i = vec p q r i from congrFun hh]; rw [dotProduct_comm]
  rfl

private lemma born_zero (P : POVM (Fin 3) T) (j : Fin 3) (p q r : Ket Q) :
    born P j p q r = 0 ↔ (P.mats j).mat *ᵥ vec p q r = 0 := by
  have h := HermitianMat.zero_le_iff.mp (P.nonneg j)
  rw [born_eq, ← h.dotProduct_mulVec_zero_iff]; change (quad _ _).re = 0 ↔ quad _ _ = 0
  have pos := Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (vec p q r)); constructor
  · intro hz; exact Complex.ext hz pos.2.symm
  · intro hz; rw [hz, Complex.zero_re]

/-- Universal zero Born weight for the wrong label on both possible data states. -/
private def valid (P : POVM (Fin 3) T) :=
  (∀ p q, born P 0 p q q = 0) ∧ (∀ p q, born P 1 p q p = 0)

private lemma valid_iff (P : POVM (Fin 3) T) : valid P ↔ exactP P := by
  simp only [valid, exactP, born_zero]

private lemma real_quad_avg (F : Mat Q Q) : (∫ u, (quad F (col u)).re ∂μ) = F.trace.re / 2 := by
  have hc (i : Q) : Continuous fun u : G ↦ col u i := (e i).continuous
  have hi : Continuous fun u : G ↦ quad F (col u) := by
    change Continuous fun u : G ↦ ∑ i, star (col u i) * ∑ j, F i j * col u j; fun_prop
  have hI := hi.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ u, quad F (col u) ∂μ).re := integral_re hI
    _ = _ := by rw [haarQuad]; norm_num [Complex.div_re]

private lemma real_det_avg (p : Ket Q) : (∫ u, Complex.normSq (det2 (col u) p) ∂μ) = 1 / 2 := by
  have hc (i : Q) : Continuous fun u : G ↦ col u i := (e i).continuous
  have hi : Continuous fun u : G ↦ ((Complex.normSq (det2 (col u) p)) : ℂ) := by
    unfold det2
    fun_prop
  have hI := hi.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ u, ((Complex.normSq (det2 (col u) p)) : ℂ) ∂μ).re := integral_re hI
    _ = _ := by rw [det_avg]; norm_num

/-- Fair-label mean with independent normalized Haar draws for the two unknown programs. -/
private def mean (P : POVM (Fin 3) T) :=
  ((∫ u, ∫ v, born P 0 (col u) (col v) (col u) ∂μ ∂μ) +
      (∫ u, ∫ v, born P 1 (col v) (col u) (col u) ∂μ ∂μ)) /
    2

private lemma facts (P : POVM (Fin 3) T) (h : valid P) :
    let M := M0 V (P.mats 0).mat
    let N := M0 U (P.mats 1).mat
    (∀ p q : Ket Q, born P 0 p q p = Complex.normSq (det2 q p) * (quad M p).re) ∧
      (∀ p q : Ket Q, born P 1 q p p = Complex.normSq (det2 q p) * (quad N p).re) := by
  intro M N; have hh := (valid_iff P).1 h; constructor <;> intro p q
  · have hm : (P.mats 0).mat = V * M * Vᴴ :=
      decomp _ _ (P.mats 0).property (support_aux _ hh.1)
    rw [born_eq, hm, qconj, vvec, qscale]; simp
  · have hn : (P.mats 1).mat = U * N * Uᴴ := decomp _ _ (P.mats 1).property (support2 _ hh.2)
    rw [born_eq, hn, qconj, uvec, qscale]; simp

private lemma mean_eq (P : POVM (Fin 3) T) (h : valid P) :
    mean P = ((M0 V (P.mats 0).mat).trace.re + (M0 U (P.mats 1).mat).trace.re) / 8 := by
  obtain ⟨h0, h1⟩ := facts P h; unfold mean
  simp_rw [h0, h1, integral_mul_const, real_det_avg, integral_const_mul, real_quad_avg]; ring

private lemma optimal_hits (p q : Ket Q) :
    born pov 0 p q p = (1 - Complex.normSq (Braket.dot p q)) / 3 ∧
      born pov 1 p q q = (1 - Complex.normSq (Braket.dot p q)) / 3 := by
  have h (S : Mat T Q) (x : T → ℂ) :
    quad ((1 / 3 : ℂ) • (S * Sᴴ)) x = (1 / 3 : ℂ) * quad (1 : Mat Q Q) (Sᴴ *ᵥ x) := by
    change star x ⬝ᵥ _ = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← qconj, Matrix.mul_one]; rfl
  have hu (r : Ket Q) : quad (1 : Mat Q Q) r = 1 := by
    unfold quad; rw [one_mulVec]
    simpa [dotProduct, Fin.sum_univ_two] using normalized r
  have hh : Complex.normSq (det2 p q) = Complex.normSq (det2 q p) := by
    rw [show det2 p q = -det2 q p by unfold det2; ring, Complex.normSq_neg]
  constructor
  · rw [born_eq]; change (quad ((1 / 3 : ℂ) • (V * Vᴴ)) (vec p q p)).re = _
    rw [h, vvec, qscale, hu, mul_one, lagrange p q]; norm_num [Complex.mul_re]; ring
  · rw [born_eq]; change (quad ((1 / 3 : ℂ) • (U * Uᴴ)) (vec p q q)).re = _
    rw [h, uvec, qscale, hu, mul_one, hh, lagrange p q]; norm_num [Complex.mul_re]; ring

private lemma opt_mean : mean pov = 1 / 6 := by
  rw [mean_eq pov ((valid_iff _).2 admissible)]
  have hh (S : Mat T Q) (hg : Sᴴ * S = (2 : ℂ) • (1 : Mat Q Q)) :
    M0 S ((1 / 3 : ℂ) • (S * Sᴴ)) = (1 / 3 : ℂ) • (1 : Mat Q Q) := by
    unfold M0
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (Sᴴ * S), hg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul]
    norm_num [smul_smul]
  change ((M0 V A0).trace.re + (M0 U A1).trace.re) / 8 = 1 / 6
  rw [A0, A1, hh V grams.1, hh U grams.2.1]; norm_num [Matrix.trace_smul, smul_eq_mul]


/-! ## E. The programmable discriminator and its optimality -/

/-- **Normalized uniform unitary for a qubit program.** Haar measure on the Borel group $U(2)$,
normalized to mass one on the compact group. Applying a sampled unitary to $|0\rangle$ gives the
uniform pure-qubit program; the global phase does not enter any measurement probability.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, all-input average,
p. 4](https://arxiv.org/pdf/quant-ph/0504201v1#page=4).
The normalized group measure for the input average is defined here. -/
def programHaar : @Measure (Matrix.unitaryGroup Qubit ℂ) (borel _) := by
  letI : MeasurableSpace (Matrix.unitaryGroup Qubit ℂ) := borel _
  letI : BorelSpace (Matrix.unitaryGroup Qubit ℂ) := ⟨rfl⟩
  letI : CompactSpace (Matrix.unitaryGroup Qubit ℂ) := by exact compG
  exact Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup Qubit ℂ))

/-- **Program ket from the first column.** For $U\in U(2)$, the program ket is $U|0\rangle$,
the first column of $U$. A normalized Haar draw gives a uniform pure-qubit program.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, all-input average,
p. 4](https://arxiv.org/pdf/quant-ph/0504201v1#page=4).
This realization of the uniform pure-qubit program is defined here. -/
def programKet (u : Matrix.unitaryGroup Qubit ℂ) : Ket Qubit :=
  ⟨fun i ↦ u.val i 0, by exact (col u).normalized'⟩

/-- **First moment of a uniform qubit program.** For every complex two-by-two matrix $F$, the
mean of $\langle p|F|p\rangle$ is $\operatorname{Tr}(F)/2$. No invertibility, positivity or
Hermiticity of $F$ is needed. In particular the mean rank-one input projector is $I/2$.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, all-input average,
p. 4](https://arxiv.org/pdf/quant-ph/0504201v1#page=4).
The full complex first-moment identity for this Haar model is proved here. -/
lemma haar_first_moment (F : Matrix Qubit Qubit ℂ) :
    letI : MeasurableSpace (Matrix.unitaryGroup Qubit ℂ) := borel _
    (∫ u, star ((programKet u : Qubit → ℂ)) ⬝ᵥ (F *ᵥ (programKet u : Qubit → ℂ))
      ∂programHaar) = F.trace / 2 := by exact haarQuad F

/-- **Born probability of a reported match or failure.** For programs $p,q$, data qubit $r$,
and outcome $j$ with effect $E_j$, the probability is
$\langle p\otimes q\otimes r|E_j|p\otimes q\otimes r\rangle$. Outcome $0$ reports program $A$,
outcome $1$ reports program $B$, and outcome $2$ is inconclusive. The source labels these
outcomes $1,2,0$, respectively.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, (1)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0504201v1#page=2). -/
def response (P : POVM (Fin 3) (Qubit × Qubit × Qubit)) (j : Fin 3) (p q r : Ket Qubit) : ℝ :=
  P.measure (MState.pure (p ⊗ᵠ (q ⊗ᵠ r))) j

/-- **Universal unambiguity.** The first match has zero Born probability when the second
program supplies the data, and conversely. Both requirements hold for every pair of pure
qubits, not merely almost surely. When both programs are identical both match flags must vanish.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, (1)–(4), p. 2](https://arxiv.org/pdf/quant-ph/0504201v1#page=2). -/
def IsUnambiguous (P : POVM (Fin 3) (Qubit × Qubit × Qubit)) : Prop :=
  (∀ p q : Ket Qubit, response P 0 p q q = 0) ∧ (∀ p q : Ket Qubit, response P 1 p q p = 0)

/-- **Success averaged over the unknown programs.** Choose the matching label with probability
one half and sample the matching and nonmatching programs independently from the normalized
Haar qubit ensemble. In each integral the outer unitary prepares the matching state. For the
second label the nonmatching program therefore occupies $A$ and the matching one occupies $B$.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, all-input average,
p. 4](https://arxiv.org/pdf/quant-ph/0504201v1#page=4).
This independent Haar integral of the two labelled Born probabilities is defined here. -/
def averageSuccess (P : POVM (Fin 3) (Qubit × Qubit × Qubit)) : ℝ :=
  letI : MeasurableSpace (Matrix.unitaryGroup Qubit ℂ) := borel _
  ((∫ u, ∫ v, response P 0 (programKet u) (programKet v) (programKet u) ∂programHaar ∂programHaar) +
   (∫ u, ∫ v, response P 1 (programKet v) (programKet u) (programKet u)
     ∂programHaar ∂programHaar))/2

/-- **Equal-prior singlet measurement.** The first effect is $2/3$ times the singlet projector
on $BC$ tensored with the identity on $A$; the second tests $AC$ and leaves $B$ free. The third
effect is the positive remainder of the identity. The factor $1/3$ in the matrix formula uses
the unnormalized singlet $|01\rangle-|10\rangle$ of squared norm two.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, (5)–(9), p. 2; (17)–(19),
p. 3](https://arxiv.org/pdf/quant-ph/0504201v1#page=3), specialized to equal priors. -/
def singletPOVM : POVM (Fin 3) (Qubit × Qubit × Qubit) :=
  let e : Matrix Qubit Qubit ℂ := !![0,1;-1,0]
  let K : Matrix (Qubit × Qubit × Qubit) Qubit ℂ :=
    .of fun v i ↦ if v.1 = i then e v.2.1 v.2.2 else 0
  let L := K.submatrix (fun v : Qubit × Qubit × Qubit ↦ (v.2.1,v.1,v.2.2)) id
  let A := (1/3 : ℂ) • (K*Kᴴ)
  let B := (1/3 : ℂ) • (L*Lᴴ)
  { mats := ![⟨A, by exact masses.1.1⟩, ⟨B, by exact masses.2.1⟩,
      ⟨1-A-B, by exact failure_psd.1⟩]
    nonneg := by exact pov.nonneg
    normalized := by exact pov.normalized }

/-- **Success of the two singlet tests on fixed programs.** The measurement is universally
unambiguous. For every pair $p,q$ its success on each possible label separately is
$(1-|\langle p,q\rangle|^2)/3$. This is zero on identical rays and $1/3$ on orthogonal ones.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, (5)–(9), p. 2; (17)–(19),
p. 3](https://arxiv.org/pdf/quant-ph/0504201v1#page=3), specialized to equal priors. -/
theorem singlet_success (p q : Ket Qubit) : IsUnambiguous singletPOVM ∧
    response singletPOVM 0 p q p = (1 - ‖Braket.dot p q‖^2)/3 ∧
    response singletPOVM 1 p q q = (1 - ‖Braket.dot p q‖^2)/3 := by
  refine ⟨(valid_iff _).2 admissible, ?_⟩
  rw [← Complex.normSq_eq_norm_sq]
  exact optimal_hits p q

/-- **Sharp average success for a universal programmable qubit discriminator.** Given one copy
of each of two independent Haar-distributed pure qubits and a data qubit equally likely to match
either, the greatest mean success probability is $1/6$. The maximization includes every
three-outcome joint POVM that never gives a wrong label for any pure programs. The two weighted
singlet tests attain the maximum. This is not an assertion of pointwise dominance by a single
POVM over every other unambiguous POVM when the two programs are fixed.

Source: J. A. Bergou and M. Hillery, *A universal programmable quantum state discriminator that is
optimal for unambiguously distinguishing between unknown states*, Phys. Rev. Lett. 94 (2005),
160501, [DOI](https://doi.org/10.1103/PhysRevLett.94.160501), read in
[arXiv:quant-ph/0504201v1, (17)–(19), p. 3](https://arxiv.org/pdf/quant-ph/0504201v1#page=3),
and the discussion before and after Fig. 1, p. 4. The authors explicitly give the equal-prior
optimal average $1/6$. The optimum for the independent Haar integrals over arbitrary
unambiguous POVMs is proved here. -/
theorem optimal_identification :
    IsGreatest {s : ℝ | ∃ P : POVM (Fin 3) (Qubit × Qubit × Qubit),
      IsUnambiguous P ∧ averageSuccess P = s} (1/6) ∧ averageSuccess singletPOVM = 1/6 := by
  refine ⟨⟨⟨singletPOVM, (valid_iff _).2 admissible, opt_mean⟩, ?_⟩, opt_mean⟩
  rintro _ ⟨P, h, rfl⟩
  change mean P ≤ 1/6
  rw [mean_eq P h]; linarith [constraint P ((valid_iff P).1 h)]

end ProgrammableQubit
