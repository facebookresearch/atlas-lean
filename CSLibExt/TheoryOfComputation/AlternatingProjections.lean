/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AlternatingMeasurement
public import CSLibExt.Computability.Complexity.QMA.Definitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Alternating projections and acceptance probability

`Cslib.Complexity.QMA.AlternatingProjectionsWanted.alternating_projections_acceptance_mixture`
bounds the spectral coefficients of the acceptance operator and states the binomial
mixture law for agreements between consecutive alternating measurement outcomes.

## Main results

- `Cslib.Complexity.QMA.AlternatingProjectionsWanted.alternating_projections_acceptance_mixture`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068).
-/

@[expose] public section

namespace Cslib.Complexity.QMA.AlternatingProjectionsWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open scoped BigOperators Matrix

private def overlap (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ) :=
  P + D - P * D - D * P

private theorem overlap_comm (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) : overlap n P D * P = P * overlap n P D := by
  simp only [overlap, add_mul, sub_mul, mul_add, mul_sub, ← mul_assoc, hP]
  noncomm_ring
  simp only [hP]
  abel

private def binomialWeight (p : ℂ) (n k : ℕ) : ℂ :=
  (Nat.choose n k : ℂ) * p ^ k * (1 - p) ^ (n - k)

private theorem binomial_step_zero (p : ℂ) (n : ℕ) :
    binomialWeight p (n + 1) 0 = (1 - p) * binomialWeight p n 0 := by
  simp only [binomialWeight, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul, Nat.sub_zero, pow_succ]
  ring

private theorem binomial_step_succ (p : ℂ) (n k : ℕ) :
    binomialWeight p (n + 1) (k + 1) =
      p * binomialWeight p n k + (1 - p) * binomialWeight p n (k + 1) := by
  by_cases hk : k < n
  · have h1 : n + 1 - (k + 1) = n - k := by omega
    have h2 : n - k = n - (k + 1) + 1 := by omega
    simp only [binomialWeight, Nat.choose_succ_succ', Nat.cast_add, h1, h2, pow_succ]
    ring
  · by_cases heq : k = n
    · subst k
      simp [binomialWeight, pow_succ]
      ring
    · have hlt : n < k := by omega
      have hlt' : n < k + 1 := by omega
      have hlt'' : n + 1 < k + 1 := by omega
      simp [binomialWeight, Nat.choose_eq_zero_of_lt hlt,
        Nat.choose_eq_zero_of_lt hlt', Nat.choose_eq_zero_of_lt hlt'']

private theorem orthonormal_expansion (n : ℕ) (ψ : Fin n → Fin n → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (w : Fin n → ℂ) : w = ∑ j, (star (ψ j) ⬝ᵥ w) • ψ j := by
  classical
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => ψ j i
  have hB : Bᴴ * B = 1 := by
    ext i j
    change (∑ k, star (ψ i k) * ψ j k) = if i = j then 1 else 0
    exact hψ i j
  have hB' : B * Bᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hB
  calc
    w = (B * Bᴴ) *ᵥ w := by rw [hB', Matrix.one_mulVec]
    _ = ∑ j, (star (ψ j) ⬝ᵥ w) • ψ j := by
      rw [← Matrix.mulVec_mulVec]
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.star_apply]
      change (∑ j, ψ j i * ∑ k, star (ψ j k) * w k) =
        ∑ j, (∑ k, star (ψ j k) * w k) * ψ j i
      simp only [mul_comm]

private theorem overlap_swap (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ) :
    overlap n P D = overlap n D P := by
  unfold overlap
  abel

private theorem measured_eigenvector (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hP : P * P = P) (p : ℂ) (v : Fin n → ℂ)
    (hv : overlap n P D *ᵥ v = (1 - p) • v) (b : Bool) :
    overlap n D P *ᵥ ((if b then P else 1 - P) *ᵥ v) =
      (1 - p) • ((if b then P else 1 - P) *ᵥ v) := by
  rw [← overlap_swap]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, overlap_comm n P D hP,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, smul_sub]
  · simp only [↓reduceIte]
    rw [Matrix.mulVec_mulVec, overlap_comm n P D hP,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

private theorem hermitian_move (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (v w : Fin n → ℂ) :
    star (P *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (P *ᵥ w) := by
  rw [Matrix.star_mulVec, hP.eq, ← Matrix.dotProduct_mulVec]

private theorem repeat_inner (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.IsHermitian) (p : ℂ) (v w : Fin n → ℂ)
    (hv : D *ᵥ v = v) (hw : D *ᵥ w = w)
    (heig : overlap n P D *ᵥ w = (1 - p) • w) :
    star v ⬝ᵥ (P *ᵥ w) = p * (star v ⬝ᵥ w) := by
  have hcompress : D *ᵥ (P *ᵥ w) = p • w := by
    have h := heig
    simp only [overlap, Matrix.sub_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, hw] at h
    have hh : (P *ᵥ w + w - P *ᵥ w - D *ᵥ (P *ᵥ w)) =
        w - D *ᵥ (P *ᵥ w) := by abel
    rw [hh] at h
    have h' := congrArg (fun z => w - z) h
    simpa [sub_smul] using h'
  calc
    star v ⬝ᵥ (P *ᵥ w) = star (D *ᵥ v) ⬝ᵥ (P *ᵥ w) := by rw [hv]
    _ = star v ⬝ᵥ (D *ᵥ (P *ᵥ w)) := hermitian_move n D hD v (P *ᵥ w)
    _ = p * (star v ⬝ᵥ w) := by rw [hcompress, dotProduct_smul, smul_eq_mul]

private theorem overlap_complement (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ) :
    overlap n P (1 - D) = 1 - overlap n P D := by
  simp only [overlap, mul_sub, sub_mul, mul_one, one_mul]
  abel

private theorem repeat_inner_false (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.IsHermitian) (p : ℂ) (v w : Fin n → ℂ)
    (hv : D *ᵥ v = 0) (hw : D *ᵥ w = 0)
    (heig : overlap n P D *ᵥ w = (1 - p) • w) :
    star v ⬝ᵥ (P *ᵥ w) = (1 - p) * (star v ⬝ᵥ w) := by
  apply repeat_inner n P (1 - D) (Matrix.isHermitian_one.sub hD) (1 - p) v w
  · simp [Matrix.sub_mulVec, hv]
  · simp [Matrix.sub_mulVec, hw]
  · rw [overlap_complement, Matrix.sub_mulVec, Matrix.one_mulVec, heig]
    simp [sub_smul]

private theorem projected_inner (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (v w : Fin n → ℂ) :
    star (P *ᵥ v) ⬝ᵥ (P *ᵥ w) = star v ⬝ᵥ (P *ᵥ w) := by
  rw [hermitian_move n P hP, Matrix.mulVec_mulVec, hPP]

private theorem complement_idempotent (n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simp only [sub_mul, mul_sub, mul_one, one_mul, hPP]
  abel

private theorem step_inner (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (hD : D.IsHermitian) (hPP : P * P = P)
    (p : ℂ) (v w : Fin n → ℂ) (b c : Bool)
    (hv : D *ᵥ v = (if b then v else 0))
    (hw : D *ᵥ w = (if b then w else 0))
    (heig : overlap n P D *ᵥ w = (1 - p) • w) :
    star ((if c then P else 1 - P) *ᵥ v) ⬝ᵥ
      ((if c then P else 1 - P) *ᵥ w) =
      (if b = c then p else 1 - p) * (star v ⬝ᵥ w) := by
  have hcomp := projected_inner n (1 - P) (Matrix.isHermitian_one.sub hP)
    (complement_idempotent n P hPP) v w
  have hproj := projected_inner n P hP hPP v w
  cases b <;> cases c <;> simp only [↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false] at hv hw ⊢
  · rw [hcomp, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      repeat_inner_false n P D hD p v w hv hw heig]
    ring
  · rw [hproj, repeat_inner_false n P D hD p v w hv hw heig]
  · rw [hcomp, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      repeat_inner n P D hD p v w hv hw heig]
    ring
  · rw [hproj, repeat_inner n P D hD p v w hv hw heig]

private def historyWeight (p : ℂ) : Bool → List Bool → ℂ
  | _, [] => 1
  | b, c :: ys => (if b = c then p else 1 - p) * historyWeight p c ys

private theorem branch_inner (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.IsHermitian) (hD : D.IsHermitian)
    (hPP : P * P = P) (hDD : D * D = D)
    (p : ℂ) (v w : Fin n → ℂ) (b : Bool) (ys : List Bool)
    (hv : D *ᵥ v = (if b then v else 0))
    (hw : D *ᵥ w = (if b then w else 0))
    (heig : overlap n P D *ᵥ w = (1 - p) • w) :
    star (Cslib.Complexity.Classes.QMA.altMeasChain P D ys v) ⬝ᵥ
      Cslib.Complexity.Classes.QMA.altMeasChain P D ys w =
      historyWeight p b ys * (star v ⬝ᵥ w) := by
  induction ys generalizing P D v w b with
  | nil => simp [Cslib.Complexity.Classes.QMA.altMeasChain, historyWeight]
  | cons c ys ih =>
    have heig' := measured_eigenvector n P D hPP p w heig c
    have hv' : P *ᵥ ((if c then P else 1 - P) *ᵥ v) =
        if c then (if c then P else 1 - P) *ᵥ v else 0 := by
      cases c <;> simp [Matrix.mulVec_mulVec, mul_sub, hPP]
    have hw' : P *ᵥ ((if c then P else 1 - P) *ᵥ w) =
        if c then (if c then P else 1 - P) *ᵥ w else 0 := by
      cases c <;> simp [Matrix.mulVec_mulVec, mul_sub, hPP]
    have hrec := ih D P hD hP hDD hPP
      ((if c then P else 1 - P) *ᵥ v) ((if c then P else 1 - P) *ᵥ w)
      c hv' hw' heig'
    rw [step_inner n P D hP hD hPP p v w b c hv hw heig] at hrec
    cases c <;> simpa [Cslib.Complexity.Classes.QMA.altMeasChain,
      historyWeight, mul_left_comm, mul_assoc] using hrec

open scoped ComplexOrder

private theorem verifier_projectors (x : List Bool) (m a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) :
    (altMeasProjAcc x m a gs).IsHermitian ∧
    (altMeasProjAnc x m a).IsHermitian ∧
    altMeasProjAcc x m a gs * altMeasProjAcc x m a gs = altMeasProjAcc x m a gs ∧
    altMeasProjAnc x m a * altMeasProjAnc x m a = altMeasProjAnc x m a := by
  let U := circuitMatrix (x.length + m + a) gs
  let A := acceptProjector (x.length + m + a)
  let E := witnessEmbedding x m a
  have hU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (circuitMatrix_mem_unitaryGroup hgs))
  have hA : A * A = A := by
    dsimp [A, acceptProjector]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hE : Eᴴ * E = 1 := witnessEmbedding_conjTranspose_mul_self x m a
  have hp : (Uᴴ * A * U).IsHermitian := by
    exact ((acceptProjector_posSemidef (x.length + m + a)).conjTranspose_mul_mul_same U).isHermitian
  have hd : (E * Eᴴ).IsHermitian := by
    simpa using (Matrix.isHermitian_mul_conjTranspose_self E)
  refine ⟨hp, hd, ?_, ?_⟩
  · change (Uᴴ * A * U) * (Uᴴ * A * U) = Uᴴ * A * U
    calc
      _ = Uᴴ * A * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * A) * U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hA]
  · change (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ
    calc
      _ = E * (Eᴴ * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.mul_one]

private theorem embedding_inner (x : List Bool) (m a : ℕ)
    (v w : Fin (2 ^ m) → ℂ) :
    star (witnessEmbedding x m a *ᵥ v) ⬝ᵥ (witnessEmbedding x m a *ᵥ w) =
      star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    witnessEmbedding_conjTranspose_mul_self, Matrix.one_mulVec]

private theorem embedding_fixed (x : List Bool) (m a : ℕ)
    (w : Fin (2 ^ m) → ℂ) :
    altMeasProjAnc x m a *ᵥ (witnessEmbedding x m a *ᵥ w) =
      witnessEmbedding x m a *ᵥ w := by
  simp only [altMeasProjAnc, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    witnessEmbedding_conjTranspose_mul_self, Matrix.mul_one]

private theorem embedding_overlap (x : List Bool) (m a : ℕ) (gs : List QGate)
    (p : ℂ) (w : Fin (2 ^ m) → ℂ) (hw : acceptOp x m a gs *ᵥ w = p • w) :
    overlap (2 ^ (x.length + m + a)) (altMeasProjAcc x m a gs)
      (altMeasProjAnc x m a) *ᵥ (witnessEmbedding x m a *ᵥ w) =
      (1 - p) • (witnessEmbedding x m a *ᵥ w) := by
  have hcompress : (witnessEmbedding x m a)ᴴ * altMeasProjAcc x m a gs *
      witnessEmbedding x m a = acceptOp x m a gs := by
    simp only [altMeasProjAcc, acceptOp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h : altMeasProjAnc x m a *ᵥ
      (altMeasProjAcc x m a gs *ᵥ (witnessEmbedding x m a *ᵥ w)) =
        p • (witnessEmbedding x m a *ᵥ w) := by
    simp only [altMeasProjAnc, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ _ (witnessEmbedding x m a), hcompress]
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  simp only [overlap, Matrix.sub_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, embedding_fixed, h, sub_smul, one_smul]
  abel

private theorem sum_histories_split (n : ℕ) (f : (Fin (n + 1) → Bool) → ℂ) :
    (∑ y, f y) = ∑ b : Bool, ∑ y : Fin n → Bool, f (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]

private def historyTotal (p : ℂ) (b : Bool) (n k : ℕ) : ℂ :=
  ∑ y : Fin n → Bool,
    if altMeasAgreements (b :: List.ofFn y) = k then historyWeight p b (List.ofFn y) else 0

private theorem historyTotal_zero_step (p : ℂ) (b : Bool) (n : ℕ) :
    historyTotal p b (n + 1) 0 = (1 - p) * historyTotal p (!b) n 0 := by
  unfold historyTotal
  rw [sum_histories_split, Fintype.sum_bool]
  cases b <;> simp [altMeasAgreements, historyWeight, mul_ite,
    Finset.mul_sum]

private theorem historyTotal_succ_step (p : ℂ) (b : Bool) (n k : ℕ) :
    historyTotal p b (n + 1) (k + 1) =
      p * historyTotal p b n k + (1 - p) * historyTotal p (!b) n (k + 1) := by
  unfold historyTotal
  rw [sum_histories_split, Fintype.sum_bool]
  have hc (t : ℕ) : 1 + t = k + 1 ↔ t = k := by omega
  cases b <;> simp [altMeasAgreements, historyWeight, mul_ite,
    Finset.mul_sum, hc, add_comm]

private theorem historyTotal_binomial (p : ℂ) (b : Bool) (n k : ℕ) :
    historyTotal p b n k = binomialWeight p n k := by
  induction n generalizing b k with
  | zero => cases k <;> simp [historyTotal, altMeasAgreements, historyWeight, binomialWeight]
  | succ n ih =>
    cases k with
    | zero => rw [historyTotal_zero_step, ih, binomial_step_zero]
    | succ k => rw [historyTotal_succ_step, ih, ih, binomial_step_succ]

private theorem history_binomial (p : ℂ) (n k : ℕ) :
    (∑ y ∈ Finset.univ.filter
        (fun y : Fin (n + 1) → Bool => altMeasAgreements (List.ofFn y) = k),
      historyWeight p true (List.ofFn y)) = binomialWeight p n k := by
  rw [Finset.sum_filter, sum_histories_split, Fintype.sum_bool]
  have h : (∑ y : Fin n → Bool,
      if altMeasAgreements (List.ofFn (Fin.cons false y)) = k then
        historyWeight p true (List.ofFn (Fin.cons false y)) else 0) =
        (1 - p) * historyTotal p false n k := by
    simp [historyTotal, historyWeight, mul_ite, Finset.mul_sum]
  have h' : (∑ y : Fin n → Bool,
      if altMeasAgreements (List.ofFn (Fin.cons true y)) = k then
        historyWeight p true (List.ofFn (Fin.cons true y)) else 0) =
        p * historyTotal p true n k := by
    simp [historyTotal, historyWeight, mul_ite, Finset.mul_sum]
  rw [h, h', historyTotal_binomial, historyTotal_binomial]
  ring

private theorem chain_smul (n : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (ys : List Bool) (c : ℂ) (v : Fin n → ℂ) :
    altMeasChain P D ys (c • v) = c • altMeasChain P D ys v := by
  induction ys generalizing P D v with
  | nil => rfl
  | cons b ys ih => cases b <;> simp [altMeasChain, Matrix.mulVec_smul, ih]

private theorem chain_sum (n d : ℕ) (P D : Matrix (Fin n) (Fin n) ℂ)
    (ys : List Bool) (v : Fin d → Fin n → ℂ) :
    altMeasChain P D ys (∑ j, v j) = ∑ j, altMeasChain P D ys (v j) := by
  induction ys generalizing P D v with
  | nil => rfl
  | cons b ys ih => cases b <;> simp [altMeasChain, Matrix.mulVec_sum, ih]

private theorem branch_expansion (x : List Bool) (m a : ℕ) (gs : List QGate)
    (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (w : Fin (2 ^ m) → ℂ) (ys : List Bool) :
    altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
      (initState x m a w) = ∑ j, (star (ψ j) ⬝ᵥ w) •
      altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
        (witnessEmbedding x m a *ᵥ ψ j) := by
  rw [initState, ← witnessEmbedding_mulVec]
  conv_lhs => arg 4; rw [orthonormal_expansion (2 ^ m) ψ hψ w]
  simp only [Matrix.mulVec_sum, chain_sum, Matrix.mulVec_smul, chain_smul]

private theorem spectral_eigenvector (n : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ)
    (ψ : Fin n → Fin n → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : Q = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (j : Fin n) : Q *ᵥ ψ j = (p j : ℂ) • ψ j := by
  classical
  rw [hQ]
  simp [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hψ]

private theorem branch_basis_inner (x : List Bool) (m a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (ys : List Bool) (i j : Fin (2 ^ m)) :
    star (altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
        (witnessEmbedding x m a *ᵥ ψ i)) ⬝ᵥ
      altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
        (witnessEmbedding x m a *ᵥ ψ j) =
      historyWeight (p j : ℂ) true ys * (if i = j then 1 else 0) := by
  obtain ⟨hP, hD, hPP, hDD⟩ := verifier_projectors x m a gs hgs
  have heig := embedding_overlap x m a gs (p j : ℂ) (ψ j)
    (spectral_eigenvector (2 ^ m) (acceptOp x m a gs) p ψ hψ hQ j)
  have h := branch_inner (2 ^ (x.length + m + a))
    (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) hP hD hPP hDD
    (p j : ℂ) (witnessEmbedding x m a *ᵥ ψ i) (witnessEmbedding x m a *ᵥ ψ j)
    true ys (embedding_fixed x m a (ψ i)) (embedding_fixed x m a (ψ j)) heig
  simpa only [embedding_inner, hψ] using h

private theorem branch_quadratic (x : List Bool) (m a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (ys : List Bool) (w : Fin (2 ^ m) → ℂ) :
    star (altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
        (initState x m a w)) ⬝ᵥ
      altMeasChain (altMeasProjAcc x m a gs) (altMeasProjAnc x m a) ys
        (initState x m a w) =
      ∑ j, (Complex.normSq (star w ⬝ᵥ ψ j) : ℂ) * historyWeight (p j : ℂ) true ys := by
  classical
  rw [branch_expansion x m a gs ψ hψ w ys]
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    branch_basis_inner x m a gs hgs p ψ hψ hQ ys, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  apply Finset.sum_congr rfl
  intro j _
  have hc : star (star (ψ j) ⬝ᵥ w) = star w ⬝ᵥ ψ j := by
    rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
  rw [← hc, Complex.normSq_eq_conj_mul_self]
  simp only [starRingEnd_apply, star_star]
  ring

private theorem branch_probability (x : List Bool) (m a : ℕ) (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (n : ℕ) (y : Fin n → Bool) (w : Fin (2 ^ m) → ℂ) :
    altMeasProb (altMeasProjAcc x m a gs) (altMeasProjAnc x m a)
      (initState x m a w) n y =
      ∑ j, Complex.normSq (star w ⬝ᵥ ψ j) * (historyWeight (p j : ℂ) true (List.ofFn y)).re := by
  have h := congrArg Complex.re (branch_quadratic x m a gs hgs p ψ hψ hQ (List.ofFn y) w)
  simpa [altMeasProb, sqNorm, dotProduct, Pi.star_apply, Complex.re_sum,
    Complex.mul_re] using h

private theorem distribution (x : List Bool) (m a N : ℕ) (gs : List QGate)
    (hN : 0 < N)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (w : Fin (2 ^ m) → ℂ) (k : ℕ) :
    (∑ y ∈ Finset.univ.filter
        (fun y : Fin (2 * N) → Bool => altMeasAgreements (List.ofFn y) = k),
      altMeasProb (altMeasProjAcc x m a gs) (altMeasProjAnc x m a)
        (initState x m a w) (2 * N) y) =
      ∑ j, Complex.normSq (star w ⬝ᵥ ψ j) *
        ((Nat.choose (2 * N - 1) k : ℝ) * (p j) ^ k * (1 - p j) ^ (2 * N - 1 - k)) := by
  classical
  have hL : 2 * N = (2 * N - 1) + 1 := by omega
  generalize 2 * N - 1 = t at hL ⊢
  rw [hL]
  simp_rw [branch_probability x m a gs hgs p ψ hψ hQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, ← Complex.re_sum, history_binomial]
  congr 1
  simp [binomialWeight, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.mul_re]


private theorem spectral_bounds (n : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ)
    (ψ : Fin n → Fin n → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : Q = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)))
    (hpos : Q.PosSemidef) (hneg : (1 - Q).PosSemidef) :
    ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := by
  intro j
  have heig := spectral_eigenvector n Q p ψ hψ hQ j
  have hlo : 0 ≤ p j := by
    simpa [heig, dotProduct_smul, hψ] using hpos.re_dotProduct_nonneg (ψ j)
  have hhi : 0 ≤ 1 - p j := by
    simpa [Matrix.sub_mulVec, heig, dotProduct_sub, dotProduct_smul, hψ]
      using hneg.re_dotProduct_nonneg (ψ j)
  exact ⟨hlo, by linarith⟩

/-- **Alternating projections estimate the acceptance probability of a fixed
witness.** For a fixed input `x`, witness-qubit count `m`, ancilla-qubit count
`a`, number `N > 0` of rounds and a well-formed verifier gate list `gs`, let
`Q = acceptOp x m a gs = ∑_j p_j |ψ_j⟩⟨ψ_j|` be a given spectral decomposition of
the acceptance operator, with real `p_j` and an orthonormal basis `ψ_j`. Such a
decomposition exists by the spectral theorem, as `Q` is positive semidefinite
(`acceptOp_posSemidef`). Then every `p_j` lies in `[0, 1]`, and for every unit
witness `w` and every `k` the probability that the `2N` alternating
`{Π, I - Π}` / `{Δ, I - Δ}` measurements starting from `|x⟩|w⟩|0^a⟩` yield
exactly `k` agreements between consecutive outcomes equals the mixture
`∑_j |⟨w | ψ_j⟩|^2 C(2N-1,k) p_j^k (1-p_j)^{2N-1-k}`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games",
Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068). -/
public theorem alternating_projections_acceptance_mixture
    (x : List Bool) (m a N : ℕ) (gs : List QGate)
    (hN : 0 < N)
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (p : Fin (2 ^ m) → ℝ) (ψ : Fin (2 ^ m) → Fin (2 ^ m) → ℂ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hQ : acceptOp x m a gs = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j))) :
    (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ w : Fin (2 ^ m) → ℂ, sqNorm w = 1 →
      ∀ k : ℕ, (∑ y ∈ Finset.univ.filter
          (fun y : Fin (2 * N) → Bool => altMeasAgreements (List.ofFn y) = k),
        altMeasProb (altMeasProjAcc x m a gs) (altMeasProjAnc x m a)
          (initState x m a w) (2 * N) y) =
        ∑ j, Complex.normSq (star w ⬝ᵥ ψ j) *
          ((Nat.choose (2 * N - 1) k : ℝ) * (p j) ^ k * (1 - p j) ^ (2 * N - 1 - k))
    := by
  refine ⟨spectral_bounds (2 ^ m) (acceptOp x m a gs) p ψ hψ hQ
    (acceptOp_posSemidef x m a gs) (one_sub_acceptOp_posSemidef hgs), ?_⟩
  intro w _hw k
  exact distribution x m a N gs hN hgs p ψ hψ hQ w k

end Cslib.Complexity.QMA.AlternatingProjectionsWanted
