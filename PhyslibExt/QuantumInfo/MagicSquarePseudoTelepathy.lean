/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Classical and entangled strategies for the magic square game

A classical team wins at most eight of the nine uniformly distributed question pairs on average;
two shared Bell pairs allow a team to win with certainty for every question pair.

## i. Overview

Alice gets a row and Bob a column of a three-by-three square, independently and uniformly.
The two answers are triples of bits. Alice's triple must have even parity, Bob's must have
odd parity, and the two reported intersection bits must agree. This is the convention with
**all three** columns odd. The signed Pauli square below has three commuting observables in
each line; their products are $+I$ in all rows and $-I$ in all columns.

A deterministic team that wins every cell would obtain conflicting signs for the product of the
whole table. Shared randomness cannot improve the resulting bound, and two answer tables that
disagree in just one cell attain it. In the quantum strategy the local answer effects project
onto simultaneous eigenspaces. On the maximally entangled state of local dimension four,
the common-cell eigenvalues force the Born mass of a mismatching pair of answers to vanish.

## ii. Key results

* `MagicSquareGame.classical_value` gives the attained classical success probability.
* `MagicSquareGame.pauli_relations` and `MagicSquareGame.local_measurement` verify the signed
  square, the local projectors, and their parity constraints.
* `MagicSquareGame.two_bell_pairs` identifies the resource and `MagicSquareGame.perfect_strategy`
  computes its normalized joint law and proves certainty for all nine question pairs.

## iii. Table of contents

* A. Uniform questions and the classical value
* B. Pauli square and simultaneous spectral projectors
* C. Correlations of the two Bell pairs

## iv. References

G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35 (2005),
no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3](https://arxiv.org/pdf/quant-ph/0407221v3), §5.1, p. 21 (rules),
§5.2, (5.1)–(5.5), p. 22 (two singlets and explicit basis changes), and §5.3, p. 23 (classical
value). BBT attribute the game to P. K. Aravind [45, 46], building on N. D. Mermin [47]
(as attributed, not read). A. Peres is also credited for the parity-square antecedent
(as attributed, not read). The signed Pauli realization on positive-phase Bell pairs is given
here; it is not the list of basis-change unitaries in (5.2)–(5.3).
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex
open scoped Matrix Kronecker ComplexOrder PauliMatrix

namespace MagicSquareGame

/-! ## A. Uniform questions and the classical value -/

/-- The three questions on each side. -/
private abbrev Q :=
  Fin 3

/-- Ordered answer bits for one row or column. -/
private abbrev Ans :=
  Bool × Bool × Bool

/-- Computational basis of a two-qubit local register. -/
private abbrev J :=
  Fin 2 × Fin 2

/-- Matrices on one local two-qubit register. -/
private abbrev Mat :=
  Matrix J J ℂ

/-- Lookup of an answer bit at its zero-based position. -/
private def bit (a : Ans) (i : Q) :=
  ![a.1, a.2.1, a.2.2] i

/-- Eigenvalue sign encoded by a bit. -/
private def sg (b : Bool) : ℂ :=
  if b then -1 else 1

/-- Product of the three signs in an answer. -/
private def parity (a : Ans) :=
  sg a.1 * sg a.2.1 * sg a.2.2

private lemma parprod (a : Ans) : ∏ i : Q, sg (bit a i) = parity a := by
  simp [Fin.prod_univ_three, bit, parity]

/-- **Winning a magic-square question.** For zero-based row $r$ and column $c$, Alice's bit
triple must have even parity, Bob's triple must have odd parity, and Alice's $c$th bit must
equal Bob's $r$th bit. The sign convention assigns $+1$ to zero and $-1$ to one.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.1, p. 21, and §5.3, p.
23](https://arxiv.org/pdf/quant-ph/0407221v3#page=21). -/
def winning (r c : Fin 3) (a b : Bool × Bool × Bool) : Prop :=
  let sign := fun u : Bool ↦ if u then (-1 : ℂ) else 1
  let prod := fun s : Bool × Bool × Bool ↦ sign s.1 * sign s.2.1 * sign s.2.2
  prod a = 1 ∧ prod b = -1 ∧ ![a.1, a.2.1, a.2.2] c = ![b.1, b.2.1, b.2.2] r

/-- Winning rule in terms of the answer signs. -/
private def wins (r c : Q) (a b : Ans) : Prop :=
  parity a = 1 ∧ parity b = -1 ∧ bit a c = bit b r

/-- A pair of deterministic response tables. -/
private abbrev Strat :=
  (Q → Ans) × (Q → Ans)

/-- Question pairs won by a deterministic strategy. -/
private def good (s : Strat) := by
  classical exact univ.filter fun p : Q × Q ↦ wins p.1 p.2 (s.1 p.1) (s.2 p.2)

/-- Winning fraction for a fixed pair of answer tables. -/
private def rate (s : Strat) : ℝ :=
  (good s).card / 9

/-- **Classical success with shared randomness.** Draw both deterministic answer tables from a
joint probability mass function. For each draw, count the winning question pairs and divide by
nine; the mean is the success probability when questions are uniform, independent of each other
and of the shared randomness. Illegal answers count as losses.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.1, p. 21, and §5.3, p.
23](https://arxiv.org/pdf/quant-ph/0407221v3#page=21).
This finite shared-randomness formulation is defined here. -/
def classicalSuccess
    (p : PMF ((Fin 3 → Bool × Bool × Bool) × (Fin 3 → Bool × Bool × Bool))) : ℝ := by
  classical
  exact ∑ s, (p s).toReal * ((univ.filter fun q : Fin 3 × Fin 3 ↦
    winning q.1 q.2 (s.1 q.1) (s.2 q.2)).card / 9 : ℝ)

/-- Shared-randomness average of the winning fraction. -/
private def classRate (p : PMF Strat) : ℝ :=
  ∑ s, (p s).toReal * rate s

private lemma bad (s : Strat) : ∃ r c, ¬wins r c (s.1 r) (s.2 c) := by
  by_contra! h
  have ha : ∏ r : Q, ∏ c : Q, sg (bit (s.1 r) c) = 1 := by
    simp_rw [parprod, fun r ↦ (h r 0).1]; simp
  have hb : ∏ c : Q, ∏ r : Q, sg (bit (s.2 c) r) = -1 := by
    simp_rw [parprod, fun c ↦ (h 0 c).2.1]; norm_num [Fin.prod_univ_three]
  have he (r c : Q) : bit (s.1 r) c = bit (s.2 c) r := (h r c).2.2
  rw [Finset.prod_comm] at ha; simp_rw [he] at ha; rw [hb] at ha; norm_num at ha

private lemma det_bd (s : Strat) : rate s ≤ 8 / 9 := by
  obtain ⟨r, c, h⟩ := bad s
  have hs : good s ⊂ univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _, by
        intro he; have hm : (r, c) ∈ good s := he ▸ mem_univ _
        exact h (by simpa [good] using hm)⟩
  have h9 := Finset.card_lt_card hs
  have hk : (good s).card ≤ 8 := by simpa [Q, Fintype.card_prod] using Nat.le_of_lt_succ h9
  unfold rate; gcongr; exact_mod_cast hk

/-- Even-row and odd-column answer tables attaining eight successes. -/
private def sa : Strat :=
  (fun r ↦ if r = 0 then (true, true, false) else (false, false, false), fun c ↦
    if c = 2 then (false, false, true) else (true, false, false))

-- The two tables agree except in the bottom-right cell.
private lemma win8 : rate sa = 8 / 9 := by
  have he : good sa = univ.erase (2, 2) := by
    ext ⟨r, c⟩
    simp only [good, mem_filter, mem_univ, true_and, mem_erase, and_true]
    fin_cases r <;> fin_cases c <;> norm_num [wins, sa, bit, parity, sg]
  unfold rate; rw [he]; norm_num [Finset.card_erase_of_mem, Fintype.card_prod, Q]

private lemma classmax : IsGreatest (Set.range classRate) (8 / 9) := by
  constructor
  · refine ⟨PMF.pure sa, ?_⟩
    simp only [classRate, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact win8
  · rintro _ ⟨p, rfl⟩; unfold classRate
    have h :=
      sum_le_sum (s := univ)
        (fun s _ ↦
          mul_le_mul_of_nonneg_left (det_bd s)
            (show 0 ≤ (p s).toReal from ENNReal.toReal_nonneg))
    refine h.trans_eq ?_
    rw [← sum_mul, ← ENNReal.toReal_sum (fun s _ ↦ p.apply_ne_top s), ←
      tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one, one_mul]

/-- **Sharp classical value.** In the three-by-three game with even rows, odd columns, and
agreement at the shared cell, the greatest win probability under independent uniform questions
is $8/9$. The strategies include arbitrary shared-randomness mixtures; a deterministic strategy
already attains this probability.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.1, p. 21, and §5.3, p.
23](https://arxiv.org/pdf/quant-ph/0407221v3#page=21). -/
theorem classical_value : IsGreatest (Set.range classicalSuccess) (8/9) := classmax

/-! ## B. Pauli square and simultaneous spectral projectors -/

/-- **Signed two-qubit Pauli square.** Each of the three rows multiplies to $+I$, and each of
the three columns to $-I$. The first two entries in the first row carry minus signs so the
sign rule is the same in all three columns. $X,Y,Z$ denote Pauli observables.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
The signed table for the positive-phase Bell resource is defined here. -/
def pauliSquare : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  !![-(σ1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)), -(1 ⊗ₖ σ1), σ1 ⊗ₖ σ1;
    1 ⊗ₖ σ3, σ3 ⊗ₖ 1, σ3 ⊗ₖ σ3;
    σ1 ⊗ₖ σ3, σ3 ⊗ₖ σ1, σ2 ⊗ₖ σ2]

/-- An observable in the chosen row or column. -/
private def line (b : Bool) (r i : Q) :=
  if b then pauliSquare i r else pauliSquare r i

private lemma ops (b : Bool) (r i : Q) :
    (line b r i).IsHermitian ∧ line b r i * line b r i = 1 := by
  cases b <;> fin_cases r <;> fin_cases i <;>
    simp [line, pauliSquare, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      PauliMatrix.pauliMatrix_selfAdjoint, ← Matrix.mul_kronecker_mul]

private lemma comm0 (b : Bool) (r : Q) : Commute (line b r 0) (line b r 1) := by
  change _ * _ = _ * _
  ext ⟨i, j⟩ ⟨k, l⟩
  cases b <;> fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [line, pauliSquare, ← Matrix.mul_kronecker_mul, PauliMatrix.pauliMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fintype.sum_prod_type]

private lemma product0 (b : Bool) (r : Q) :
    line b r 0 * line b r 1 * line b r 2 = sg b • (1 : Mat) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  cases b <;> fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      fin_cases l <;>
    norm_num [line, pauliSquare, sg, ← Matrix.mul_kronecker_mul, PauliMatrix.pauliMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fintype.sum_prod_type]

/-- One sign projector for a dichotomic observable. -/
private def piece (A : Mat) (u : Bool) : Mat :=
  (1 / 2 : ℂ) • (1 + sg u • A)

private lemma pcComm {A B : Mat} (h : Commute A B) (b : Bool) : Commute (piece A b) B :=
  (Commute.add_left (Commute.one_left _) (h.smul_left _)).smul_left _

private lemma pcPair {A B : Mat} (h : Commute A B) (a b : Bool) :
    Commute (piece A a) (piece B b) :=
  (pcComm (pcComm h a).symm b).symm

private lemma pcHerm {A : Mat} (h : Aᴴ = A) (u : Bool) : (piece A u)ᴴ = piece A u := by
  cases u <;> simp [piece, sg, h, Matrix.conjTranspose_smul]

private lemma pcEigen {A : Mat} (h : A * A = 1) (u : Bool) :
    piece A u * A = sg u • piece A u := by
  cases u <;> simp [piece, sg, add_mul, h, smul_add] <;> module

private lemma pcSame {A : Mat} (h : A * A = 1) (u : Bool) :
    piece A u * piece A u = piece A u := by
  conv_lhs => rhs; unfold piece
  rw [Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, pcEigen h, smul_smul]
  cases u <;> simp [sg] <;> module

private lemma pcSum (A : Mat) : (∑ u : Bool, piece A u) = 1 := by
  simp [piece, sg, smul_add]; module

private lemma commAll (b : Bool) (r i j : Q) : Commute (line b r i) (line b r j) := by
  let L := line b r; have h := comm0 b r; have he := product0 b r
  have hr : L 2 = sg b • (L 1 * L 0) := by
    calc
      _ = (L 1 * L 0) * (L 0 * L 1 * L 2) := by
        rw [show (L 1 * L 0) * (L 0 * L 1 * L 2) = L 1 * (L 0 * L 0) * L 1 * L 2 by
            simp [Matrix.mul_assoc],
          (ops b r 0).2, mul_one, (ops b r 1).2, one_mul]
      _ = _ := by rw [he, Matrix.mul_smul, mul_one]
  change Commute (L i) (L j); have hc : Commute (L 0) (L 1) := h
  have ha : Commute (L 0) (L 2) := by
    rw [hr]
    exact (hc.mul_right (Commute.refl _)).smul_right _
  have hb : Commute (L 1) (L 2) := by
    rw [hr]
    exact ((Commute.refl _).mul_right hc.symm).smul_right _
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact hc
  · exact ha
  · exact hc.symm
  · exact Commute.refl _
  · exact hb
  · exact ha.symm
  · exact hb.symm
  · exact Commute.refl _

/-- **Joint eigenspace for a local answer.** Select row $q$ (`false`) or column $q$ (`true`)
of the signed Pauli square, with successive observables $M_0,M_1,M_2$. For answer bits $s_j$,
form the product of their three commuting projectors $(I+(-1)^{s_j}M_j)/2$. Bob measures the
transpose of the column projector when the shared Bell pairs have positive phases.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
This simultaneous-eigenspace realization is defined here. -/
def lineProjector (column : Bool) (q : Fin 3) (s : Bool × Bool × Bool) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let f := fun (i : Fin 3) (v : Bool) ↦ (1/2 : ℂ) •
    (1 + (if v then (-1 : ℂ) else 1) • (if column then pauliSquare i q else pauliSquare q i))
  f 0 s.1 * f 1 s.2.1 * f 2 s.2.2

/-- Product of the three sign projectors along one line. -/
private def P (b : Bool) (r : Q) (s : Ans) : Mat :=
  piece (line b r 0) s.1 * piece (line b r 1) s.2.1 * piece (line b r 2) s.2.2

private lemma projector_form (b : Bool) (r : Q) (s : Ans) : lineProjector b r s = P b r s := rfl

/-- **Commuting observables and their signed products.** Within any row or column of this
square the three matrices are pairwise commuting Hermitian involutions. The product of all
three is the identity for a row and minus the identity for a column.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
These identities for the displayed table are proved here. -/
lemma pauli_relations (column : Bool) (q : Fin 3) :
    let L := fun i ↦ if column then pauliSquare i q else pauliSquare q i
    (∀ i, (L i).IsHermitian ∧ L i * L i = 1) ∧ (∀ i j, Commute (L i) (L j)) ∧
      L 0 * L 1 * L 2 = (if column then (-1 : ℂ) else 1) • 1 :=
  ⟨ops column q, commAll column q, product0 column q⟩

private lemma ptotal (b : Bool) (r : Q) : (∑ s : Ans, P b r s) = 1 := by
  simp only [Ans, Fintype.sum_prod_type, P, ← Matrix.mul_sum, pcSum, mul_one]

private lemma pHerm (b : Bool) (r : Q) (s : Ans) : (P b r s)ᴴ = P b r s := by
  unfold P
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp_rw [pcHerm (ops b r _).1.eq]
  rw [(pcPair (commAll b r 1 0) s.2.1 s.1).eq,
    ((pcPair (commAll b r 2 0) s.2.2 s.1).mul_right
        (pcPair (commAll b r 2 1) s.2.2 s.2.1)).eq]

private lemma pId (b : Bool) (r : Q) (s : Ans) : P b r s * P b r s = P b r s := by
  let U := fun i : Q ↦ piece (line b r i) (bit s i)
  have hc (i j : Q) : Commute (U i) (U j) := pcPair (commAll b r i j) ..
  have hi (i : Q) : U i * U i = U i := pcSame (ops b r i).2 _
  change (U 0 * U 1 * U 2) * (U 0 * U 1 * U 2) = U 0 * U 1 * U 2
  rw [← sq, ((hc 0 2).mul_left (hc 1 2)).mul_pow, hc 0 1 |>.mul_pow]; simp only [sq, hi]

private lemma ppos (b : Bool) (r : Q) (s : Ans) : (P b r s).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (P b r s); rwa [pHerm, pId] at h

private lemma pEig (b : Bool) (r i : Q) (s : Ans) :
    P b r s * line b r i = sg (bit s i) • P b r s := by
  let U := fun k : Q ↦ piece (line b r k) (bit s k); let M := line b r
  have h (k : Q) : Commute (U k) (M i) := pcComm (commAll b r k i) _
  have e (k : Q) : U k * M k = sg (bit s k) • U k := pcEigen (ops b r k).2 _
  change U 0 * U 1 * U 2 * M i = _ • (U 0 * U 1 * U 2)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  · rw [mul_assoc _ (U 2), (h 2).eq, ← mul_assoc, mul_assoc _ (U 1), (h 1).eq, ← mul_assoc,
      e 0]
    simp
  · rw [mul_assoc _ (U 2), (h 2).eq, ← mul_assoc, mul_assoc _ (U 1), e 1]; simp
  · rw [mul_assoc _ (U 2), e 2, Matrix.mul_smul]

private lemma pOdd (b : Bool) (r : Q) (s : Ans) (h : parity s ≠ sg b) : P b r s = 0 := by
  let A := P b r s; let M := line b r
  have he : A * (M 0 * M 1 * M 2) = parity s • A := by
    rw [← mul_assoc, ← mul_assoc, pEig, Matrix.smul_mul, pEig, Matrix.smul_mul,
      Matrix.smul_mul, pEig]
    simp [A, bit, parity, smul_smul, mul_assoc]
  rw [product0, Matrix.mul_smul, mul_one] at he
  have hz : (sg b - parity s) • A = 0 := by rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.symm)

private lemma leftEig (b : Bool) (r i : Q) (s : Ans) :
    line b r i * P b r s = sg (bit s i) • P b r s := by
  have h := congrArg Matrix.conjTranspose (pEig b r i s)
  rw [Matrix.conjTranspose_mul, pHerm, (ops b r i).1.eq, Matrix.conjTranspose_smul,
    pHerm] at h
  cases hb : bit s i <;> simpa [sg, hb] using h

private lemma clash {A B M : Mat} {s t : Bool} (hs : s ≠ t) (ha : A * M = sg s • A)
    (hb : M * B = sg t • B) : A * B = 0 := by
  have h : (sg s - sg t) • (A * B) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← ha, mul_assoc, hb, Matrix.mul_smul, sub_self]
  apply (smul_eq_zero.mp h).resolve_left; cases s <;> cases t <;> norm_num [sg] at *

private lemma orth (b : Bool) (r : Q) (s t : Ans) (h : s ≠ t) : P b r s * P b r t = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Q, bit s i ≠ bit t i := by
    by_contra! hh; apply h
    exact Prod.ext (hh 0) (Prod.ext (hh 1) (hh 2))
  exact clash hi (pEig b r i s) (leftEig b r i t)

/-! ## C. Correlations of the two Bell pairs -/

/-- **Joint Born mass in the magic-square experiment.** Alice projects onto the eigenspace of
her row answer and Bob onto the transpose of the eigenspace of his column answer. With their
qubits grouped by party, take the squared norm of the resulting unnormalized vector on the
dimension-four maximally entangled state. No outcomes are discarded.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
The joint mass for these Pauli measurements is defined here. -/
def outcomeMass (r c : Fin 3) (s t : Bool × Bool × Bool) : ℝ :=
  ∑ k, Complex.normSq (((lineProjector false r s ⊗ₖ (lineProjector true c t)ᵀ) *ᵥ
    (Ket.MES (Fin 2 × Fin 2)).vec) k)

/-- Squared norm used in the matrix calculation of the joint mass. -/
private def born (r c : Q) (s t : Ans) :=
  ∑ k : J × J, Complex.normSq (((P false r s ⊗ₖ (P true c t)ᵀ) *ᵥ (Ket.MES J).vec) k)

private lemma mes_entry (A B : Mat) (k : J × J) :
    ((A ⊗ₖ Bᵀ) *ᵥ (Ket.MES J).vec) k = (A * B) k.1 k.2 / 2 := by
  simp only [Ket.MES, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.mul_apply]
  norm_num [J, Fintype.card_prod, Finset.sum_ite_eq', mul_ite, mul_zero, mul_comm,
    div_eq_mul_inv, mul_assoc, Finset.sum_mul]
  ring

private lemma normform (r c : Q) (s t : Ans) :
    born r c s t =
      (∑ k : J × J, Complex.normSq ((P false r s * P true c t) k.1 k.2)) / 4 :=
  by unfold born; simp_rw [mes_entry]; norm_num [map_div₀, ← Finset.sum_div]

private lemma hs (A : Mat) :
    (∑ k : J × J, Complex.normSq (A k.1 k.2)) = (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Complex.re_sum]
  rw [sum_comm]; simp [← Complex.normSq_eq_conj_mul_self]; abel

private lemma born_trace (r c : Q) (s t : Ans) :
    born r c s t = (P false r s * P true c t).trace.re / 4 := by
  rw [normform, hs, Matrix.conjTranspose_mul, pHerm, pHerm]; let A := P false r s
  let B := P true c t
  change (B * A * (A * B)).trace.re / 4 = (A * B).trace.re / 4
  rw [show B * A * (A * B) = (B * (A * A)) * B by simp [Matrix.mul_assoc], pId,
    Matrix.trace_mul_cycle]
  change ((B * B) * A).trace.re / 4 = (A * B).trace.re / 4; rw [pId, Matrix.trace_mul_comm]

private lemma mass_one (r c : Q) : ∑ s : Ans, ∑ t : Ans, born r c s t = 1 := by
  simp_rw [born_trace]
  simp only [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    ptotal, Matrix.mul_one]
  norm_num [J, Fintype.card_prod]

-- Only the two factors associated with the common cell need matching eigensigns.
private lemma lose (r c : Q) (s t : Ans) (h : ¬wins r c s t) : born r c s t = 0 := by
  rw [normform]; by_cases h1 : parity s = 1
  · by_cases h2 : parity t = -1
    · have hn : bit s c ≠ bit t r := fun hh ↦ h ⟨h1, h2, hh⟩
      have he : P false r s * P true c t = 0 :=
        clash hn (pEig false r c s) (leftEig true c r t)
      simp [he]
    · have hh := pOdd true c t (by simpa [sg] using h2); simp [hh]
  · have hh := pOdd false r s (by simpa [sg] using h1); simp [hh]

open scoped Classical in
private lemma sure (r c : Q) :
    ∑ s : Ans, ∑ t : Ans, (if wins r c s t then born r c s t else 0) = 1 := by
  classical
  have eq (s t : Ans) : (if wins r c s t then born r c s t else 0) = born r c s t := by
    by_cases h : wins r c s t
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, lose r c s t h]
  calc
    _ = ∑ s : Ans, ∑ t : Ans, born r c s t := by
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro t _; exact eq s t
    _ = 1 := mass_one r c

/-- **Simultaneous row and column measurements.** For a row (`false`) or column (`true`),
select one of the three lines. Alice uses the row projectors; Bob uses the transposes of the
column projectors. In either case these are positive, pairwise orthogonal idempotents summing
to the identity. A triple with the wrong parity has zero effect: even parity is required for
a row and odd parity for every column. The bit `true` denotes eigenvalue $-1$.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
This projective realization is proved here. -/
lemma local_measurement (column : Bool) (q : Fin 3) :
    let E := fun s ↦ if column then (lineProjector true q s)ᵀ else lineProjector false q s
    (∑ s, E s) = 1 ∧ (∀ s, (E s).PosSemidef ∧ E s * E s = E s) ∧
    (∀ s t, s ≠ t → E s * E t = 0) ∧
    ∀ s : Bool × Bool × Bool, (s.1.xor (s.2.1.xor s.2.2)) ≠ column → E s = 0 := by
  have illegal (b : Bool) (s : Ans) (h : (s.1.xor (s.2.1.xor s.2.2)) ≠ b) : P b q s = 0 := by
    apply pOdd; rcases s with ⟨u,v,w⟩; cases b <;> cases u <;> cases v <;> cases w <;>
      norm_num [parity,sg] at *
  have projector_form_sum (q : Q) : (∑ s, lineProjector true q s) = 1 := ptotal true q
  cases column
  · dsimp only; exact ⟨ptotal false q, fun s ↦ ⟨ppos _ _ _, pId _ _ _⟩, orth _ _, illegal _⟩
  · simp only [ite_true]
    refine ⟨?_, fun s ↦ ⟨(ppos true q s).transpose, ?_⟩, ?_, ?_⟩
    · rw [← Matrix.transpose_sum, projector_form_sum, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, projector_form, pId]
    · intro s t h; rw [← Matrix.transpose_mul, projector_form, projector_form, orth _ _ _ _ h.symm]
      rfl
    · intro s h; rw [projector_form, illegal true s h]; rfl

/-- **Two Bell pairs in party order.** Group Alice's two qubits together, and likewise Bob's.
The amplitude on local labels $i=(i_1,i_2)$ and $j=(j_1,j_2)$ is the product of the two
$\Phi^+$ amplitudes. Thus the four-dimensional maximally entangled state used here requires
two EPR pairs, rather than four pairs or one qubit per party.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
This regrouping of the positive-phase Bell pairs is proved here. -/
lemma two_bell_pairs (i j : Fin 2 × Fin 2) :
    (Ket.MES (Fin 2 × Fin 2)) (i,j) =
      (Ket.MES (Fin 2)) (i.1,j.1) * (Ket.MES (Fin 2)) (i.2,j.2) := by
  rcases i with ⟨i,k⟩; rcases j with ⟨j,l⟩
  by_cases h : i = j <;> by_cases h' : k = l <;>
    norm_num [Ket.apply, Ket.MES, Fintype.card_prod, h, h', Prod.ext_iff, one_div, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt, show Real.sqrt 4 = 2 by norm_num]

open scoped Classical in
/-- **Perfect two-EPR-pair strategy.** Fix any requested row $r$ and column $c$. For answers
$s,t$, write $P_s,Q_t$ for their simultaneous row and column projectors before Bob's transpose.
The Born mass of $(s,t)$ is $\|P_sQ_t\|_{\rm HS}^2/4$. These masses are nonnegative and sum
to one. Every answer pair violating a parity or disagreeing on the shared cell has mass zero;
the winning answers have total probability one for each of the nine questions.

Source: G. Brassard, A. Broadbent and A. Tapp, *Quantum Pseudo-Telepathy*, Found. Phys. 35
(2005), no. 11, 1877–1907, [DOI](https://doi.org/10.1007/s10701-005-7353-4), read in
[arXiv:quant-ph/0407221v3, §5.2, (5.1)–(5.5), p.
22](https://arxiv.org/pdf/quant-ph/0407221v3#page=22).
BBT use two singlets and explicit basis changes.
The perfect quantum strategy is BBT's result; the Pauli realization and the
Hilbert–Schmidt mass formula are proved here. -/
theorem perfect_strategy (r c : Fin 3) :
    (∀ s t, 0 ≤ outcomeMass r c s t ∧ outcomeMass r c s t =
      (∑ k : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), Complex.normSq
        ((lineProjector false r s * lineProjector true c t) k.1 k.2)) / 4) ∧
    (∑ s, ∑ t, outcomeMass r c s t) = 1 ∧
    (∀ s t, ¬winning r c s t → outcomeMass r c s t = 0) ∧
    (∑ s, ∑ t, if winning r c s t then outcomeMass r c s t else 0) = 1 := by
  refine ⟨fun s t ↦ ⟨?_, normform r c s t⟩, mass_one r c, lose r c, sure r c⟩
  exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

end MagicSquareGame
