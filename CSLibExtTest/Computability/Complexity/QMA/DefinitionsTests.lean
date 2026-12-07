/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExtTest.Computability.Complexity.QMA.AcceptanceOperatorTests
public import CSLibExtTest.Computability.Complexity.QMA.ThresholdOperatorTests
public import MathlibExt.Computability.TuringMachine.Program

/-!
# Tests: QMA and 2-local Hamiltonian definitions
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace CslibTest.Complexity.Classes.QMA

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory

#print axioms qmaPromise_iff_qmaPromiseWith
#print axioms QMAPromiseWith.mono
#print axioms QMAPromiseWith.disjoint
#print axioms QMAPromise.disjoint
#print axioms sqNorm_initState
#print axioms acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec
#print axioms embedTerm_eq_gateMatrix
#print axioms disjoint_localHamYes_localHamNo

-- P3: copy the constant-output machine of CSLibExtTest/Complexity/KeyTheorems/MASubsetAM.lean
-- L21-55 (`constantMachine`, `constant_run`, `isPolyTime_constant`) as private `nilGatesMachine`,
-- `nilGatesMachine_run`, with `.halt` in place of `.push () (fun _ => b) .halt`; the output is
-- `bitEncode ([] : List QGate) = []`.
private def nilGatesMachine : Turing.FinTM2 where
  K := Unit
  Γ _ := Bool
  k₀ := ()
  k₁ := ()
  Λ := Unit
  σ := Bool
  main := ()
  initialState := false
  m _ := .pop () (fun _ a => a.isSome) <|
    .branch id (.goto fun _ => ()) .halt

private theorem nilGatesMachine_run (bs : List Bool) (v : Bool) :
    MetaMathlibExt.TM2Program.Run nilGatesMachine.m (bs.length + 1)
      ⟨some (), v, fun _ => bs⟩ ⟨none, false, fun _ => []⟩ := by
  induction bs generalizing v with
  | nil => exact MetaMathlibExt.TM2Program.Run.single rfl
  | cons a bs ih =>
    exact (ih true).head (c := ⟨some (), v, fun _ => a :: bs⟩) rfl

private theorem isPolyTime_nilGates : IsPolyTime (fun _ : List Bool => ([] : List QGate)) := by
  refine ⟨{
    tm := nilGatesMachine
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun input => ⟨⟨(MetaMathlibExt.BitstringEncoding.bitEncode input).length + 1,
      ?_⟩, ?_⟩ }⟩
  · change MetaMathlibExt.TM2Program.Run nilGatesMachine.m _
      (Turing.initList nilGatesMachine
        ((MetaMathlibExt.BitstringEncoding.bitEncode input).map id))
      (Turing.haltList nilGatesMachine
        ((MetaMathlibExt.BitstringEncoding.bitEncode ([] : List QGate)).map id))
    erw [List.map_id, List.map_id]
    exact nilGatesMachine_run (MetaMathlibExt.BitstringEncoding.bitEncode input) false
  · change (MetaMathlibExt.BitstringEncoding.bitEncode input).length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval
        (MetaMathlibExt.BitstringEncoding.bitEncode input).length
    simp

#print axioms isPolyTime_nilGates

/-- D2. The rfl adapter: with `initState`'s body, the witness-embedding identity is already the
statement for `initState`. -/
theorem witnessEmbedding_mulVec_initState (x : List Bool) (m a : ℕ) (ψ : Fin (2 ^ m) → ℂ) :
    witnessEmbedding x m a *ᵥ ψ = initState x m a ψ :=
  witnessEmbedding_mulVec x m a ψ

#print axioms witnessEmbedding_mulVec_initState

/-- D3. With no witness qubits and the one-entry witness `1`, the QMA initial state is the BQP
initial state (input on the low qubits, ancillas above). -/
theorem initState_zero_zeroState_eq_bqpInitState (x : List Bool) (a : ℕ) :
    initState x 0 a (zeroState 0) = bqpInitState x a := by
  rw [initState, tensorProd_zeroState_zero]
  rfl

#print axioms initState_zero_zeroState_eq_bqpInitState

/-- Q1. Inputs starting with `true` versus `false`: the empty verifier with no witness or ancilla
qubits accepts the first with probability `1` and the second with probability `0`. -/
theorem qmaPromiseWith_firstBit_one_zero :
    QMAPromiseWith (fun _ => 1) (fun _ => 0)
      {x | x.head? = some true} {x | x.head? = some false} := by
  refine ⟨0, 0, 0, fun _ => [], isPolyTime_nilGates, fun x => by simp,
    fun x g hg => by simp at hg, ?_, ?_⟩
  · intro x hx
    rw [Polynomial.eval_zero]
    cases x with
    | nil => simp at hx
    | cons b xs =>
      simp at hx
      subst hx
      refine ⟨zeroState 0, sqNorm_zeroState 0, ?_⟩
      show (1:ℝ) ≤ acceptProb (applyCircuit ((true :: xs).length + 0 + 0) []
        (initState (true :: xs) 0 0 (zeroState 0)))
      have hgs : ∀ g ∈ ([] : List QGate),
          QGateWellFormed ((true :: xs).length + 0 + 0) g := by simp
      unfold initState
      rw [acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs,
        acceptOp_cons_nil, ite_eq_left rfl, Matrix.one_mulVec,
        ← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
  · intro x hx
    rw [Polynomial.eval_zero]
    intro ψ hψ
    cases x with
    | nil => simp at hx
    | cons b xs =>
      simp at hx
      subst hx
      show acceptProb (applyCircuit ((false :: xs).length + 0 + 0) []
        (initState (false :: xs) 0 0 ψ)) ≤ (0:ℝ)
      have hgs : ∀ g ∈ ([] : List QGate),
          QGateWellFormed ((false :: xs).length + 0 + 0) g := by simp
      unfold initState
      rw [acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs,
        acceptOp_cons_nil, ite_eq_right (by decide), Matrix.zero_mulVec,
        dotProduct_zero]
      simp

#print axioms qmaPromiseWith_firstBit_one_zero

/-- Q2. The same promise problem is in QMA (through `qmaPromise_iff_qmaPromiseWith` and
`QMAPromiseWith.mono`). -/
theorem qmaPromise_firstBit :
    QMAPromise {x | x.head? = some true} {x | x.head? = some false} :=
  qmaPromise_iff_qmaPromiseWith.mpr
    (qmaPromiseWith_firstBit_one_zero.mono subset_rfl subset_rfl
      (fun _ _ => by norm_num) (fun _ _ => by norm_num))

#print axioms qmaPromise_firstBit

/-- Q3. Without a gap the promise sets may overlap: the gap hypothesis of
`QMAPromiseWith.disjoint` is needed. -/
theorem qmaPromiseWith_zero_one_overlap :
    QMAPromiseWith (fun _ => 0) (fun _ => 1) {[true]} {[true]} ∧
      ¬ Disjoint ({[true]} : Set (List Bool)) {[true]} := by
  refine ⟨⟨0, 0, 0, fun _ => [], isPolyTime_nilGates, fun x => by simp,
    fun x g hg => by simp at hg, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_zero]
    simp at hx
    subst hx
    refine ⟨zeroState 0, sqNorm_zeroState 0, ?_⟩
    show (0:ℝ) ≤ acceptProb (applyCircuit ([true].length + 0 + 0) []
      (initState [true] 0 0 (zeroState 0)))
    exact acceptProb_nonneg _
  · intro x hx
    rw [Polynomial.eval_zero]
    intro ψ hψ
    simp at hx
    subst hx
    show acceptProb (applyCircuit ([true].length + 0 + 0) []
      (initState [true] 0 0 ψ)) ≤ (1:ℝ)
    have hcirc : applyCircuit ([true].length + 0 + 0) []
        (initState [true] 0 0 ψ) = initState [true] 0 0 ψ := rfl
    have h1 : sqNorm (applyCircuit ([true].length + 0 + 0) []
        (initState [true] 0 0 ψ)) = 1 := by
      rw [hcirc, sqNorm_initState, hψ]
    exact acceptProb_le_one h1
  · intro hcon
    exact (Set.disjoint_singleton.mp hcon) rfl

#print axioms qmaPromiseWith_zero_one_overlap

/-- P1. Thresholds `1` at the yes-instance `[true]` and `0` at the no-instance `[false]` hold;
their values `2` and `-1` elsewhere are never consulted. -/
theorem qmaPromiseWith_pointwise_thresholds :
    QMAPromiseWith (fun x => if x = [true] then 1 else 2)
      (fun x => if x = [false] then 0 else -1) {[true]} {[false]} := by
  refine ⟨0, 0, 0, fun _ => [], isPolyTime_nilGates, fun x => by simp,
    fun x g hg => by simp at hg, ?_, ?_⟩
  · intro x hx
    rw [Polynomial.eval_zero]
    simp at hx
    subst hx
    refine ⟨zeroState 0, sqNorm_zeroState 0, ?_⟩
    have hth : (if [true] = [true] then (1:ℝ) else 2) = 1 :=
      ite_eq_left rfl
    show (if [true] = [true] then (1:ℝ) else 2) ≤ acceptProb
      (applyCircuit ([true].length + 0 + 0) []
        (initState [true] 0 0 (zeroState 0)))
    rw [hth]
    have hgs : ∀ g ∈ ([] : List QGate),
        QGateWellFormed ([true].length + 0 + 0) g := by simp
    unfold initState
    rw [acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs,
      acceptOp_cons_nil, ite_eq_left rfl, Matrix.one_mulVec,
      ← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
  · intro x hx
    rw [Polynomial.eval_zero]
    intro ψ hψ
    simp at hx
    subst hx
    have hth : (if [false] = [false] then (0:ℝ) else -1) = 0 :=
      ite_eq_left rfl
    show acceptProb (applyCircuit ([false].length + 0 + 0) []
      (initState [false] 0 0 ψ)) ≤
      (if [false] = [false] then (0:ℝ) else -1)
    rw [hth]
    have hgs : ∀ g ∈ ([] : List QGate),
        QGateWellFormed ([false].length + 0 + 0) g := by simp
    unfold initState
    rw [acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs,
      acceptOp_cons_nil, ite_eq_right (by decide), Matrix.zero_mulVec,
      dotProduct_zero]
    simp

#print axioms qmaPromiseWith_pointwise_thresholds

/-- N1. Changing only the completeness threshold at `[true]` to `2` fails for every verifier:
unit witnesses are accepted with probability at most `1`. -/
theorem not_qmaPromiseWith_completeness_two :
    ¬ QMAPromiseWith (fun _ => 2) (fun x => if x = [false] then 0 else -1)
      {[true]} {[false]} := by
  rintro ⟨m, a, q, gates, -, -, hwf, hyes, -⟩
  obtain ⟨ψ, hψ, h⟩ := hyes [true] rfl
  simp only at h
  have h1 : sqNorm (applyCircuit ([true].length + m.eval [true].length +
      a.eval [true].length) (gates [true])
      (initState [true] (m.eval [true].length) (a.eval [true].length) ψ)) = 1 := by
    rw [sqNorm_applyCircuit (hwf [true]), sqNorm_initState, hψ]
  have hle := acceptProb_le_one h1
  linarith

#print axioms not_qmaPromiseWith_completeness_two

/-- N2. Changing only the soundness threshold at `[false]` to `-1` fails for every verifier:
acceptance probabilities are nonnegative. -/
theorem not_qmaPromiseWith_soundness_neg_one :
    ¬ QMAPromiseWith (fun x => if x = [true] then 1 else 2) (fun _ => -1)
      {[true]} {[false]} := by
  rintro ⟨m, a, q, gates, -, -, -, -, hno⟩
  have h := hno [false] rfl (zeroState _) (sqNorm_zeroState _)
  simp only at h
  have hnn : 0 ≤ acceptProb (applyCircuit ([false].length + m.eval [false].length +
      a.eval [false].length) (gates [false])
      (initState [false] (m.eval [false].length) (a.eval [false].length)
        (zeroState (m.eval [false].length)))) :=
    acceptProb_nonneg _
  linarith

#print axioms not_qmaPromiseWith_soundness_neg_one

/-- R1. A many-one reduction of total problems is a promise reduction, yes to yes and no to no. -/
theorem promiseReduces_of_polyManyOneRed {L₁ L₂ : List Bool → Bool}
    (h : Cslib.Complexity.PolyManyOneRed L₁ L₂) :
    PromiseReduces {x | L₁ x = true} {x | L₁ x = false}
      {x | L₂ x = true} {x | L₂ x = false} := by
  obtain ⟨f, hf, hL⟩ := h
  exact ⟨f, hf, fun x hx => (hL x).symm.trans hx, fun x hx => (hL x).symm.trans hx⟩

#print axioms promiseReduces_of_polyManyOneRed

/-- L0. The Hamiltonian of two terms is the sum of their embeddings. -/
theorem hamiltonian_pair (n : ℕ) (t₁ t₂ : LocalTerm) :
    hamiltonian n [t₁, t₂] = embedTerm n t₁ + embedTerm n t₂ := by
  simp [hamiltonian]

#print axioms hamiltonian_pair

/-- L1. The empty term list with `a = 0`, `b = 1` is a yes-instance on every number of qubits. -/
theorem bitEncode_noTerms_mem_localHamYes (n : ℕ) :
    MetaMathlibExt.BitstringEncoding.bitEncode
      ((n, ([] : List LocalTerm), ((false, 0, 1) : RatEnc), ((false, 1, 1) : RatEnc)) :
        ℕ × List LocalTerm × RatEnc × RatEnc) ∈ LocalHamYes := by
  refine ⟨n, [], ((false, 0, 1) : RatEnc), ((false, 1, 1) : RatEnc), ?_, ?_, ?_, ?_⟩
  · exact MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _
  · intro term hterm
    simp at hterm
  · norm_num [toRat]
  · have hH : (hamiltonian n []).IsHermitian := Matrix.isHermitian_zero
    refine ⟨hH, ?_⟩
    have heig : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr rfl
    have h0 : hH.eigenvalues 0 = 0 := by simp [heig]
    have hmem0 : (0:ℝ) ∈ Finset.univ.image hH.eigenvalues := by
      rw [← h0]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    have hle := Finset.min'_le _ _ hmem0
    have hrhs : ((toRat ((false, 0, 1) : RatEnc) : ℚ) : ℝ) = 0 := by
      norm_num [toRat]
    rw [hrhs]
    exact hle

#print axioms bitEncode_noTerms_mem_localHamYes

/-- L2. The empty term list with `a = -1`, `b = 0` is a no-instance. -/
theorem bitEncode_noTerms_mem_localHamNo (n : ℕ) :
    MetaMathlibExt.BitstringEncoding.bitEncode
      ((n, ([] : List LocalTerm), ((true, 1, 1) : RatEnc), ((false, 0, 1) : RatEnc)) :
        ℕ × List LocalTerm × RatEnc × RatEnc) ∈ LocalHamNo := by
  refine ⟨n, [], ((true, 1, 1) : RatEnc), ((false, 0, 1) : RatEnc), ?_, ?_, ?_, ?_⟩
  · exact MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _
  · intro term hterm
    simp at hterm
  · norm_num [toRat]
  · have hH : (hamiltonian n []).IsHermitian := Matrix.isHermitian_zero
    refine ⟨hH, ?_⟩
    have heig : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr rfl
    have hrhs : ((toRat ((false, 0, 1) : RatEnc) : ℚ) : ℝ) = 0 := by
      norm_num [toRat]
    rw [hrhs]
    refine Finset.le_min' _ _ _ ?_
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    simp [heig]

#print axioms bitEncode_noTerms_mem_localHamNo

/-- L3. With `a = 0`, `b = 1/2` and no terms, every clause of `LocalHamYes` holds except the
promise gap `b - a ≥ 1 / (0 + 1)`, so the instance is not a yes-instance. -/
theorem bitEncode_noTerms_smallGap_not_mem_localHamYes (n : ℕ) :
    MetaMathlibExt.BitstringEncoding.bitEncode
      ((n, ([] : List LocalTerm), ((false, 0, 1) : RatEnc), ((false, 1, 2) : RatEnc)) :
        ℕ × List LocalTerm × RatEnc × RatEnc) ∉ LocalHamYes := by
  intro hmem
  obtain ⟨n', terms, a, b, hdec, -, hgap, -⟩ := hmem
  simp only [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    Option.some.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdec
  norm_num [toRat] at hgap

#print axioms bitEncode_noTerms_smallGap_not_mem_localHamYes

/-- L4. The projector onto `|11⟩` on qubits `0 < 1 < 2` is a valid term; its Frobenius norm is
exactly `1`, the boundary of the norm clause. -/
theorem localTermValid_projOneOne :
    localTermValid 2 (0, 1, List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
      [((false, 1, 1), (false, 0, 1))]) := by
  have hmat : matrixOfEntries (List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
      [((false, 1, 1), (false, 0, 1))]) =
      Matrix.diagonal
        (fun p : Fin 2 × Fin 2 => if qIdx2 p = 3 then (1:ℂ) else 0) := by
    have hget : ∀ K ≤ 15, (List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
        [((false, 1, 1), (false, 0, 1))]).getD K ((false, 0, 1), (false, 0, 1)) =
        (if K = 15 then ((false, 1, 1), (false, 0, 1))
          else ((false, 0, 1), (false, 0, 1))) := by
      intro K hK
      interval_cases K <;> rfl
    have ho1 : toComplex ((false, 1, 1), (false, 0, 1)) = 1 := by
      simp [toComplex, toRat]; rfl
    have hz0 : toComplex ((false, 0, 1), (false, 0, 1)) = 0 := by
      simp [toComplex, toRat]; rfl
    ext p q
    simp only [matrixOfEntries, Matrix.diagonal_apply]
    have hp3 : qIdx2 p ≤ 3 := by
      have h1 : p.1.val ≤ 1 := by have := p.1.isLt; omega
      have h2 : p.2.val ≤ 1 := by have := p.2.isLt; omega
      simp only [qIdx2]; omega
    have hq3 : qIdx2 q ≤ 3 := by
      have h1 : q.1.val ≤ 1 := by have := q.1.isLt; omega
      have h2 : q.2.val ≤ 1 := by have := q.2.isLt; omega
      simp only [qIdx2]; omega
    have hK : qIdx2 p * 4 + qIdx2 q ≤ 15 := by omega
    rw [hget _ hK]
    by_cases h15 : qIdx2 p * 4 + qIdx2 q = 15
    · rw [ite_eq_left h15, ho1]
      have hA : qIdx2 p = 3 := by omega
      have hB : qIdx2 q = 3 := by omega
      have hpq : p = q := by
        have hp1 : p.1.val ≤ 1 := by have := p.1.isLt; omega
        have hp2 : p.2.val ≤ 1 := by have := p.2.isLt; omega
        have hq1 : q.1.val ≤ 1 := by have := q.1.isLt; omega
        have hq2 : q.2.val ≤ 1 := by have := q.2.isLt; omega
        have h1 : p.1.val = q.1.val := by simp only [qIdx2] at hA hB; omega
        have h2 : p.2.val = q.2.val := by simp only [qIdx2] at hA hB; omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [ite_eq_left hpq, ite_eq_left hA]
    · rw [ite_eq_right h15, hz0]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq]
        have hAB : qIdx2 p = qIdx2 q := by rw [hpq]
        have h3 : ¬ qIdx2 p = 3 := by omega
        rw [ite_eq_right h3]
      · rw [ite_eq_right hpq]
  unfold localTermValid
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at he
    rcases he with (⟨-, rfl⟩ | rfl) <;> decide
  · rw [hmat, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : qIdx2 i = 3 <;> simp [h]
  · rw [hmat]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply,
      qIdx2]
    norm_num

#print axioms localTermValid_projOneOne

/-- L5. Twice that projector is positive semidefinite but has Frobenius norm `2`, so it is not
valid. -/
theorem not_localTermValid_twoProjOneOne :
    ¬ localTermValid 2 (0, 1, List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
      [((false, 2, 1), (false, 0, 1))]) := by
  intro h
  unfold localTermValid at h
  dsimp only at h
  obtain ⟨-, -, -, -, -, hnorm⟩ := h
  have hmat : matrixOfEntries (List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
      [((false, 2, 1), (false, 0, 1))]) =
      Matrix.diagonal
        (fun p : Fin 2 × Fin 2 => if qIdx2 p = 3 then (2:ℂ) else 0) := by
    have hget : ∀ K ≤ 15, (List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
        [((false, 2, 1), (false, 0, 1))]).getD K ((false, 0, 1), (false, 0, 1)) =
        (if K = 15 then ((false, 2, 1), (false, 0, 1))
          else ((false, 0, 1), (false, 0, 1))) := by
      intro K hK
      interval_cases K <;> rfl
    have ho2 : toComplex ((false, 2, 1), (false, 0, 1)) = 2 := by
      simp [toComplex, toRat]; rfl
    have hz0 : toComplex ((false, 0, 1), (false, 0, 1)) = 0 := by
      simp [toComplex, toRat]; rfl
    ext p q
    simp only [matrixOfEntries, Matrix.diagonal_apply]
    have hp3 : qIdx2 p ≤ 3 := by
      have h1 : p.1.val ≤ 1 := by have := p.1.isLt; omega
      have h2 : p.2.val ≤ 1 := by have := p.2.isLt; omega
      simp only [qIdx2]; omega
    have hq3 : qIdx2 q ≤ 3 := by
      have h1 : q.1.val ≤ 1 := by have := q.1.isLt; omega
      have h2 : q.2.val ≤ 1 := by have := q.2.isLt; omega
      simp only [qIdx2]; omega
    have hK : qIdx2 p * 4 + qIdx2 q ≤ 15 := by omega
    rw [hget _ hK]
    by_cases h15 : qIdx2 p * 4 + qIdx2 q = 15
    · rw [ite_eq_left h15, ho2]
      have hA : qIdx2 p = 3 := by omega
      have hB : qIdx2 q = 3 := by omega
      have hpq : p = q := by
        have hp1 : p.1.val ≤ 1 := by have := p.1.isLt; omega
        have hp2 : p.2.val ≤ 1 := by have := p.2.isLt; omega
        have hq1 : q.1.val ≤ 1 := by have := q.1.isLt; omega
        have hq2 : q.2.val ≤ 1 := by have := q.2.isLt; omega
        have h1 : p.1.val = q.1.val := by simp only [qIdx2] at hA hB; omega
        have h2 : p.2.val = q.2.val := by simp only [qIdx2] at hA hB; omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [ite_eq_left hpq, ite_eq_left hA]
    · rw [ite_eq_right h15, hz0]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq]
        have hAB : qIdx2 p = qIdx2 q := by rw [hpq]
        have h3 : ¬ qIdx2 p = 3 := by omega
        rw [ite_eq_right h3]
      · rw [ite_eq_right hpq]
  have h4 : (Finset.univ.sum (fun p : Fin 2 × Fin 2 => Finset.univ.sum
      (fun q : Fin 2 × Fin 2 => ((matrixOfEntries (List.replicate 15
        ((false, 0, 1), (false, 0, 1)) ++ [((false, 2, 1), (false, 0, 1))])) p q).re ^ 2 +
        ((matrixOfEntries (List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
          [((false, 2, 1), (false, 0, 1))])) p q).im ^ 2))) = 4 := by
    rw [hmat]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply,
      qIdx2]
    norm_num
  rw [h4] at hnorm
  norm_num at hnorm

#print axioms not_localTermValid_twoProjOneOne

/-- L6. A term must name its qubits in increasing order. -/
theorem not_localTermValid_reversed_qubits :
    ¬ localTermValid 2 (1, 0, List.replicate 15 ((false, 0, 1), (false, 0, 1)) ++
      [((false, 1, 1), (false, 0, 1))]) := by
  intro h
  obtain ⟨h1, _, _, _, _, _⟩ := h
  exact absurd h1 (by decide)

#print axioms not_localTermValid_reversed_qubits

/-- L7. The ground energy is the smallest eigenvalue: `0` for `diag(0, 1)`, whose largest
eigenvalue is `1`. -/
theorem groundEnergy_diag01 :
    groundEnergy (Matrix.diagonal ![0, 1] : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
      diag01_isHermitian = 0 := by
  have hdet : (Matrix.diagonal ![0, 1] :
      Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ).det = 0 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hex0 : ∃ a : Fin (2 ^ 1), diag01_isHermitian.eigenvalues a = 0 := by
    have h := diag01_isHermitian.det_eq_prod_eigenvalues
    rw [hdet] at h
    obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp h.symm
    refine ⟨a, ?_⟩
    have ha' : ((diag01_isHermitian.eigenvalues a : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
      simpa using ha
    exact Complex.ofReal_inj.mp ha'
  have hpsd : (Matrix.diagonal ![0, 1] :
      Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  apply le_antisymm
  · obtain ⟨a, ha⟩ := hex0
    have hmem0 : (0:ℝ) ∈
        Finset.univ.image diag01_isHermitian.eigenvalues := by
      rw [← ha]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hle := Finset.min'_le _ _ hmem0
    exact hle
  · have hnn : ∀ y ∈ Finset.univ.image diag01_isHermitian.eigenvalues, 0 ≤ y := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hpsd.eigenvalues_nonneg i
    exact Finset.le_min' _ _ _ hnn

#print axioms groundEnergy_diag01

end CslibTest.Complexity.Classes.QMA
