/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.QuantumOracle
public import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# Tests: quantum oracles and oracle verifier circuits

The main test is a one-query verifier on two qubits, run on the input `[false]` with a witness on
qubit `1`: the exact square root of `X` (`vGate`) on qubit `0`, a query of the oracle on qubit `1`
controlled by qubit `0`, and `V†` on qubit `0`. Its final state is computed for every oracle
matrix and every witness vector (`oneQueryTest_state`), so its acceptance weight `acceptProb` is
`‖ψ - V ψ‖² / 4` (`oneQueryTest_acceptProb`), the acceptance probability when `V` is unitary and
`ψ` is a unit vector: probability `1` for the reflection about a unit witness `ψ` with `ψ` as the
witness, and probability `0` for the identity oracle with any witness. The other tests check the
encoding of instructions, well-formedness, the identity oracle, the reflection and the oracle of
marked states. For the query model, a one-query algorithm on a zero-qubit oracle outputs true
with probability `1` under the controlled query of the reflection about a unit vector and `0`
under the controlled query of the identity, so the hypotheses of the classical-witness lower
bound can hold together.
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA.QuantumOracle

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QuantumGates
open Cslib.QueryModel
open MetaMathlibExt.ComplexityTheory
open scoped Matrix

/-! ### Instructions -/

/-- Decoding inverts the encoding of instructions. -/
example (g : OracleGate) :
    MetaMathlibExt.BitstringEncoding.bitDecode
      (MetaMathlibExt.BitstringEncoding.bitEncode g) = some g :=
  MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode g

/-- The three kinds of instructions have distinct tags. -/
example : (MetaMathlibExt.BitstringEncoding.bitEncode (OracleGate.gate (0, 1, []))).take 1 =
      [false] ∧
    (MetaMathlibExt.BitstringEncoding.bitEncode (OracleGate.query 3)).take 2 = [true, false] ∧
    (MetaMathlibExt.BitstringEncoding.bitEncode (OracleGate.controlledQuery 0 3)).take 2 =
      [true, true] :=
  ⟨rfl, rfl, rfl⟩

/-- Queries and controlled queries are counted, gates are not. -/
example : queryCount [.gate (0, 1, []), .query 2, .controlledQuery 0 1, .gate (1, 2, [])] = 2 :=
  rfl

/-- A controlled query is well-formed when its block fits and its control qubit lies outside
the block, and not when the control qubit lies inside the block. -/
example : OracleGateWellFormed 5 2 (.controlledQuery 0 3) ∧
    ¬ OracleGateWellFormed 5 2 (.controlledQuery 4 3) ∧ ¬ OracleGateWellFormed 5 3 (.query 3) := by
  simp [OracleGateWellFormed]

/-- On a query, `applyOracleGate` applies the oracle matrix to the block. -/
example (N t n : ℕ) (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ N) → ℂ) :
    applyOracleCircuit N V [.query t] ψ = applyBlock N t V ψ :=
  rfl

/-! ### The identity oracle -/

/-- A query of the identity oracle does nothing. -/
example (N c t n : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    applyOracleCircuit N (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      [.query t, .controlledQuery c t] ψ = ψ := by
  rw [applyOracleCircuit_one]
  rfl

/-- Run with the identity oracle, a circuit acts as its gates. -/
example (N n : ℕ) (g h : QGate) (t : ℕ) (ψ : Fin (2 ^ N) → ℂ) :
    applyOracleCircuit N (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      [.gate g, .query t, .gate h] ψ = applyCircuit N [g, h] ψ := by
  rw [applyOracleCircuit_one]
  rfl

/-- A circuit of gates only makes no query. -/
example (gs : List QGate) : queryCount (gs.map OracleGate.gate) = 0 :=
  queryCount_map_gate gs

/-! ### The reflection about a vector -/

/-- The basis vector `|1⟩` of one qubit. -/
private def ket1 : Fin (2 ^ 1) → ℂ := ![0, 1]

private theorem sqNorm_ket1 : sqNorm ket1 = 1 := by
  simp [sqNorm, ket1, Fin.sum_univ_succ]

/-- The reflection about `|1⟩` is the Pauli `Z` matrix. -/
example : markedReflection ket1 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [markedReflection, ket1, Matrix.vecMulVec]

/-- The reflection about `|1⟩` negates `|1⟩` and fixes `|0⟩`. -/
example : markedReflection ket1 *ᵥ ket1 = -ket1 ∧
    markedReflection ket1 *ᵥ ![1, 0] = ![1, 0] := by
  refine ⟨markedReflection_mulVec_self sqNorm_ket1, markedReflection_mulVec_of_orthogonal ?_⟩
  simp [ket1, dotProduct, Fin.sum_univ_succ]

/-- The reflection about `|1⟩` is unitary. -/
example : markedReflection ket1 ∈ Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ :=
  markedReflection_mem_unitaryGroup sqNorm_ket1

/-! ### The oracle of marked states -/

/-- The oracle of marked states acts on `n` qubits on inputs of length `n`, as the reflection
about `ψ n` for `n ∈ S` and as the identity otherwise. -/
example (S : Set ℕ) (ψ : (n : ℕ) → {v : Fin (2 ^ n) → ℂ // sqNorm v = 1}) (n : ℕ) :
    (markedStateOracle S ψ).width n = n ∧
      (n ∈ S → (markedStateOracle S ψ).unitary n = markedReflection (ψ n).1) ∧
      (n ∉ S → (markedStateOracle S ψ).unitary n = 1) :=
  ⟨rfl, fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- The unary language of `{1, 3}` holds `[false]` and `[false, false, false]`, and neither
`[false, false]` nor `[true]`. -/
example : [false] ∈ unaryLanguage {1, 3} ∧ [false, false, false] ∈ unaryLanguage {1, 3} ∧
    [false, false] ∉ unaryLanguage {1, 3} ∧ [true] ∉ unaryLanguage {1, 3} := by
  refine ⟨⟨1, by simp, rfl⟩, ⟨3, by simp, rfl⟩, ?_, ?_⟩
  · rintro ⟨n, hn, h⟩
    have := congrArg List.length h
    simp at this hn
    omega
  · rintro ⟨n, -, h⟩
    cases n with
    | zero => simp at h
    | succ n => simp [List.replicate_succ] at h

/-! ### A one-query verifier on two qubits -/

/-- The one-query test on two qubits: the square root of `X` on qubit `0`, a query of the oracle
on qubit `1` controlled by qubit `0`, and `V†` on qubit `0`. -/
def oneQueryTest : List OracleGate :=
  [.gate (embeddedGate vGate 0 1), .controlledQuery 0 1, .gate (embeddedGate vDagGate 0 1)]

/-- The test makes one query. -/
example : queryCount oneQueryTest = 1 :=
  rfl

/-- Each instruction of the test is well-formed on two qubits for a one-qubit oracle. -/
example : ∀ g ∈ oneQueryTest, OracleGateWellFormed 2 1 g := by
  intro g hg
  simp only [oneQueryTest, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact embeddedGate_wellFormed vGate vGate_unitary (by decide) (by decide) (by decide)
  · simp [OracleGateWellFormed]
  · exact embeddedGate_wellFormed vDagGate vDagGate_unitary (by decide) (by decide) (by decide)

private theorem wellFormed_vGate : QGateWellFormed 2 (embeddedGate vGate 0 1) :=
  embeddedGate_wellFormed vGate vGate_unitary (by decide) (by decide) (by decide)

private theorem wellFormed_vDagGate : QGateWellFormed 2 (embeddedGate vDagGate 0 1) :=
  embeddedGate_wellFormed vDagGate vDagGate_unitary (by decide) (by decide) (by decide)

private theorem complexOfGRatMatrix_vGate' : complexOfGRatMatrix vGate =
    !![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩; ⟨1 / 2, -1 / 2⟩, ⟨1 / 2, 1 / 2⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexOfGRatMatrix, vGate, toComplex_gaussRatEnc, Complex.ext_iff]

private theorem complexOfGRatMatrix_vDagGate' : complexOfGRatMatrix vDagGate =
    !![⟨1 / 2, -1 / 2⟩, ⟨1 / 2, 1 / 2⟩; ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexOfGRatMatrix, vDagGate, toComplex_gaussRatEnc, Complex.ext_iff]

/-- The input `[false]` and a one-qubit witness `ψ`, with no ancilla: `ψ` sits on qubit `1` and
qubit `0` is `0`. -/
private theorem initState_false (ψ : Fin (2 ^ 1) → ℂ) :
    initState [false] 1 0 ψ = ![ψ 0, 0, ψ 1, 0] := by
  funext s
  fin_cases s <;> simp [initState, tensorProd, basisState, zeroState, qNumOf]

/-- **Final state of the test.** For every one-qubit oracle matrix `V` and witness `ψ`, the
amplitudes where qubit `0` is `1` are `i (ψ - V ψ) / 2`, and those where it is `0` are
`(ψ + V ψ) / 2`. -/
theorem oneQueryTest_state (V : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (ψ : Fin (2 ^ 1) → ℂ) :
    applyOracleCircuit 2 V oneQueryTest (initState [false] 1 0 ψ) =
      ![(ψ 0 + (V *ᵥ ψ) 0) / 2, Complex.I * (ψ 0 - (V *ᵥ ψ) 0) / 2,
        (ψ 1 + (V *ᵥ ψ) 1) / 2, Complex.I * (ψ 1 - (V *ᵥ ψ) 1) / 2] := by
  have hA : (⟨2⁻¹, 2⁻¹⟩ : ℂ) = (1 + Complex.I) / 2 := by
    apply Complex.ext <;> simp
  have hB : (⟨2⁻¹, -1 / 2⟩ : ℂ) = (1 - Complex.I) / 2 := by
    apply Complex.ext <;> simp
  rw [initState_false]
  funext s
  simp only [applyOracleCircuit, oneQueryTest, List.foldl_cons, List.foldl_nil, applyOracleGate]
  rw [applyGate_embeddedGate wellFormed_vDagGate]
  fin_cases s <;>
    simp [applyControlledBlock, applyBlock, applyGate_embeddedGate wellFormed_vGate,
      complexOfGRatMatrix_vGate', complexOfGRatMatrix_vDagGate', Fin.sum_univ_succ, setQBit,
      flipBit, qBit, qBlock, setQBlock, Matrix.mulVec, dotProduct] <;>
    rw [hA, hB] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

private theorem re_conj_mul_I_mul_div_two (z : ℂ) :
    (starRingEnd ℂ (Complex.I * z / 2) * (Complex.I * z / 2)).re =
      (starRingEnd ℂ z * z).re / 4 := by
  have h : starRingEnd ℂ (Complex.I * z / 2) * (Complex.I * z / 2) =
      starRingEnd ℂ z * z / 4 := by
    simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h, Complex.div_ofNat_re]

private theorem acceptProb_two (φ : Fin (2 ^ 2) → ℂ) :
    acceptProb φ = (starRingEnd ℂ (φ 1) * φ 1).re + (starRingEnd ℂ (φ 3) * φ 3).re := by
  simp [acceptProb, Fin.sum_univ_succ, qBit]

private theorem sqNorm_one (φ : Fin (2 ^ 1) → ℂ) :
    sqNorm φ = (starRingEnd ℂ (φ 0) * φ 0).re + (starRingEnd ℂ (φ 1) * φ 1).re := by
  simp [sqNorm, Fin.sum_univ_succ]

/-- **Acceptance weight of the test.** Run with a one-qubit oracle matrix `V` on the input
`[false]` and a vector `ψ` as the witness, the test has acceptance weight `‖ψ - V ψ‖² / 4`; this
is its acceptance probability when `V` is unitary and `ψ` is a unit vector. -/
theorem oneQueryTest_acceptProb (V : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
    (ψ : Fin (2 ^ 1) → ℂ) :
    acceptProb (applyOracleCircuit 2 V oneQueryTest (initState [false] 1 0 ψ)) =
      sqNorm (ψ - V *ᵥ ψ) / 4 := by
  rw [oneQueryTest_state, acceptProb_two, sqNorm_one]
  simp only [Matrix.cons_val, Pi.sub_apply, re_conj_mul_I_mul_div_two]
  ring

/-- **The marked witness is accepted with probability `1`.** With the reflection about a unit
vector `ψ` as the oracle and `ψ` as the witness, the test accepts with probability `1`. -/
theorem oneQueryTest_acceptProb_markedReflection {ψ : Fin (2 ^ 1) → ℂ} (hψ : sqNorm ψ = 1) :
    acceptProb (applyOracleCircuit 2 (markedReflection ψ) oneQueryTest
      (initState [false] 1 0 ψ)) = 1 := by
  rw [oneQueryTest_acceptProb, markedReflection_mulVec_self hψ, sub_neg_eq_add]
  have h : sqNorm (ψ + ψ) = 4 * sqNorm ψ := by
    simp only [sqNorm, Pi.add_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [map_add, add_mul, mul_add, Complex.add_re]
    ring
  rw [h, hψ]
  norm_num

/-- **The identity oracle is never accepted.** With the identity as the oracle, the test has
acceptance weight `0` for every witness vector, so it accepts every witness with probability
`0`. -/
theorem oneQueryTest_acceptProb_one (φ : Fin (2 ^ 1) → ℂ) :
    acceptProb (applyOracleCircuit 2 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) oneQueryTest
      (initState [false] 1 0 φ)) = 0 := by
  rw [oneQueryTest_acceptProb, Matrix.one_mulVec, sub_self]
  simp [sqNorm]

/-! ### Controlled queries in the query model -/

/-- The controlled query of the identity is the identity. -/
example (n : ℕ) (W : Type) [DecidableEq W] :
    controlledQueryOracle (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) W = 1 := by
  have h : (fun b : Bool => if b then (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) else 1) = 1 :=
    funext fun b => by cases b <;> rfl
  rw [controlledQueryOracle, h, Matrix.blockDiagonal_one, Matrix.one_kronecker_one]

/-- The controlled query applies `V` when the control bit is true and the identity when it is
false. -/
example (n : ℕ) (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (W : Type) [DecidableEq W]
    (i j : Fin (2 ^ n)) (w : W) :
    controlledQueryOracle V W ((i, true), w) ((j, true), w) = V i j ∧
      controlledQueryOracle V W ((i, false), w) ((j, false), w) =
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j ∧
      controlledQueryOracle V W ((i, true), w) ((j, false), w) = 0 := by
  simp [controlledQueryOracle, Matrix.blockDiagonal_apply]

/-- The controlled query of the reflection about a unit vector is unitary. -/
example (n : ℕ) {ψ : Fin (2 ^ n) → ℂ} (hψ : sqNorm ψ = 1) (W : Type) [Fintype W]
    [DecidableEq W] :
    controlledQueryOracle (markedReflection ψ) W ∈
      Matrix.unitaryGroup ((Fin (2 ^ n) × Bool) × W) ℂ :=
  controlledQueryOracle_mem_unitaryGroup (markedReflection_mem_unitaryGroup hψ) W

/-! ### A one-query algorithm of the query model -/

private theorem eq_zero_of_two_pow_zero (i : Fin (2 ^ 0)) : i = 0 :=
  Fin.ext (by simp)

/-- The square root of `X` (`sign` true) or its adjoint (`sign` false) on the control bit of the
register of a zero-qubit query register, a control bit and no workspace. -/
noncomputable def sqrtXOnControl (sign : Bool) :
    Matrix ((Fin (2 ^ 0) × Bool) × Unit) ((Fin (2 ^ 0) × Bool) × Unit) ℂ :=
  fun r r' => if r.1.2 = r'.1.2 then (1 + (if sign then Complex.I else -Complex.I)) / 2
    else (1 - (if sign then Complex.I else -Complex.I)) / 2

theorem sqrtXOnControl_mem_unitaryGroup (sign : Bool) :
    sqrtXOnControl sign ∈ Matrix.unitaryGroup ((Fin (2 ^ 0) × Bool) × Unit) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨i, b⟩, u⟩ ⟨⟨j, b'⟩, u'⟩
  obtain rfl := eq_zero_of_two_pow_zero i
  obtain rfl := eq_zero_of_two_pow_zero j
  simp only [Matrix.mul_apply, Matrix.star_apply, sqrtXOnControl, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq]
  cases b <;> cases b' <;> cases sign <;> simp [Complex.ext_iff] <;> norm_num

/-- The one-query test of the query model for a zero-qubit oracle: the square root of `X` on the
control bit, one controlled query, the adjoint on the control bit, and output the control bit. -/
noncomputable def controlTest : QueryAlgorithm ((Fin (2 ^ 0) × Bool) × Unit) 1 where
  U t := if t = 0 then ⟨sqrtXOnControl true, sqrtXOnControl_mem_unitaryGroup true⟩
    else ⟨sqrtXOnControl false, sqrtXOnControl_mem_unitaryGroup false⟩
  init := ((0, false), ())
  out r := r.1.2

/-- On zero qubits, the reflection about a unit vector is `-1`. -/
private theorem markedReflection_of_two_pow_zero {ψ : Fin (2 ^ 0) → ℂ} (hψ : sqNorm ψ = 1) :
    markedReflection ψ = -1 := by
  have h1 : starRingEnd ℂ (ψ 0) * ψ 0 = 1 := by
    have h : sqNorm ψ = (starRingEnd ℂ (ψ 0) * ψ 0).re := by simp [sqNorm]
    rw [hψ] at h
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one]
    congr 1
    rw [h, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  ext i j
  obtain rfl := eq_zero_of_two_pow_zero i
  obtain rfl := eq_zero_of_two_pow_zero j
  simp only [markedReflection, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.neg_apply]
  rw [mul_comm (ψ 0), ← starRingEnd_apply, h1]
  ring

private theorem outputProb_controlTest (O : Matrix ((Fin (2 ^ 0) × Bool) × Unit)
    ((Fin (2 ^ 0) × Bool) × Unit) ℂ) :
    controlTest.outputProb O true = ‖controlTest.finalAmplitudes O ((0, true), ())‖ ^ 2 := by
  simp only [QueryAlgorithm.outputProb]
  rw [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun r => controlTest.out r = true)
    ((0, true), ()) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)]
  rintro ⟨⟨i, b⟩, u⟩ hb hne
  obtain rfl := eq_zero_of_two_pow_zero i
  rw [Finset.mem_filter] at hb
  have hb' : b = true := hb.2
  subst hb'
  exact absurd rfl hne

/-- The test outputs true with probability `1` with the controlled query of the reflection about
a unit vector on zero qubits. -/
theorem controlTest_outputProb_markedReflection {ψ : Fin (2 ^ 0) → ℂ} (hψ : sqNorm ψ = 1) :
    controlTest.outputProb (controlledQueryOracle (markedReflection ψ) Unit) true = 1 := by
  rw [outputProb_controlTest, markedReflection_of_two_pow_zero hψ]
  simp [QueryAlgorithm.finalAmplitudes, queryState, controlTest, sqrtXOnControl,
    controlledQueryOracle, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply]
  left
  have key : ∀ z : ℂ, z = Complex.I → ‖z‖ = 1 := by
    rintro z rfl
    simp
  apply key
  ring_nf

/-- The test outputs true with probability `0` with the controlled query of the identity. -/
theorem controlTest_outputProb_one :
    controlTest.outputProb
      (controlledQueryOracle (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) Unit) true = 0 := by
  rw [outputProb_controlTest]
  simp [QueryAlgorithm.finalAmplitudes, queryState, controlTest, sqrtXOnControl,
    controlledQueryOracle, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The two hypotheses of the classical-witness lower bound can hold together: on zero qubits,
with no witness bit and no workspace, the test accepts the reflection about every unit vector
with probability at least `2/3` and the identity with probability at most `1/3`. -/
example :
    (∀ ψ : Fin (2 ^ 0) → ℂ, sqNorm ψ = 1 → ∃ _ : Fin 0 → Bool,
      2 / 3 ≤ controlTest.outputProb (controlledQueryOracle (markedReflection ψ) Unit) true) ∧
    (∀ _ : Fin 0 → Bool,
      controlTest.outputProb (controlledQueryOracle 1 Unit) true ≤ 1 / 3) := by
  refine ⟨fun ψ hψ => ⟨Fin.elim0, ?_⟩, fun _ => ?_⟩
  · rw [controlTest_outputProb_markedReflection hψ]
    norm_num
  · rw [controlTest_outputProb_one]
    norm_num

end CslibTest.Complexity.Classes.QMA.QuantumOracle
