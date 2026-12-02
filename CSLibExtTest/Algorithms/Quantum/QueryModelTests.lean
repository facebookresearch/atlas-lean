/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.QueryModel

/-!
# Tests: quantum query model
-/

@[expose] public section

namespace Cslib.QueryModel.Tests

set_option autoImplicit false

open Cslib.QueryModel
open scoped Matrix

#print axioms QueryAlgorithm.outputProb_nonneg
#print axioms QueryAlgorithm.sum_norm_finalAmplitudes_sq
#print axioms QueryAlgorithm.outputProb_true_add_false
#print axioms QueryAlgorithm.finalAmplitudes_eq_of_zero
#print axioms QueryAlgorithm.outputProb_eq_of_zero
#print axioms queryState_appendSteps
#print axioms QueryAlgorithm.finalAmplitudes_appendSteps
#print axioms bitOracle_mulVec_single
#print axioms bitOracle_mulVec_single_eq_queryOracle
#print axioms bitOracle_mul_self
#print axioms bitOracle_mem_unitaryGroup
#print axioms controlledPhaseOracle_mem_unitaryGroup
#print axioms uncontrolledPhaseOracle_mem_unitaryGroup
#print axioms answerHadamard_mul_self
#print axioms answerHadamard_mem_unitaryGroup
#print axioms binaryEnc_injective
#print axioms valueOracle_mulVec_single
#print axioms valueOracle_mul_self
#print axioms valueOracle_mem_unitaryGroup
#print axioms answerHadamard_mul_bitOracle_mul_answerHadamard
#print axioms answerHadamard_mul_controlledPhaseOracle_mul_answerHadamard
#print axioms bitOracle_mulVec_minus
#print axioms uncontrolledPhaseOracle_not
#print axioms uncontrolledPhaseOracle_mulVec_ofReal
#print axioms exists_bitOracle_of_controlledPhaseOracle
#print axioms exists_controlledPhaseOracle_of_bitOracle
#print axioms exists_bitOracle_of_uncontrolledPhaseOracle
#print axioms outputProb_uncontrolledPhaseOracle_not
#print axioms exists_outputProb_bitOracle_eq_one
#print axioms queryComplexity_le
#print axioms le_queryComplexity
#print axioms queryComplexity_le_of_controlledPhaseOracle
#print axioms queryComplexity_le_of_uncontrolledPhaseOracle
#print axioms le_queryComplexity_of_controlledPhaseOracle
#print axioms valueQueryComplexity_le

/-- On `Fin 2` with workspace `Unit` and input `![false, true]`, the bit oracle
sends the basis state at `((1, false), ())` to `((1, true), ())`, sends the basis
state at `((1, true), ())` to `((1, false), ())`, and fixes the basis state at
`((0, true), ())`. -/
theorem queryModel_bitOracle_move_fix :
    bitOracle ![false, true] *ᵥ Pi.single ((1, false), ()) 1 =
        Pi.single ((1, true), ()) 1 ∧
      bitOracle ![false, true] *ᵥ Pi.single ((0, true), ()) 1 =
        Pi.single ((0, true), ()) 1 ∧
      bitOracle ![false, true] *ᵥ Pi.single ((1, true), ()) 1 =
        Pi.single ((1, false), ()) 1 := by
  have h1 : (![false, true] : Fin 2 → Bool) 1 = true := by decide
  have h0 : (![false, true] : Fin 2 → Bool) 0 = false := by decide
  have e1 : xor false true = true := rfl
  have e0 : xor true false = true := rfl
  have e2 : xor true true = false := rfl
  constructor
  · rw [bitOracle_mulVec_single, h1, e1]
  · constructor
    · rw [bitOracle_mulVec_single, h0, e0]
    · rw [bitOracle_mulVec_single, h1, e2]
#print axioms queryModel_bitOracle_move_fix

/-- On `Fin 2` with input `![false, true]`, the basis-level query oracle sends
`(1, true)` to `(1, false)`; the bit oracle with workspace `Unit` acts on the
basis state at `((1, true), ())` accordingly. -/
theorem queryModel_queryOracle_bridge :
    Cslib.Quantum.queryOracle ![false, true] (1, true) = (1, false) ∧
      bitOracle ![false, true] *ᵥ Pi.single ((1, true), ()) 1 =
        Pi.single ((1, false), ()) 1 := by
  have hq : Cslib.Quantum.queryOracle ![false, true] (1, true) = (1, false) := by
    rw [Cslib.Quantum.queryOracle_apply]
    decide
  constructor
  · exact hq
  · rw [bitOracle_mulVec_single_eq_queryOracle, hq]
#print axioms queryModel_queryOracle_bridge

/-- On `Fin 1` with workspace `Unit`, the `answerHadamard` entries at
`((0, false), ()) ((0, true), ())` and `((0, true), ()) ((0, true), ())` are
`((Real.sqrt 2 : ℝ) : ℂ)⁻¹` and its negative; on `Fin 2` the entry at
`((0, false), ()) ((1, false), ())` is `0`; with workspace `Fin 2` the entry at
`((0, false), 0) ((0, false), 1)` is `0`. -/
theorem queryModel_answerHadamard_entries :
    answerHadamard (ι := Fin 1) (W := Unit) ((0, false), ()) ((0, true), ()) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      answerHadamard (ι := Fin 1) (W := Unit) ((0, true), ()) ((0, true), ()) =
        -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      answerHadamard (ι := Fin 2) (W := Unit) ((0, false), ()) ((1, false), ()) =
        0 ∧
      answerHadamard (ι := Fin 1) (W := Fin 2) ((0, false), 0) ((0, false), 1) =
        0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold answerHadamard
    simp [Matrix.of_apply]
  · unfold answerHadamard
    simp [Matrix.of_apply]
  · unfold answerHadamard
    simp [Matrix.of_apply]
  · unfold answerHadamard
    simp [Matrix.of_apply]
#print axioms queryModel_answerHadamard_entries

/-- On `Fin 1` with workspace `Unit` and input `![true]`, the
`controlledPhaseOracle` diagonal entries at `((0, true), ())` and
`((0, false), ())` are `-1` and `1`; on `Fin 2` the oracle of the constant
`false` input is the identity matrix. -/
theorem queryModel_controlledPhase_entries :
    controlledPhaseOracle ![true] ((0, true), ()) ((0, true), ()) = -1 ∧
      controlledPhaseOracle ![true] ((0, false), ()) ((0, false), ()) = 1 ∧
      controlledPhaseOracle (W := Unit) (fun _ : Fin 2 => false) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · ext r c
    simp only [controlledPhaseOracle, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : r = c <;> simp [h]
#print axioms queryModel_controlledPhase_entries

/-- On `Fin 1` with workspace `Unit`, conjugating the bit oracle of the constant
`true` input by `answerHadamard` gives `-1` at the diagonal entry
`((0, true), ())`. -/
theorem queryModel_hadamardConj_entry :
    (answerHadamard (ι := Fin 1) (W := Unit) *
      bitOracle (W := Unit) (fun _ : Fin 1 => true) *
      answerHadamard (ι := Fin 1) (W := Unit)) ((0, true), ()) ((0, true), ()) =
      -1 := by
  rw [answerHadamard_mul_bitOracle_mul_answerHadamard]
  rfl
#print axioms queryModel_hadamardConj_entry

/-- On `Fin 3` with workspace `Unit`, the `uncontrolledPhaseOracle` of the
constant `false` input is the identity matrix and of the constant `true`
input is the negation of the identity matrix. -/
theorem queryModel_uncontrolledPhase_extremes :
    uncontrolledPhaseOracle (W := Unit) (fun _ : Fin 3 => false) = 1 ∧
      uncontrolledPhaseOracle (W := Unit) (fun _ : Fin 3 => true) = -1 := by
  constructor
  · ext i j
    simp only [uncontrolledPhaseOracle, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  · ext i j
    simp only [uncontrolledPhaseOracle, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
#print axioms queryModel_uncontrolledPhase_extremes

/-- Some one-query bit algorithm on `(Fin 2 × Bool) × Unit` (the witness of
`exists_outputProb_bitOracle_eq_one` at index `0`) outputs `true` with
probability `1` on `![true, false]` and `false` with probability `1` on
`![false, true]`. -/
theorem queryModel_bitOracle_readsBit :
    ∃ A : QueryAlgorithm ((Fin 2 × Bool) × Unit) 1,
      A.outputProb (bitOracle ![true, false]) true = 1 ∧
        A.outputProb (bitOracle ![false, true]) false = 1 := by
  obtain ⟨A, hA⟩ := exists_outputProb_bitOracle_eq_one (0 : Fin 2)
  have e1 : (![true, false] : Fin 2 → Bool) 0 = true := by decide
  have e2 : (![false, true] : Fin 2 → Bool) 0 = false := by decide
  refine ⟨A, ?_, ?_⟩
  · have h := hA ![true, false]
    rw [e1] at h
    exact h
  · have h := hA ![false, true]
    rw [e2] at h
    exact h
#print axioms queryModel_bitOracle_readsBit

/-- On `Fin 2` with workspace `Unit`, every uncontrolled-phase algorithm
assigns the same output probabilities on the input `![true, false]` and on
its complement `![false, true]`. -/
theorem queryModel_uncontrolledPhase_complementAgree {T : ℕ}
    (A : QueryAlgorithm (Fin 2 × Unit) T) (b : Bool) :
    A.outputProb (uncontrolledPhaseOracle fun i => !(![true, false] : Fin 2 → Bool) i) b =
      A.outputProb (uncontrolledPhaseOracle ![true, false]) b :=
  outputProb_uncontrolledPhaseOracle_not A _ b
#print axioms queryModel_uncontrolledPhase_complementAgree

/-- Test amplitude function on `Fin 3`. -/
noncomputable def groverPsi : Cslib.Grover.Amplitude (Fin 3) :=
  ![1 / 2, 1 / 2, (Real.sqrt 2)⁻¹]

/-- On `Fin 3` with workspace `Unit`, marked set `{1}` and the stated
`groverPsi` amplitudes, the uncontrolled phase oracle of the marked indicator
gives the Grover phase-oracle amplitudes `-(1 / 2 : ℂ)` at `(1, ())` and
`(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)` at `(2, ())`. -/
theorem queryModel_groverAdapter :
    (uncontrolledPhaseOracle (W := Unit)
        (fun i : Fin 3 => decide (i ∈ ({1} : Finset (Fin 3)))) *ᵥ
      fun s => ((groverPsi s.1 : ℝ) : ℂ)) (1, ()) = -(1 / 2 : ℂ) ∧
    (uncontrolledPhaseOracle (W := Unit)
        (fun i : Fin 3 => decide (i ∈ ({1} : Finset (Fin 3)))) *ᵥ
      fun s => ((groverPsi s.1 : ℝ) : ℂ)) (2, ()) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h := uncontrolledPhaseOracle_mulVec_ofReal ({1} : Finset (Fin 3))
    groverPsi
  have h1 := congrFun h (1, ())
  have h2 := congrFun h (2, ())
  have g1 : groverPsi 1 = (1 / 2 : ℝ) := by
    simp [groverPsi]
  have g2 : groverPsi 2 = (Real.sqrt 2)⁻¹ := by
    simp [groverPsi]
  have p1 : Cslib.Grover.phaseOracle ({1} : Finset (Fin 3)) groverPsi 1 =
      -(1 / 2 : ℝ) := by
    simp [Cslib.Grover.phaseOracle, g1,
      show (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) from by decide]
  have p2 : Cslib.Grover.phaseOracle ({1} : Finset (Fin 3)) groverPsi 2 =
      (Real.sqrt 2)⁻¹ := by
    simp [Cslib.Grover.phaseOracle, g2,
      show (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) from by decide]
  constructor
  · simp only [h1, p1]
    simp
  · simp only [h2, p2]
#print axioms queryModel_groverAdapter

/-- On `Fin 3` with promise `Set.univ`, the dictator `fun x => x 0` has query
complexity `1` at error `1 / 3`. -/
theorem queryModel_dictator_complexity :
    queryComplexity (ι := Fin 3) Set.univ (fun x => x 0) (1 / 3) = 1 := by
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_outputProb_bitOracle_eq_one (0 : Fin 3)
    have hC : A.ComputesWithin bitOracle Set.univ (fun x : Fin 3 → Bool => x 0)
        (1 / 3) := by
      intro x _
      show 1 - 1 / 3 ≤ A.outputProb (bitOracle x) (x 0)
      rw [hA x]
      norm_num
    have hle := queryComplexity_le A hC
    simpa using hle
  · apply le_queryComplexity
    intro T W _ _ A hA
    by_cases hT : T = 0
    · subst hT
      exfalso
      have hx0 := hA (fun _ : Fin 3 => false) (Set.mem_univ _)
      have hx1 := hA (Function.update (fun _ : Fin 3 => false) 0 true)
        (Set.mem_univ _)
      have e0 : (fun x : Fin 3 → Bool => x 0) (fun _ => false) = false := rfl
      have e1 : (fun x : Fin 3 → Bool => x 0)
          (Function.update (fun _ : Fin 3 => false) 0 true) = true := by
        decide
      rw [e0] at hx0
      rw [e1] at hx1
      have zt := QueryAlgorithm.outputProb_eq_of_zero A
        (bitOracle (fun _ : Fin 3 => false))
        (bitOracle (Function.update (fun _ : Fin 3 => false) 0 true)) true
      rw [← zt] at hx1
      have hsum := QueryAlgorithm.outputProb_true_add_false A
        (bitOracle_mem_unitaryGroup (fun _ : Fin 3 => false))
      linarith [hx0, hx1, hsum]
    · have h1T : (1 : ℕ) ≤ T := by omega
      have hcast : ((1 : ℕ) : ENat) ≤ (T : ENat) := by exact_mod_cast h1T
      simpa using hcast
#print axioms queryModel_dictator_complexity

/-- Zero-query test algorithm on `(Fin 1 × Bool) × Unit` with Hadamard steps. -/
private noncomputable def hadamardAlg : QueryAlgorithm ((Fin 1 × Bool) × Unit) 0 :=
  ⟨fun _ => ⟨answerHadamard, answerHadamard_mem_unitaryGroup⟩,
    ((0, false), ()), fun r => r.1.2⟩

/-- On `Fin 1` with promise `Set.univ`, the dictator `fun x => x 0` has query
complexity `0` at error `1 / 2`. -/
theorem queryModel_threshold_half :
    queryComplexity (ι := Fin 1) Set.univ (fun x => x 0) (1 / 2) = 0 := by
  apply le_antisymm
  · have hC : hadamardAlg.ComputesWithin bitOracle Set.univ
        (fun x : Fin 1 → Bool => x 0) (1 / 2) := by
      intro x _
      have hψ : ∀ r : (Fin 1 × Bool) × Unit,
          hadamardAlg.finalAmplitudes (bitOracle x) r =
            answerHadamard (ι := Fin 1) (W := Unit) r ((0, false), ()) := by
        intro r
        show ((answerHadamard (ι := Fin 1) (W := Unit) *ᵥ
          Pi.single ((0, false), ()) 1)) r = _
        simp [Matrix.mulVec_single, Matrix.col_apply]
      have hentry : ∀ bb : Bool, answerHadamard (ι := Fin 1) (W := Unit)
          ((0, bb), ()) ((0, false), ()) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        intro bb
        cases bb <;> simp [answerHadamard, Matrix.of_apply]
      have hnorm : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hout : ∀ b : Bool,
          hadamardAlg.outputProb (bitOracle x) b = 1 / 2 := by
        intro b
        cases b
        · have hfil : Finset.univ.filter
              (fun r : (Fin 1 × Bool) × Unit => hadamardAlg.out r = false) =
              {((0, false), ())} := by
            decide
          simp only [QueryAlgorithm.outputProb, hψ, hfil, Finset.sum_singleton]
          rw [hentry false]
          exact hnorm
        · have hfil : Finset.univ.filter
              (fun r : (Fin 1 × Bool) × Unit => hadamardAlg.out r = true) =
              {((0, true), ())} := by
            decide
          simp only [QueryAlgorithm.outputProb, hψ, hfil, Finset.sum_singleton]
          rw [hentry true]
          exact hnorm
      show 1 - 1 / 2 ≤ hadamardAlg.outputProb (bitOracle x) (x 0)
      rw [hout]
      norm_num
    have hle := queryComplexity_le hadamardAlg hC
    simpa using hle
  · exact bot_le
#print axioms queryModel_threshold_half

/-- Zero-query test algorithm on `(Fin 2 × Bool) × Unit` with unit steps and
constant-`true` output. -/
private def constTrueAlg : QueryAlgorithm ((Fin 2 × Bool) × Unit) 0 :=
  ⟨fun _ => 1, ((0, false), ()), fun _ => true⟩

/-- On `Fin 2`, the constant `true` function has query complexity `0` at error
`0`, for every promise domain. -/
theorem queryModel_constFn_zeroQueries (D : Set (Fin 2 → Bool)) :
    queryComplexity D (fun _ => true) 0 = 0 := by
  apply le_antisymm
  · have hC : constTrueAlg.ComputesWithin bitOracle D
        (fun _ : Fin 2 → Bool => true) 0 := by
      intro x _
      show 1 - 0 ≤ constTrueAlg.outputProb (bitOracle x) true
      have hnorm := QueryAlgorithm.sum_norm_finalAmplitudes_sq constTrueAlg
        (bitOracle_mem_unitaryGroup x)
      have hfil : Finset.univ.filter
          (fun r : (Fin 2 × Bool) × Unit => constTrueAlg.out r = true) =
          Finset.univ := by
        decide
      simp only [QueryAlgorithm.outputProb, hfil]
      rw [hnorm]
      norm_num
    have hle := queryComplexity_le constTrueAlg hC
    simpa using hle
  · exact bot_le
#print axioms queryModel_constFn_zeroQueries

/-- On `Fin 0` with promise `Set.univ`, the constant `true` function has query
complexity `⊤` at error `0`. -/
theorem queryModel_emptyIndex_top :
    queryComplexity (ι := Fin 0) Set.univ (fun _ => true) 0 = ⊤ := by
  apply le_antisymm
  · exact le_top
  · apply le_queryComplexity
    intro T W _ _ A hA
    exfalso
    have hx : 1 - (0 : ℝ) ≤ A.outputProb
        (bitOracle (fun i : Fin 0 => Fin.elim0 i)) true :=
      hA (fun i : Fin 0 => Fin.elim0 i) (Set.mem_univ _)
    have hempty : A.outputProb (bitOracle (fun i : Fin 0 => Fin.elim0 i))
        true = 0 := by
      simp only [QueryAlgorithm.outputProb]
      refine Finset.sum_eq_zero fun r _ => Fin.elim0 r.1.1
    rw [hempty] at hx
    norm_num at hx
#print axioms queryModel_emptyIndex_top

/-- The two-bit binary encodings: `3 : Fin 4` is constantly `true`,
`2 : Fin 4` is `false` then `true` least-significant first, and the encodings
of `0 : Fin 5` and `4 : Fin 5` agree. -/
theorem queryModel_binaryEnc_values :
    binaryEnc 2 (3 : Fin 4) = (fun _ => true) ∧
      binaryEnc 2 (2 : Fin 4) 0 = false ∧
      binaryEnc 2 (2 : Fin 4) 1 = true ∧
      binaryEnc 2 (0 : Fin 5) = binaryEnc 2 (4 : Fin 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
#print axioms queryModel_binaryEnc_values

/-- On `Fin 1` with workspace `Unit`, the two-bit value oracle of `![2 : Fin 4]`
sends the basis state at `((0, fun _ => true), ())` to
`((0, ![true, false]), ())`. -/
theorem queryModel_valueOracle_basisMove :
    valueOracle (W := Unit) 2 ![(2 : Fin 4)] *ᵥ
        Pi.single ((0, fun _ => true), ()) 1 =
      Pi.single ((0, ![true, false]), ()) 1 := by
  have hx : (![(2 : Fin 4)] : Fin 1 → Fin 4) 0 = 2 := by decide
  have hfun : (fun j : Fin 2 => xor true (binaryEnc 2 (2 : Fin 4) j)) =
      ![true, false] := by
    funext j
    fin_cases j <;> decide
  rw [valueOracle_mulVec_single, hx, hfun]
#print axioms queryModel_valueOracle_basisMove

/-- On `Fin 2`, composing step families `U` then `V` after one query gives
`U 0`, `V 0 * U 1` and `V 1` at indices `0`, `1` and `2`. -/
theorem queryModel_appendSteps_values
    (U V : ℕ → Matrix.unitaryGroup (Fin 2) ℂ) :
    appendSteps U V 1 0 = U 0 ∧
      appendSteps U V 1 1 = V 0 * U 1 ∧
      appendSteps U V 1 2 = V 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [appendSteps]
#print axioms queryModel_appendSteps_values

/-- Zero-query test algorithm on `(Fin 2 × Bool) × Unit` with unit steps. -/
def zeroUnitAlg : QueryAlgorithm ((Fin 2 × Bool) × Unit) 0 :=
  ⟨fun _ => 1, ((0, false), ()), fun r => r.1.2⟩

/-- On `(Fin 2 × Bool) × Unit`, the unit-step zero-query test algorithm assigns
equal output probabilities to each bit under the bit oracles of
`![true, true]` and `![false, false]`. -/
theorem queryModel_zeroQuery_independence (b : Bool) :
    zeroUnitAlg.outputProb (bitOracle ![true, true]) b =
      zeroUnitAlg.outputProb (bitOracle ![false, false]) b := by
  exact QueryAlgorithm.outputProb_eq_of_zero _ _ _ _
#print axioms queryModel_zeroQuery_independence

end Cslib.QueryModel.Tests

end
