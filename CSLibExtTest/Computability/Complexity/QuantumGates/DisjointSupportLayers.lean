/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QuantumGates.DisjointSupportLayers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

-- The three controls are all required; the target is the highest bit.
private def controls : Finset (Fin 4) := {0, 1, 2}
private def wideNot : PhysicalQuantumGate 4 :=
  .controlledNot controls 3 (by unfold controls; decide +kernel)

example : wideNot.support = Finset.univ := by
  ext i
  fin_cases i <;> decide +kernel

example : controlledNotEquiv controls (3 : Fin 4) (by unfold controls; decide +kernel) 7 = 15 :=
  by decide +kernel

example : controlledNotEquiv controls (3 : Fin 4) (by unfold controls; decide +kernel) 11 = 11 :=
  by decide +kernel

example : controlledNotEquiv (∅ : Finset (Fin 2)) 1 (by simp) 0 = 2 := by decide +kernel

private def leftNot : PhysicalQuantumGate 2 := .controlledNot ∅ 0 (by simp)
private def rightNot : PhysicalQuantumGate 2 := .controlledNot ∅ 1 (by simp)
private def leftControlled : PhysicalQuantumGate 2 := .controlledNot {0} 1 (by decide +kernel)

private def pairLayer : DisjointSupportLayer 2 where
  gates := [leftNot, rightNot]
  disjoint := by
    simp [leftNot, rightNot, PhysicalQuantumGate.support, Finset.disjoint_singleton_left]

-- The support includes the control: sharing it with a different gate is not allowed.
example : ¬ Disjoint leftNot.support leftControlled.support := by
  rw [Finset.disjoint_left]
  intro h
  exact h (a := 0) (by decide +kernel) (by decide +kernel)

private def emptyLayer : DisjointSupportLayer 2 := ⟨[], .nil⟩
private def leftLayer : DisjointSupportLayer 2 := ⟨[leftNot], by simp⟩
private def controlledLayer : DisjointSupportLayer 2 := ⟨[leftControlled], by simp⟩

example : DisjointSupportCircuit.depth [pairLayer, emptyLayer, pairLayer] = 3 := rfl
example : emptyLayer.unitary = 1 := rfl

-- Across layers, reuse of a qubit is allowed. The later gate multiplies on the left.
example : DisjointSupportCircuit.unitary [leftLayer, controlledLayer] =
    controlledLayer.unitary * leftLayer.unitary := by
  simp [DisjointSupportCircuit.unitary]

private def inputAtHigh : Fin 1 ↪ Fin 2 :=
  ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
private def oneInput : Fin 1 → Fin 2 := fun _ => 1

example : Function.extend inputAtHigh oneInput 0 (1 : Fin 2) = 1 :=
  inputAtHigh.injective.extend_apply oneInput 0 0

example : Function.extend inputAtHigh oneInput 0 (0 : Fin 2) = 0 := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  exact (by decide : (1 : Fin 2) ≠ 0) hi

private theorem highInputIndex : finFunctionFinEquiv (Function.extend inputAtHigh oneInput 0) =
    (2 : Fin (2 ^ 2)) := by
  have h : Function.extend inputAtHigh oneInput 0 = Pi.single (1 : Fin 2) (1 : Fin 2) := by
    funext q
    fin_cases q
    · rw [Function.extend_apply']
      · simp
      · rintro ⟨i, hi⟩
        exact (by decide : (1 : Fin 2) ≠ 0) hi
    · change Function.extend inputAtHigh oneInput 0 1 = (Pi.single (1 : Fin 2) (1 : Fin 2) :
        Fin 2 → Fin 2) 1
      rw [Pi.single_eq_same]
      exact inputAtHigh.injective.extend_apply oneInput 0 0
  rw [h]
  apply Fin.ext
  norm_num [finFunctionFinEquiv_single]

-- For the same state, measuring the initialized input or the zero ancilla gives different results.
example : DisjointSupportCircuit.paritySuccess [] inputAtHigh 1 oneInput = 1 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  norm_num [DisjointSupportCircuit.unitary, Fin.sum_univ_succ, Matrix.one_apply, qBit, oneInput]
  simp [Fin.sum_univ_succ]

example : DisjointSupportCircuit.paritySuccess [] inputAtHigh 0 oneInput = 0 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  norm_num [DisjointSupportCircuit.unitary, Fin.sum_univ_succ, Matrix.one_apply, qBit, oneInput]
  simp [Fin.sum_univ_succ]

-- A primitive NOT placed in the single-qubit branch acts on that qubit, not on its spectator.
private noncomputable def singleX : Matrix.unitaryGroup (Fin 2) ℂ := by
  let e := Equiv.swap (0 : Fin 2) 1
  refine ⟨e.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

private theorem singleX_apply (i j : Fin 2) :
    (singleX : Matrix (Fin 2) (Fin 2) ℂ) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [singleX, Equiv.Perm.permMatrix, PEquiv.toMatrix]

example : ((PhysicalQuantumGate.localGate (1 : Fin 2) singleX).unitary :
    Matrix (Fin 4) (Fin 4) ℂ) 2 0 = 1 := by
  have h : ∀ k : Fin 2, k.val ≠ 1 → qBit k.val (2 : Fin 4).val = qBit k.val (0 : Fin 4).val := by
    decide +kernel
  have hq : qBit 1 (2 : Fin 4).val ≠ qBit 1 (0 : Fin 4).val := by decide +kernel
  show (if (∀ k : Fin 2, k.val ≠ 1 → qBit k.val (2 : Fin 4).val = qBit k.val (0 : Fin 4).val)
    then (singleX : Matrix (Fin 2) (Fin 2) ℂ) (qBit 1 (2 : Fin 4).val) (qBit 1 (0 : Fin 4).val)
    else 0) = 1
  simp only [eq_true h, ↓reduceIte, singleX_apply, hq]

example : ((PhysicalQuantumGate.localGate (1 : Fin 2) singleX).unitary :
    Matrix (Fin 4) (Fin 4) ℂ) 1 0 = 0 := by
  have h : ¬ ∀ k : Fin 2, k.val ≠ 1 → qBit k.val (1 : Fin 4).val = qBit k.val (0 : Fin 4).val := by
    decide +kernel
  show (if (∀ k : Fin 2, k.val ≠ 1 → qBit k.val (1 : Fin 4).val = qBit k.val (0 : Fin 4).val)
    then (singleX : Matrix (Fin 2) (Fin 2) ℂ) (qBit 1 (1 : Fin 4).val) (qBit 1 (0 : Fin 4).val)
    else 0) = 0
  simp only [eq_false h, ↓reduceIte]

/-! ### Gate, layer and output semantics -/

-- A local gate occupies its qubit, so it conflicts with a gate controlled by that qubit.
example : ¬ Disjoint (PhysicalQuantumGate.localGate (0 : Fin 2) singleX).support
    leftControlled.support := by
  rw [Finset.disjoint_left]
  intro h
  exact h (a := 0) (by simp [PhysicalQuantumGate.support]) (by decide +kernel)

private theorem leftLayer_unitary :
    (leftLayer.unitary : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) =
      (controlledNotUnitary (∅ : Finset (Fin 2)) 0 (by simp) : Matrix _ _ ℂ) := by
  simp [DisjointSupportLayer.unitary, leftLayer, leftNot, PhysicalQuantumGate.unitary]

private theorem controlledLayer_unitary :
    (controlledLayer.unitary : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) =
      (controlledNotUnitary ({0} : Finset (Fin 2)) 1 (by decide +kernel) : Matrix _ _ ℂ) := by
  simp [DisjointSupportLayer.unitary, controlledLayer, leftControlled, PhysicalQuantumGate.unitary]

private theorem entry_eq_mulVec (M : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) (y s : Fin (2 ^ 2)) :
    M y s = Matrix.mulVec M (Pi.single s 1) y := by
  rw [Matrix.mulVec_single_one]
  rfl

-- Column 2 (input bit on qubit 1) after NOT on qubit 0 and then CNOT from qubit 0 to qubit 1.
private theorem twoLayerColumn (y : Fin (2 ^ 2)) :
    (DisjointSupportCircuit.unitary [leftLayer, controlledLayer] :
      Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 = if y = 1 then 1 else 0 := by
  have key : ∀ y : Fin (2 ^ 2),
      (controlledNotEquiv (∅ : Finset (Fin 2)) 0 (by simp)).symm
        ((controlledNotEquiv ({0} : Finset (Fin 2)) 1 (by decide +kernel)).symm y) = 2 ↔
        y = 1 := by
    decide +kernel
  calc (DisjointSupportCircuit.unitary [leftLayer, controlledLayer] :
        Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 =
        Matrix.mulVec (DisjointSupportCircuit.unitary [leftLayer, controlledLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) (Pi.single 2 1) y := entry_eq_mulVec _ y 2
    _ = if y = 1 then 1 else 0 := by
      have hU : (DisjointSupportCircuit.unitary [leftLayer, controlledLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) =
          (controlledNotUnitary ({0} : Finset (Fin 2)) 1 (by decide +kernel) : Matrix _ _ ℂ) *
            (controlledNotUnitary (∅ : Finset (Fin 2)) 0 (by simp) : Matrix _ _ ℂ) := by
        simp [DisjointSupportCircuit.unitary, leftLayer_unitary, controlledLayer_unitary]
      rw [hU, ← Matrix.mulVec_mulVec, controlledNotUnitary_mulVec, controlledNotUnitary_mulVec]
      simp only [Function.comp_apply, Pi.single_apply, key]

-- The earlier layer acts first on the column state: measured qubit 1 reads 0, qubit 0 reads 1.
example : DisjointSupportCircuit.paritySuccess [leftLayer, controlledLayer] inputAtHigh 1
    oneInput = 0 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  simp only [twoLayerColumn]
  norm_num [Fin.sum_univ_succ, qBit, oneInput]
  simp [Fin.sum_univ_succ]

example : DisjointSupportCircuit.paritySuccess [leftLayer, controlledLayer] inputAtHigh 0
    oneInput = 1 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  simp only [twoLayerColumn]
  norm_num [Fin.sum_univ_succ, qBit, oneInput]
  simp [Fin.sum_univ_succ]

-- A local gate denotes its single-qubit operator: X on qubit 1 sends basis state 2 to 0.
example : ((PhysicalQuantumGate.localGate (1 : Fin 2) singleX).unitary :
    Matrix (Fin 4) (Fin 4) ℂ) 0 2 = 1 := by
  have h : ∀ k : Fin 2, k.val ≠ 1 → qBit k.val (0 : Fin 4).val = qBit k.val (2 : Fin 4).val := by
    decide +kernel
  have hq : qBit 1 (0 : Fin 4).val ≠ qBit 1 (2 : Fin 4).val := by decide +kernel
  show (if (∀ k : Fin 2, k.val ≠ 1 → qBit k.val (0 : Fin 4).val = qBit k.val (2 : Fin 4).val)
    then (singleX : Matrix (Fin 2) (Fin 2) ℂ) (qBit 1 (0 : Fin 4).val) (qBit 1 (2 : Fin 4).val)
    else 0) = 1
  simp only [eq_true h, ↓reduceIte, singleX_apply, hq]

-- The local operator is applied as given, not as its adjoint or transpose.
private noncomputable def quarterTurn : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

example : ((PhysicalQuantumGate.localGate (0 : Fin 1) quarterTurn).unitary :
    Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
  have h : ∀ k : Fin 1, k.val ≠ 0 → qBit k.val (1 : Fin 2).val = qBit k.val (0 : Fin 2).val := by
    decide +kernel
  have hb : qBit 0 (1 : Fin 2).val = 1 := by decide +kernel
  have hb' : qBit 0 (0 : Fin 2).val = 0 := by decide +kernel
  show (if (∀ k : Fin 1, k.val ≠ 0 → qBit k.val (1 : Fin 2).val = qBit k.val (0 : Fin 2).val)
    then (quarterTurn : Matrix (Fin 2) (Fin 2) ℂ) (qBit 0 (1 : Fin 2).val) (qBit 0 (0 : Fin 2).val)
    else 0) = 1
  simp only [eq_true h, ↓reduceIte, hb, hb']
  simp [quarterTurn]

-- The spectator is left alone when it is one, too: X on qubit 1 sends basis state 1 to 3.
example : ((PhysicalQuantumGate.localGate (1 : Fin 2) singleX).unitary :
    Matrix (Fin 4) (Fin 4) ℂ) 3 1 = 1 := by
  have h : ∀ k : Fin 2, k.val ≠ 1 → qBit k.val (3 : Fin 4).val = qBit k.val (1 : Fin 4).val := by
    decide +kernel
  have hq : qBit 1 (3 : Fin 4).val ≠ qBit 1 (1 : Fin 4).val := by decide +kernel
  show (if (∀ k : Fin 2, k.val ≠ 1 → qBit k.val (3 : Fin 4).val = qBit k.val (1 : Fin 4).val)
    then (singleX : Matrix (Fin 2) (Fin 2) ℂ) (qBit 1 (3 : Fin 4).val) (qBit 1 (1 : Fin 4).val)
    else 0) = 1
  simp only [eq_true h, ↓reduceIte, singleX_apply, hq]

private theorem pairLayer_unitary :
    (pairLayer.unitary : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) =
      (controlledNotUnitary (∅ : Finset (Fin 2)) 0 (by simp) : Matrix _ _ ℂ) *
        (controlledNotUnitary (∅ : Finset (Fin 2)) 1 (by simp) : Matrix _ _ ℂ) := by
  simp [DisjointSupportLayer.unitary, pairLayer, leftNot, rightNot, PhysicalQuantumGate.unitary]

-- Column 2 after the single layer that flips both qubits.
private theorem pairLayerColumn (y : Fin (2 ^ 2)) :
    (DisjointSupportCircuit.unitary [pairLayer] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 =
      if y = 1 then 1 else 0 := by
  have key : ∀ y : Fin (2 ^ 2),
      (controlledNotEquiv (∅ : Finset (Fin 2)) 1 (by simp)).symm
        ((controlledNotEquiv (∅ : Finset (Fin 2)) 0 (by simp)).symm y) = 2 ↔ y = 1 := by
    decide +kernel
  calc (DisjointSupportCircuit.unitary [pairLayer] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 =
        Matrix.mulVec (DisjointSupportCircuit.unitary [pairLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) (Pi.single 2 1) y := entry_eq_mulVec _ y 2
    _ = if y = 1 then 1 else 0 := by
      have hU : (DisjointSupportCircuit.unitary [pairLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) = (pairLayer.unitary : Matrix _ _ ℂ) := by
        simp [DisjointSupportCircuit.unitary]
      rw [hU, pairLayer_unitary, ← Matrix.mulVec_mulVec, controlledNotUnitary_mulVec,
        controlledNotUnitary_mulVec]
      simp only [Function.comp_apply, Pi.single_apply, key]

-- Every gate of a layer acts: flipping both qubits of basis state 2 gives basis state 1.
example : DisjointSupportCircuit.paritySuccess [pairLayer] inputAtHigh 1 oneInput = 0 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  simp only [pairLayerColumn]
  norm_num [Fin.sum_univ_succ, qBit, oneInput]
  simp [Fin.sum_univ_succ]

example : DisjointSupportCircuit.paritySuccess [pairLayer] inputAtHigh 0 oneInput = 1 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  simp only [pairLayerColumn]
  norm_num [Fin.sum_univ_succ, qBit, oneInput]
  simp [Fin.sum_univ_succ]

/-! ### The unmeasured qubits are summed over -/

-- Column 2 after the single layer that flips qubit 0 only: the basis state 3.
private theorem leftLayerColumn (y : Fin (2 ^ 2)) :
    (DisjointSupportCircuit.unitary [leftLayer] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 =
      if y = 3 then 1 else 0 := by
  have key : ∀ y : Fin (2 ^ 2),
      (controlledNotEquiv (∅ : Finset (Fin 2)) 0 (by simp)).symm y = 2 ↔ y = 3 := by
    decide +kernel
  calc (DisjointSupportCircuit.unitary [leftLayer] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 2 =
        Matrix.mulVec (DisjointSupportCircuit.unitary [leftLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) (Pi.single 2 1) y := entry_eq_mulVec _ y 2
    _ = if y = 3 then 1 else 0 := by
      have hU : (DisjointSupportCircuit.unitary [leftLayer] :
          Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) = (leftLayer.unitary : Matrix _ _ ℂ) := by
        simp [DisjointSupportCircuit.unitary]
      rw [hU, leftLayer_unitary, controlledNotUnitary_mulVec]
      simp only [Function.comp_apply, Pi.single_apply, key]

-- The output state is 3: the unmeasured qubit 0 reads one. Keeping only the outputs whose other
-- bits are zero would give 0 here.
example : DisjointSupportCircuit.paritySuccess [leftLayer] inputAtHigh 1 oneInput = 1 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [highInputIndex]
  simp only [leftLayerColumn]
  norm_num [Fin.sum_univ_succ, qBit, oneInput]
  simp [Fin.sum_univ_succ]
  decide +kernel

-- A superposition: Hadamard gates on both qubits send the empty input to the uniform state. The
-- outputs with qubit 0 equal to zero are 0 and 2, each with Born mass 1/4. Keeping only the
-- outputs whose other bits are zero would give 1/4.
private noncomputable def hadamardGate : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamard, hadamard_mem_unitaryGroup⟩

private noncomputable def hadamardPair : DisjointSupportLayer 2 where
  gates := [.localGate 0 hadamardGate, .localGate 1 hadamardGate]
  disjoint := by
    simp [PhysicalQuantumGate.support, Finset.disjoint_singleton_left]

private def noInput : Fin 0 ↪ Fin 2 := Function.Embedding.ofIsEmpty

private theorem noInputIndex :
    finFunctionFinEquiv (Function.extend noInput (![] : Fin 0 → Fin 2) 0) = (0 : Fin (2 ^ 2)) := by
  have h : Function.extend noInput (![] : Fin 0 → Fin 2) 0 = 0 := by
    funext q
    exact Function.extend_apply' _ _ _ (by rintro ⟨i, _⟩; exact i.elim0)
  rw [h]
  decide +kernel

private theorem hadamardPairColumn (y : Fin (2 ^ 2)) :
    (DisjointSupportCircuit.unitary [hadamardPair] : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) y 0 =
      1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases y <;>
  simp [DisjointSupportCircuit.unitary, DisjointSupportLayer.unitary, hadamardPair,
    PhysicalQuantumGate.unitary, hadamardGate, singleQubitGate, hadamard, Matrix.mul_apply,
    Fin.sum_univ_succ, qBit]
  all_goals
    rw [← mul_inv, ← Complex.ofReal_mul, h2]
    norm_num

example : DisjointSupportCircuit.paritySuccess [hadamardPair] noInput 0 ![] = 1 / 2 := by
  unfold DisjointSupportCircuit.paritySuccess
  rw [noInputIndex]
  simp only [hadamardPairColumn]
  norm_num [Fin.sum_univ_succ, qBit]
  simp [Fin.sum_univ_succ]
  norm_num
