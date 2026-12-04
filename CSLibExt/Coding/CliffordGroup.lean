/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.CliffordConjugation
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The Clifford group on qubits

The Clifford group is the unitary normalizer of the matrix image of the Pauli group. Its
projective version divides out all scalar unitaries, not just the four Pauli phases. We also
interpret lists of the named local gates `H`, `S`, and `CNOT`; this is not a generation theorem.

## References

* Daniel Gottesman, *Stabilizer codes and quantum error correction*, Caltech PhD thesis (1997),
  §5.3, arXiv:quant-ph/9705052.
* Ronald de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §20.2.
-/

public section

namespace Cslib.CodingTheory.Clifford

open Matrix

local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ
local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ

/-- **Pauli representation into the unitaries.** The existing Pauli matrix representation
`P ↦ P.toMatrix`, with its values regarded as unitary matrices on `n` qubits. -/
noncomputable def pauliUnitaryHom (n : ℕ) : PauliGroup n →* UQ n where
  toFun P := ⟨P.toMatrix, P.toMatrix_mem_unitaryGroup⟩
  map_one' := Subtype.ext PauliGroup.toMatrix_one
  map_mul' P Q := Subtype.ext (PauliGroup.toMatrix_mul P Q)

/-- **Faithfulness of the unitary Pauli representation.** Distinct Pauli elements have distinct
images in the unitary group. -/
theorem pauliUnitaryHom_injective (n : ℕ) : Function.Injective (pauliUnitaryHom n) :=
  fun _ _ h => PauliGroup.toMatrix_injective (congrArg Subtype.val h)

/-- **The Clifford group on `n` qubits.** This is the subgroup of unitaries `U` whose conjugation
`P ↦ U P Uᴴ` takes the matrix image of the Pauli group onto itself (Gottesman, thesis, §5.3).
The basis is indexed by bit strings `Fin n → ZMod 2`, including the unique string for `n = 0`. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (UQ n) :=
  Subgroup.normalizer (pauliUnitaryHom n).range

/-- **Clifford membership by forward conjugation.** A unitary is Clifford if and only if
conjugation sends each Pauli matrix to a Pauli matrix. Finiteness upgrades preservation to
surjectivity. -/
theorem mem_cliffordGroup_iff {n : ℕ} (U : UQ n) : U ∈ cliffordGroup n ↔
    ∀ P : PauliGroup n, ∃ Q : PauliGroup n,
      (U : MQ n) * P.toMatrix * (U : MQ n)ᴴ = Q.toMatrix := by
  rw [cliffordGroup, Subgroup.mem_normalizer_iff]
  constructor
  · intro h P
    obtain ⟨Q, hQ⟩ := (h (pauliUnitaryHom n P)).mp ⟨P, rfl⟩
    exact ⟨Q, (congrArg Subtype.val hQ).symm⟩
  · intro h
    classical
    let f : PauliGroup n → PauliGroup n := fun P => (h P).choose
    have hf (P : PauliGroup n) : pauliUnitaryHom n (f P) =
        U * pauliUnitaryHom n P * U⁻¹ := Subtype.ext (h P).choose_spec.symm
    have hinj : Function.Injective fun V : UQ n => U * V * U⁻¹ :=
      fun _ _ he => mul_left_cancel (mul_right_cancel he)
    have hs := Finite.surjective_of_injective (f := f) fun P Q he =>
      pauliUnitaryHom_injective n (hinj ((hf P).symm.trans ((congrArg (pauliUnitaryHom n) he).trans
        (hf Q))))
    intro V
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨f P, hf P⟩
    · rintro ⟨Q, hQ⟩
      obtain ⟨P, rfl⟩ := hs Q
      exact ⟨P, hinj ((hf P).symm.trans hQ)⟩

/-- **Every Pauli matrix is Clifford.** The unitary image of the Pauli group is a subgroup of
its normalizer. -/
theorem pauli_mem_cliffordGroup {n : ℕ} (P : PauliGroup n) :
    pauliUnitaryHom n P ∈ cliffordGroup n :=
  Subgroup.le_normalizer (H := (pauliUnitaryHom n).range) ⟨P, rfl⟩

private noncomputable def scalarUnitary (n : ℕ) (z : unitary ℂ) : UQ n :=
  ⟨(z : ℂ) • (1 : MQ n), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul]
    simpa [smul_smul] using congrArg (fun c : ℂ => c • (1 : MQ n)) z.property.2)⟩

private theorem scalar_commutes {n : ℕ} (z : unitary ℂ) (U : UQ n) :
    U * scalarUnitary n z = scalarUnitary n z * U := by
  apply Subtype.ext
  change U.val * ((z : ℂ) • (1 : MQ n)) = ((z : ℂ) • (1 : MQ n)) * U.val
  simp

/-- **Scalar inclusion in the Clifford group.** Every complex unitary scalar, i.e. a scalar of
modulus one, acts as `z • I` and is Clifford. This construction is a group homomorphism. -/
noncomputable def scalarPhaseHom (n : ℕ) : unitary ℂ →* cliffordGroup n where
  toFun z := ⟨scalarUnitary n z, (Subgroup.center_le_normalizer _)
    (Subgroup.mem_center_iff.mpr (scalar_commutes z))⟩
  map_one' := Subtype.ext (Subtype.ext (one_smul ℂ (1 : MQ n)))
  map_mul' z w := Subtype.ext (Subtype.ext (by
    change ((z : ℂ) * (w : ℂ)) • (1 : MQ n) =
      ((z : ℂ) • (1 : MQ n)) * ((w : ℂ) • (1 : MQ n))
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]))

/- Matrix-valued interface for the opaque phase homomorphism. -/
theorem coe_scalarPhaseHom {n : ℕ} (z : unitary ℂ) :
    (((scalarPhaseHom n z).val : UQ n) : MQ n) = (z : ℂ) • 1 := by
  simp [scalarPhaseHom, scalarUnitary]

instance scalarPhaseRange_normal (n : ℕ) : (scalarPhaseHom n).range.Normal :=
  Subgroup.normal_of_le_center (by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun U => Subtype.ext (scalar_commutes z U.val))

/-- **Projective Clifford group.** The quotient of the `n`-qubit Clifford group by the central
subgroup of all matrices `z • I` for complex unitary scalars `z` (de Wolf, §20.2). -/
noncomputable abbrev ProjectiveClifford (n : ℕ) :=
  cliffordGroup n ⧸ (scalarPhaseHom n).range

/-- **Equality modulo phase.** Two Clifford unitaries have equal projective classes precisely
when one is a unit-modulus scalar times the other. -/
theorem projective_eq_iff {n : ℕ} (U V : cliffordGroup n) :
    (QuotientGroup.mk U : ProjectiveClifford n) = QuotientGroup.mk V ↔
      ∃ z : unitary ℂ, U = scalarPhaseHom n z * V := by
  rw [QuotientGroup.eq_iff_div_mem]
  change (∃ z, scalarPhaseHom n z = U / V) ↔ _
  simp only [div_eq_mul_inv]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, mul_inv_cancel_right]⟩

/-- **Elementary Clifford gates.** A Hadamard or phase gate has one qubit index; a CNOT has a
control and a distinct target, all in `Fin n`. -/
inductive CliffordGate (n : ℕ) where
  | hadamard (j : Fin n)
  | phase (j : Fin n)
  | cnot (control target : Fin n) (distinct : control ≠ target)

private noncomputable def gateValue {n : ℕ} : CliffordGate n → cliffordGroup n
  | .hadamard j => ⟨⟨hadamardAt j, hadamardAt_mem_unitaryGroup j⟩,
    (mem_cliffordGroup_iff _).mpr fun P => ⟨P.conjHadamard j, (P.toMatrix_conjHadamard j).symm⟩⟩
  | .phase j => ⟨⟨phaseAt j, phaseAt_mem_unitaryGroup j⟩,
    (mem_cliffordGroup_iff _).mpr fun P => ⟨P.conjPhase j, (P.toMatrix_conjPhase j).symm⟩⟩
  | .cnot _ _ h => ⟨⟨cnotAt _ _, cnotAt_mem_unitaryGroup h⟩,
    (mem_cliffordGroup_iff _).mpr fun P =>
      ⟨P.conjCnot _ _, (PauliGroup.toMatrix_conjCnot h P).symm⟩⟩

/-- **Clifford circuit evaluation.** A list of elementary Clifford gates, in time order,
evaluates to a Clifford unitary. The empty list is the identity; the last gate multiplies
on the left. -/
noncomputable def evalCliffordCircuit {n : ℕ} (gates : List (CliffordGate n)) : cliffordGroup n :=
  gates.foldl (fun U g => gateValue g * U) 1

/-- **Empty Clifford circuit.** Its action is the identity Clifford unitary. -/
@[simp] theorem evalCliffordCircuit_nil (n : ℕ) :
    evalCliffordCircuit ([] : List (CliffordGate n)) = 1 := by
  simp [evalCliffordCircuit]

/-- **Single Hadamard circuit.** The matrix of the circuit containing only `H` on `j` is `H_j`. -/
theorem evalCliffordCircuit_hadamard {n : ℕ} (j : Fin n) :
    ((evalCliffordCircuit [.hadamard j]).val : MQ n) = hadamardAt j := by
  simp [evalCliffordCircuit, gateValue]

/-- **Circuit concatenation.** Executing `xs` and then `ys` multiplies their evaluations in
reverse list order, with `ys` on the left. -/
theorem evalCliffordCircuit_append {n : ℕ} (xs ys : List (CliffordGate n)) :
    evalCliffordCircuit (xs ++ ys) = evalCliffordCircuit ys * evalCliffordCircuit xs := by
  let step (U : cliffordGroup n) (g : CliffordGate n) := gateValue g * U
  have fold_mul (gs : List (CliffordGate n)) (U V : cliffordGroup n) :
      gs.foldl step (U * V) = gs.foldl step U * V := by
    induction gs generalizing U with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons, step, ← mul_assoc, ih]
  simp only [evalCliffordCircuit, List.foldl_append]
  simpa only [step, one_mul] using fold_mul ys 1 (xs.foldl step 1)

/-- **Single phase circuit entries.** The one-gate circuit is diagonal, with entry `i ^ v_j`
on the computational basis string `v`. -/
theorem evalCliffordCircuit_phase_apply {n : ℕ} (j : Fin n) (u v : Fin n → ZMod 2) :
    ((evalCliffordCircuit [.phase j]).val : MQ n) u v =
      if u = v then Complex.I ^ (v j).val else 0 := by
  by_cases h : u = v <;> simp [evalCliffordCircuit, gateValue, phaseAt, h]

/-- **Single CNOT circuit entries.** The one-gate circuit has a `1` exactly in the row obtained
by adding the control bit to the target bit of its column, and zero elsewhere. -/
theorem evalCliffordCircuit_cnot_apply {n : ℕ} {c t : Fin n} (h : c ≠ t)
    (u v : Fin n → ZMod 2) :
    ((evalCliffordCircuit [.cnot c t h]).val : MQ n) u v =
      if u = Function.update v t (v t + v c) then 1 else 0 := by
  simp [evalCliffordCircuit, gateValue, cnotAt]

end Cslib.CodingTheory.Clifford
