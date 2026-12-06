/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Quantum.Wiesner
public import QuantumInfo.Measurements.POVM

/-!
# Wiesner's quantum money: verification as a qubit-wise measurement

In `CSLibExt.Crypto.Quantum.Wiesner`, the bank's verification `verifyProb` of a presented state is
its overlap with the projector onto the recorded banknote $|x\rangle_\theta$, and the success
`doubleAcceptProb` of a counterfeiting attack is the overlap of the attack's two-register output
with the tensor square of that projector: Molina, Vidick and Watrous (§3) describe verification as
the projective measurement $\{\Pi, 1 - \Pi\}$ with $\Pi$ the projector onto the banknote, and the
success of an attack, given the key, as the overlap with $\Pi \otimes \Pi$. This module shows that
these are also outcome probabilities of the measurement of each qubit in its recorded basis: for a
fixed basis string $\theta$, the projectors onto $|y\rangle_\theta$ for $y \in \{0,1\}^n$ are the
effects of a measurement, and verification accepts with the probability of its outcome $x$; on two
registers, the tensor products of these projectors are the effects of a measurement, and an attack
succeeds with the probability of its outcome $(x, x)$ on the attack's output.

The projectors sum to the identity: entry by entry, the sum over $y$ of a product over the qubits
is the product over the qubits of a sum over the outcomes of one qubit, and each of these sums is
an entry of $U U^\dagger = 1$ for the qubit's rotation $U$, the identity or the Hadamard gate.

## Main results

* `verifyProb_doubleAcceptProb_eq_measure`: verification and the success of a counterfeiting
  attack are the acceptance probabilities of the qubit-wise measurements in the recorded bases.

## References

* S. Wiesner, "Conjugate coding", ACM SIGACT News 15(1) (1983), 78–88.
* A. Molina, T. Vidick and J. Watrous, "Optimal counterfeiting attacks and generalizations for
  Wiesner's quantum money", TQC 2012, LNCS 7582 (2013), 45–64, §3, arXiv:1202.4010.
-/

@[expose] public section

open scoped ComplexConjugate Matrix MState

namespace Cslib.Crypto.Wiesner

variable {n : ℕ} {Serial : Type*}

-- For a fixed basis string `θ`, the projectors onto the Wiesner states `|y⟩_θ` sum to the
-- identity: they are the effects of the measurement of every qubit `i` in the basis `θ i`.
private lemma sum_noteState_M (θ : Fin n → Qubit) :
    ∑ y, (noteState y θ).M = 1 := by
  ext a b
  rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one]
  -- The rotation of qubit `i`: the identity for `θ i = 0`, the Hadamard gate otherwise.
  set U : Fin n → Matrix Qubit Qubit ℂ :=
    fun i ↦ if θ i = 0 then (1 : Matrix Qubit Qubit ℂ) else ↑Qubit.H with hU
  have hUU (i : Fin n) : U i * star (U i) = 1 := by
    by_cases h : θ i = 0 <;> simp [hU, h]
  let f : ∀ i : Fin n, Qubit → ℂ := fun i c ↦ U i (a i) c * conj (U i (b i) c)
  have hentry (y : Fin n → Qubit) : (noteState y θ).M.mat a b = ∏ i, f i (y i) :=
    noteState_apply y θ a b
  have hsum (i : Fin n) : ∑ c, f i c = (1 : Matrix Qubit Qubit ℂ) (a i) (b i) := by
    simpa [f, Matrix.mul_apply, Matrix.star_apply] using congrFun₂ (hUU i) (a i) (b i)
  simp only [hentry]
  rw [← Fintype.prod_sum f]
  simp only [hsum, Matrix.one_apply, Fintype.prod_boole]
  simp [funext_iff]

-- On two registers, the tensor products of these projectors sum to the identity.
private lemma sum_noteState_prod_M (θ : Fin n → Qubit) :
    ∑ p : (Fin n → Qubit) × (Fin n → Qubit), (noteState p.1 θ ⊗ᴹ noteState p.2 θ).M = 1 := by
  have h := sum_noteState_M θ
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [MState.prod, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul_sum]
  have h1 := congrArg (fun M : HermitianMat _ ℂ ↦ M.mat a b) h
  have h2 := congrArg (fun M : HermitianMat _ ℂ ↦ M.mat a' b') h
  simp only [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one] at h1 h2
  rw [h1, h2, HermitianMat.mat_one, ← Matrix.one_kronecker_one, Matrix.kroneckerMap_apply]

/-- **Verification and double acceptance in Wiesner's quantum money as measurements.** Let the
bank hold a ledger `bank` (a partial map from serial numbers to pairs of $n$-bit strings) with an
unused serial number $\mathsf{id}$, and let it choose secret strings $x, \theta \in \{0,1\}^n$,
record $(\mathsf{id}, x, \theta)$ and issue the banknote
$|x\rangle_\theta = \bigotimes_{i=1}^n H^{\theta_i}|x_i\rangle$ (`issue`; the strings are sampled
uniformly, and the statement holds for each sampled pair). Then:

* there is a measurement `Λ` of the $n$ qubits with outcomes $y \in \{0,1\}^n$ whose effect for
  $y$ is the product over $i$ of the projectors onto $H^{\theta_i}|y_i\rangle$, that is, the
  measurement of each qubit $i$ in the basis $\theta_i$, and for every state $\rho$ the bank's
  verification at $\mathsf{id}$ accepts $\rho$ with the probability that `Λ` gives the outcome
  $x$;
* there is a measurement `Λ₂` of two $n$-qubit registers with outcomes $(y, y')$ whose effect is
  the tensor product of the effects of `Λ` for $y$ and for $y'$, that is, both registers are
  measured qubit by qubit in the bases $\theta_i$, and for every counterfeiting attack, a
  quantum channel `A` sending one banknote to a state on two registers, the attack succeeds
  (`doubleAcceptProb`) with the probability that `Λ₂` gives the outcome $(x, x)$ on the output
  of `A` on the banknote: both registers pass verification.

Source: S. Wiesner, "Conjugate coding", ACM SIGACT News 15(1) (1983), 78–88; A. Molina,
T. Vidick and J. Watrous, "Optimal counterfeiting attacks and generalizations for Wiesner's
quantum money", TQC 2012, LNCS 7582 (2013), 45–64, §3, arXiv:1202.4010. -/
theorem verifyProb_doubleAcceptProb_eq_measure [DecidableEq Serial]
    (bank : Serial → Option ((Fin n → Qubit) × (Fin n → Qubit))) (id : Serial)
    (fresh : bank id = none) (x θ : Fin n → Qubit) :
    let note := (issue bank id fresh).var (x, θ)
    (∃ Λ : POVM (Fin n → Qubit) (Fin n → Qubit),
      (∀ y, Λ.mats y = (noteState y θ).M) ∧
      ∀ ρ : MState (Fin n → Qubit), verifyProb note.1 id ρ = Λ.measure ρ x) ∧
    (∃ Λ₂ : POVM ((Fin n → Qubit) × (Fin n → Qubit)) ((Fin n → Qubit) × (Fin n → Qubit)),
      (∀ y y', Λ₂.mats (y, y') = (noteState y θ ⊗ᴹ noteState y' θ).M) ∧
      ∀ A : CPTPMap (Fin n → Qubit) ((Fin n → Qubit) × (Fin n → Qubit)),
        doubleAcceptProb note.1 id A = Λ₂.measure (A note.2) (x, x)) := by
  intro note
  have hrec : note.1 id = some (x, θ) := by
    simpa using issue_ledger_apply bank id fresh (x, θ) id
  have hstate : note.2 = noteState x θ := issue_state bank id fresh x θ
  refine ⟨⟨⟨fun y ↦ (noteState y θ).M, fun y ↦ (noteState y θ).nonneg, sum_noteState_M θ⟩,
      fun _ ↦ rfl, fun ρ ↦ ?_⟩,
    ⟨⟨fun p ↦ (noteState p.1 θ ⊗ᴹ noteState p.2 θ).M,
      fun p ↦ (noteState p.1 θ ⊗ᴹ noteState p.2 θ).nonneg, sum_noteState_prod_M θ⟩,
      fun _ _ ↦ rfl, fun A ↦ ?_⟩⟩
  -- Both probabilities are the overlap of the effect for the recorded outcome with the state.
  · rw [verifyProb_of_record _ _ _ _ hrec]
    rfl
  · rw [doubleAcceptProb_of_record _ _ _ _ hrec, hstate]
    rfl

end Cslib.Crypto.Wiesner
