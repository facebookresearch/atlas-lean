/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Quantum.Wiesner
public import MathlibExt.QuantumInformation.Finite.NoCloning
public import QuantumInfo.Measurements.POVM

/-!
# Wiesner's private-key quantum money: wanted results

The scheme is defined in `CSLibExt.Crypto.Quantum.Wiesner`: the banknote state `noteState`,
issuance `issue`, verification `verifyProb` and the two-register acceptance probability
`doubleAcceptProb` of a counterfeiting channel. There, verification is the overlap with the
projector onto $|x\rangle_\theta$. The wanted result below says that this is the operational
verification of the source: measure each qubit $i$ in the basis $\theta_i$ and accept iff the
outcome string is $x$, on one register and on both registers of a counterfeiter's output.

* `verifyProb_doubleAcceptProb_eq_measure`: verification and counterfeiting success are the
  acceptance probabilities of the qubit-wise measurements in the recorded bases (Wiesner, 1983;
  Molina, Vidick and Watrous, 2012, §3).

The security of the scheme rests on the no-cloning theorem
(`MathlibExt.QuantumInformation.Finite.NoCloning.no_cloning_linear`); the optimal success
probability of a counterfeiting attack is a separate result.
-/

@[expose] public section

open scoped MState

namespace Cslib.Crypto.Wiesner

variable {n : ℕ} {Serial : Type*}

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
public theorem_wanted verifyProb_doubleAcceptProb_eq_measure [DecidableEq Serial]
    (bank : Serial → Option ((Fin n → Qubit) × (Fin n → Qubit))) (id : Serial)
    (fresh : bank id = none) (x θ : Fin n → Qubit) :
    let note := (issue bank id fresh).var (x, θ)
    (∃ Λ : POVM (Fin n → Qubit) (Fin n → Qubit),
      (∀ y, Λ.mats y = (noteState y θ).M) ∧
      ∀ ρ : MState (Fin n → Qubit), verifyProb note.1 id ρ = Λ.measure ρ x) ∧
    (∃ Λ₂ : POVM ((Fin n → Qubit) × (Fin n → Qubit)) ((Fin n → Qubit) × (Fin n → Qubit)),
      (∀ y y', Λ₂.mats (y, y') = (noteState y θ ⊗ᴹ noteState y' θ).M) ∧
      ∀ A : CPTPMap (Fin n → Qubit) ((Fin n → Qubit) × (Fin n → Qubit)),
        doubleAcceptProb note.1 id A = Λ₂.measure (A note.2) (x, x))

end Cslib.Crypto.Wiesner
