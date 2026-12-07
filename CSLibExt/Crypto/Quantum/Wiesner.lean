/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Pure.Qubit

/-!
# Wiesner's private-key quantum money

For any number `n` of qubits, the bank records two secret bit strings under a fresh serial
number. It issues their BB84 product state. The accepting effect is the projector onto the
recorded outcome in the recorded product basis. The joint accepting effect on two registers
is the tensor square of that projector, even when the channel's output is entangled.

## References

* Stephen Wiesner, "Conjugate coding", ACM SIGACT News 15(1), 1983, pp. 78–88,
  the quantum money construction. https://doi.org/10.1145/1008908.1008920
* Abel Molina, Thomas Vidick, and John Watrous, "Optimal Counterfeiting Attacks and
  Generalizations for Wiesner’s Quantum Money", Theory of Quantum Computation, Communication,
  and Cryptography (TQC 2012), LNCS 7582, 2013, pp. 45–64, §§3, 3.2 and 3.4 (preparation,
  verification, and the conditional success probability in the simple counterfeiting model).
  https://doi.org/10.1007/978-3-642-35656-8_4
-/

@[expose] public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix MState

namespace Cslib.Crypto.Wiesner

variable {n : ℕ} {Serial : Type*}

local notation "Bits" => (Fin n → Qubit)
local notation "Record" => (Bits × Bits)
local notation "Ledger" => (Serial → Option Record)

/-- **Wiesner's banknote state.** For $x,\theta \in \{0,1\}^n$, the density matrix of
$\bigotimes_i H^{\theta_i}|x_i\rangle$, where $H^0=I$ and $H^1=H$. At $n=0$ this is the unique
state on the one-dimensional empty register. See Molina, Vidick, and Watrous, §§3.2 and 3.4. -/
noncomputable def noteState (x θ : Bits) : MState Bits :=
  MState.pure (Ket.piProd fun i ↦
    let U : 𝐔[Qubit] := if θ i = 0 then 1 else Qubit.H
    { vec := fun b ↦ (U : Matrix Qubit Qubit ℂ) b (x i)
      normalized' := by
        have h := congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp U.property) (x i) (x i)
        have hre := congrArg Complex.re h
        simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
          Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
          Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using hre })

/-- **Entries of a Wiesner projector.** The entry at row `a` and column `b` is the product
of the per-qubit entries $U_i(a_i,x_i)\overline{U_i(b_i,x_i)}$, where $U_i$ is the identity for
$\theta_i=0$ and Hadamard otherwise. The empty product is $1$. -/
theorem noteState_apply (x θ a b : Bits) : (noteState x θ).m a b =
    ∏ i, (if θ i = 0 then (1 : Matrix Qubit Qubit ℂ) else ↑Qubit.H) (a i) (x i) *
      conj ((if θ i = 0 then (1 : Matrix Qubit Qubit ℂ) else ↑Qubit.H) (b i) (x i)) := by
  rw [noteState, MState.pure_apply, Ket.piProd_apply, Ket.piProd_apply, map_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : θ i = 0 <;> simp [Ket.apply, h]

/-- **Issue a Wiesner banknote.** Given a ledger (a partial map from serial numbers to pairs of
$n$-bit strings) and an unused serial number `id`, sample $x$ and $\theta$ independently and
uniformly. Record $(x,\theta)$ at `id` and issue its BB84 product state under that serial number.
Returns the finite random variable of updated ledgers and quantum states, with the chosen `id`
fixed. For $n=0$ the sole key is the pair of empty strings. See Molina, Vidick, and Watrous,
§§3, 3.2 and 3.4. -/
noncomputable def issue [DecidableEq Serial] (bank : Ledger) (id : Serial)
    (_fresh : bank id = none) : ProbDistribution.RandVar Record (Ledger × MState Bits) where
  var key := (Function.update bank id (some key), noteState key.1 key.2)
  distr := ProbDistribution.uniform

/-- **Ledger after issuance.** At the new serial number the ledger contains the sampled key;
all other lookups are unchanged. -/
theorem issue_ledger_apply [DecidableEq Serial] (bank : Ledger) (id : Serial)
    (fresh : bank id = none) (key : Record) (s : Serial) :
    ((issue bank id fresh).var key).1 s = if s = id then some key else bank s := by
  exact Function.update_apply _ _ _ _

/-- **State issued at a sampled key.** Conditional on the sampled pair `(x, θ)`, the quantum
register returned by issuance is the Wiesner banknote state for that pair. -/
theorem issue_state [DecidableEq Serial] (bank : Ledger) (id : Serial)
    (fresh : bank id = none) (x θ : Bits) :
    ((issue bank id fresh).var (x, θ)).2 = noteState x θ := by
  rw [issue]

/-- **Probability of an issuance key.** Every pair of $n$-bit strings occurs with probability
$1/4^n$, which is $1$ for the pair of empty strings at $n=0$. -/
theorem issue_key_probability [DecidableEq Serial] (bank : Ledger) (id : Serial)
    (fresh : bank id = none) (key : Record) :
    ((issue bank id fresh).distr key : ℝ) = 1 / (4 : ℝ) ^ n := by
  simp [issue, Fintype.card_prod, ← mul_pow]

/-- **Wiesner verification probability.** For a presented density operator `ρ` and serial number
`id`, the bank accepts when the outcome of measuring in the recorded product basis $\theta$ is the
recorded string $x$. If `id` is recorded, this is the Born probability $\operatorname{Tr}(P\rho)$
for the rank-one projector $P$ onto $|x\rangle_\theta$; an unknown serial number is rejected.
See Molina, Vidick, and Watrous, §3. -/
noncomputable def verifyProb (bank : Ledger) (id : Serial) (ρ : MState Bits) : Prob :=
  match bank id with
  | none => 0
  | some (x, θ) => ⟪noteState x θ, ρ⟫_Prob

/-- **Verification at a recorded serial.** If the bank has recorded `(x, θ)` at `id`, the
acceptance probability is the state overlap with the banknote for `(x, θ)`. -/
theorem verifyProb_of_record (bank : Ledger) (id : Serial) (x θ : Bits)
    (h : bank id = some (x, θ)) (ρ : MState Bits) :
    verifyProb bank id ρ = ⟪noteState x θ, ρ⟫_Prob := by
  simp [verifyProb, h]

/-- **Verification at an unknown serial.** No state is accepted at a serial number absent from
the ledger. -/
theorem verifyProb_of_unknown (bank : Ledger) (id : Serial) (h : bank id = none)
    (ρ : MState Bits) : verifyProb bank id ρ = 0 := by
  simp [verifyProb, h]

/-- **Wiesner two-register acceptance probability.** At a recorded serial number, apply a
completely positive trace-preserving channel `A` to one genuine note. Score its two output
registers against the same secret record: the success probability is
$\operatorname{Tr}((P\otimes P) A(P))$, where $P$ is the recorded banknote projector. There is
no product-state restriction on the output. For an unknown serial number the probability is zero.
This is conditional on the bank record, not averaged over keys; see Molina, Vidick, and Watrous,
§3, the conditional term preceding Eq. (2) in https://arxiv.org/abs/1202.4010. -/
noncomputable def doubleAcceptProb (bank : Ledger) (id : Serial)
    (A : CPTPMap Bits (Bits × Bits)) : Prob :=
  match bank id with
  | none => 0
  | some (x, θ) =>
    let P := noteState x θ
    ⟪P ⊗ᴹ P, A P⟫_Prob

/-- **Joint acceptance at a recorded serial.** If the bank has recorded `(x, θ)` at `id`, the
success probability is the overlap of the channel output on the genuine note with the tensor
square of that note. -/
theorem doubleAcceptProb_of_record (bank : Ledger) (id : Serial) (x θ : Bits)
    (h : bank id = some (x, θ)) (A : CPTPMap Bits (Bits × Bits)) :
    doubleAcceptProb bank id A =
      ⟪noteState x θ ⊗ᴹ noteState x θ, A (noteState x θ)⟫_Prob := by
  simp [doubleAcceptProb, h]

/-- **Joint acceptance at an unknown serial.** The joint acceptance probability is zero if the
serial number is absent from the ledger. -/
theorem doubleAcceptProb_of_unknown (bank : Ledger) (id : Serial) (h : bank id = none)
    (A : CPTPMap Bits (Bits × Bits)) : doubleAcceptProb bank id A = 0 := by
  simp [doubleAcceptProb, h]

end Cslib.Crypto.Wiesner
