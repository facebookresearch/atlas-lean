/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Quantum.Shor.OutcomeBound
public import CSLibExt.Computability.Complexity.QuantumGates.QFTCircuit
public import MathlibExt.QuantumInformation.Finite.SingleQubitEuler

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace MathlibExt.QuantumInformation.SemiclassicalInverseQFT

open Finite.QuantumFourierTransform
open SingleQubitEuler (rotationZ)
open Cslib.Complexity.Classes (qBit)
open Cslib.Complexity.Classes.QuantumGates

universe u

private def outcomeBit {m : ℕ} (x : Fin (2 ^ m)) (s : ℕ) : Fin 2 := qBit s x.val

private noncomputable def feedbackAngle {m : ℕ} (x : Fin (2 ^ m)) (s : ℕ) : ℝ :=
  Real.pi * ∑ i ∈ Finset.range s, ((outcomeBit x i).val : ℝ) / (2 : ℝ) ^ (s - i)

-- This is the target vector left by the branch whose measured control bit is bit `s` of `x`.
-- It includes preparation of the control in `H |0⟩`, the controlled power, `R_Z(-θ)`, and `H`.
private noncomputable def recycledStage {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (U : Matrix ι ι ℂ) (x : Fin (2 ^ m)) (s : ℕ) (v : ι → ℂ) : ι → ℂ :=
  let H := qftGateMatrix 1 (.hadamard 0)
  let θ := feedbackAngle x s
  let turned := (U ^ (2 ^ (m - 1 - s))) *ᵥ v
  fun t => ∑ b : Fin 2,
    H (outcomeBit x s) b * rotationZ θ b b * H b 0 * (if b = 0 then v t else turned t)

private noncomputable def recycledTarget {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (x : Fin (2 ^ m)) : ι → ℂ :=
  (List.range m).foldl (fun v s => recycledStage U x s v) ψ

private noncomputable def inverseFourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (v : Fin q × ι → ℂ) : Fin q × ι → ℂ :=
  ((qftMatrix q)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ v

/-- **Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform.**
Let $m\ge1$ and $q=2^m$. The inverse quantum Fourier transform is the adjoint of `qftMatrix q`;
since `qftMatrix q` is unitary (`qftMatrix_mem_unitaryGroup`), it sends the normalized phase
ramp with phase $x/q$ to the basis vector at $x$. For a unitary $U$ and a unit target vector,
the coherently controlled powers $U^{2^k}$, followed by this inverse QFT and a
computational-basis measurement, have the same probability of every outcome $x$ as one recycled
control qubit. The coherent branch at input label $y$ carries $U^y\psi/\sqrt q$.

Number stages from zero: at stage $s$, start the control in $|+\rangle$, use the controlled
power $U^{2^{m-1-s}}$, apply $R_Z(-\theta_s)$ where
$\theta_s=\pi\sum_{i<s}x_i/2^{s-i}$, then apply the Hadamard and measure. In the sign convention
of `SingleQubitEuler.rotationZ`, `rotationZ θ` has diagonal entries $e^{i\theta/2}$ and
$e^{-i\theta/2}$ and is the rotation denoted here by $R_Z(-\theta)$. The measured bit is $x_s$,
with bit zero least significant in $x$. This is the bit order after accounting for the
final wire reversal: the first stage uses the highest power and yields the lowest output bit.
Each stage starts its control afresh at $|0\rangle$ before the preparation Hadamard. The target
branch vectors are not renormalized; their final squared coordinate norms sum to the probability
of the complete measurement record, including records of probability zero.

For Shor's order-finding input, take $m=2n$ with $n\ge1$ and any orbit of basis vectors,
$U^y\psi=|f(y)\rangle$ for $y<2^{2n}$, such as Shor's modular powers $f(y)=a^y \bmod N$. The same
recycled branch probabilities are then the control marginal of `Cslib.Shor.transformedState`.
That declaration uses the positive Fourier sign of Shor's paper. The sources do not prove that
its control marginal equals the recycled law with this inverse-sign feedback. Only the control
qubits are counted in the reduction from $2n$ to one.

Sources: R. B. Griffiths and C.-S. Niu, *Semiclassical Fourier Transform for Quantum Computation*,
Phys. Rev. Lett. 76 (1996), 3228–3231, https://doi.org/10.1103/PhysRevLett.76.3228, read in
arXiv:quant-ph/9511007v1, Figs. 1–2 and Eqs. (10)–(11); S. Beauregard, *Circuit for Shor's
algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, arXiv:quant-ph/0205095,
§2.4 and Fig. 8 (one recycled control), https://doi.org/10.26421/QIC3.2-8. -/
public theorem_wanted recycledControl_outcome :
    (∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (m : ℕ), 1 ≤ m →
      ∀ (U : Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ), (∑ t, ‖ψ t‖ ^ 2) = 1 →
      ∀ x : Fin (2 ^ m),
        let q := 2 ^ m
        let input : Fin q × ι → ℂ := fun (y, t) =>
          ((Real.sqrt q : ℝ) : ℂ)⁻¹ * (((U : Matrix ι ι ℂ) ^ y.val) *ᵥ ψ) t
        (∑ t, ‖inverseFourier q input (x, t)‖ ^ 2) =
          ∑ t, ‖recycledTarget (U : Matrix ι ι ℂ) ψ x t‖ ^ 2) ∧
    (∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (n : ℕ), 1 ≤ n →
      ∀ (U : Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) (f : ℕ → ι),
        (∀ y : Fin (2 ^ (2 * n)), ((U : Matrix ι ι ℂ) ^ y.val) *ᵥ ψ = Pi.single (f y.val) 1) →
        ∀ x : Fin (2 ^ (2 * n)),
          (∑ t, Cslib.Shor.outcomeProb (2 ^ (2 * n)) f x t) =
            ∑ t, ‖recycledTarget (U : Matrix ι ι ℂ) ψ x t‖ ^ 2)

end MathlibExt.QuantumInformation.SemiclassicalInverseQFT
