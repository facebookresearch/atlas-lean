/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Thermal trace of the periodic quantum Ising chain

## i. Overview

The thermal quantity is the trace of the matrix exponential exp(−β H_spin)
on the original finite-qubit computational space. Physical occupation
projections Q_q(σ) = P_q E_q(σ) resolve this exponential and its trace.
The weight of a configuration is its actual physical range dimension,
which is zero or one. Equal energies retain their separate configuration terms.

The production band energy ε_k equals twice the Bogoliubov–de Gennes
energy used in the source's thermal formula (283)–(291). The configuration
energy is ∑_{k:σ_k=true} ε_k − ½∑_k ε_k. Signed real coupling and field,
zero band energies and arbitrary real β are included; the physical spectral
expansion uses N ≥ 2.

## ii. Key results

* `spinThermalOperator_physicalStateProjector`: exponential action on physical states.
* `spinThermalOperator_resolution`: the actual thermal-operator resolution.
* `spinPartitionFunction_configurations`: the actual trace with physical configuration weights.

## iii. Structure

* A. The matrix thermal operator and partition function.
* B. Physical configuration expansion.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((280)–(291), pp. 66–67)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Operator

namespace PhyslibExt.CondensedMatter.QuantumIsingThermalTrace

open QuantumIsingJordanWigner QuantumIsingOccupations QuantumIsingPhysicalParity

/-! ## A. The matrix thermal operator and partition function -/

/-- For N = n+1 qubits and real β,J,h, the thermal matrix is exp(−β H_spin), where
H_spin = −J(∑_{j=0}^{N−2} X_j X_(j+1)+X_(N−1) X_0)−h∑_j Z_j.
The exponential is the Banach-algebra matrix exponential on the full computational basis. -/
noncomputable def spinThermalOperator (n : ℕ) (β J h : ℝ) : Operator (n + 1) :=
  NormedSpace.exp (-(β : ℂ) • spinHamiltonian n J h)

/-- For N = n+1 qubits and real β,J,h, the spin partition function is
Z = trace(exp(−β H_spin)) on the full computational space, with
H_spin = −J(∑_{j=0}^{N−2} X_j X_(j+1)+X_(N−1) X_0)−h∑_j Z_j.
The trace is initially valued in ℂ. -/
noncomputable def spinPartitionFunction (n : ℕ) (β J h : ℝ) : ℂ :=
  Matrix.trace (spinThermalOperator n β J h)

/-! ## B. Physical configuration expansion -/

set_option backward.isDefEq.respectTransparency false in
/-- For N = n+1 ≥ 2, real β,J,h, spin parity q and σ : ZMod N → Bool,
exp(−β H_spin) Q_q(σ) = exp(−β E_q(σ)) Q_q(σ), where
Q_q(σ) = P_q ∏_k (γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k),
P_q = (I+(−1)^q∏ Z_j)/2 and E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k.
The band is ε_k = 2√((h−J Re λ_k)²+J²(Im λ_k)²), with
λ_k = exp(2πi k/N) for odd parity and exp((2k+1)πi/N) for even parity.
The matrices act on the original N-qubit computational space.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((280)–(284), (287), pp. 66–67)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and a nonsingular Bogoliubov chart. The physical
configuration exponential equation, odd lengths, arbitrary real β,J,h and zero/negative-axis
charts are derived here. -/
theorem spinThermalOperator_physicalStateProjector (n : ℕ) (hn : 1 ≤ n) (β J h : ℝ)
    (odd : Bool) (config : ZMod (n + 1) → Bool) :
    spinThermalOperator n β J h * physicalStateProjector J h odd config =
      (Real.exp (-β * occupationEnergy J h odd config) : ℂ) •
        physicalStateProjector J h odd config := by
  let Q := physicalStateProjector J h odd config
  let s : ℂ := -(β : ℂ) * (occupationEnergy J h odd config : ℂ)
  have hs : SemiconjBy Q (s • (1 : Operator (n + 1)))
      (-(β : ℂ) • spinHamiltonian n J h) := by
    dsimp [SemiconjBy, Q, s]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one,
      spinHamiltonian_physicalStateProjector n hn, smul_smul]
  have he := hs.exp_right
  have hc : NormedSpace.exp (s • (1 : Operator (n + 1))) =
      Complex.exp s • (1 : Operator (n + 1)) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Operator (n + 1)) s).symm
  change NormedSpace.exp (-(β : ℂ) • spinHamiltonian n J h) * Q = _
  rw [← he.eq, hc, Matrix.mul_smul, mul_one]
  have hcast : s = ((-β * occupationEnergy J h odd config : ℝ) : ℂ) := by
    simp only [s, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [hcast, ← Complex.ofReal_exp]

/-- For N = n+1 ≥ 2 and real β,J,h, the full thermal matrix satisfies
exp(−β H_spin) = ∑_σ exp(−β E₀(σ)) Q₀(σ) + ∑_σ exp(−β E₁(σ)) Q₁(σ).
Here σ : ZMod N → Bool, Q_q(σ) = P_q E_q(σ) selects the physical spin parity,
P₀ = (I+∏ Z_j)/2, P₁ = (I−∏ Z_j)/2, and the configuration energy is
E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k. The band energy is
ε_k = 2√((h−J Re λ_k)²+J²(Im λ_k)²), with λ_k = exp((2k+1)πi/N)
for q=0 and exp(2πi k/N) for q=1. Zero physical projections remain in the sums.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((280)–(284), (287), pp. 66–67)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and a nonsingular Bogoliubov chart. The physical
configuration resolution, odd lengths, arbitrary real β,J,h and zero/negative-axis charts are
derived here. -/
theorem spinThermalOperator_resolution (n : ℕ) (hn : 1 ≤ n) (β J h : ℝ) :
    spinThermalOperator n β J h =
      (∑ config : ZMod (n + 1) → Bool,
        (Real.exp (-β * occupationEnergy J h false config) : ℂ) •
          physicalStateProjector J h false config) +
      (∑ config : ZMod (n + 1) → Bool,
        (Real.exp (-β * occupationEnergy J h true config) : ℂ) •
          physicalStateProjector J h true config) := by
  calc
    _ = spinThermalOperator n β J h *
        (parityProjector (n + 1) false + parityProjector (n + 1) true) := by
      rw [parity_projectors_add, mul_one]
    _ = spinThermalOperator n β J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h false config) +
        spinThermalOperator n β J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h true config) := by
      rw [physicalStateProjector_sum, physicalStateProjector_sum, mul_add]
    _ = _ := by simp only [Finset.mul_sum, spinThermalOperator_physicalStateProjector n hn]

/-- For N = n+1 ≥ 2 and real β,J,h, the actual spin partition function
Z = trace(exp(−β H_spin)) equals ∑_σ d₀(σ) exp(−β E₀(σ)) + ∑_σ d₁(σ) exp(−β E₁(σ)),
where d_q(σ) is the complex range dimension of Q_q(σ) = P_q E_q(σ), cast to ℂ.
Here P_q = (I+(−1)^q∏ Z_j)/2, σ : ZMod N → Bool and
E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k, with
ε_k = 2√((h−J Re λ_k)²+J²(Im λ_k)²), λ_k = exp((2k+1)πi/N) for even spin parity
and exp(2πi k/N) for odd spin parity. Every dimension is zero or one, and their sum
in either sector is 2^(N−1). Equal energies retain separate configurations.
This is the actual matrix-exponential trace, prior to the explicit vacuum-parity product formula.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((280)–(291), pp. 66–67)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and a nonsingular Bogoliubov chart. The weighted
configuration sum, odd lengths, arbitrary real β,J,h and zero/negative-axis charts are derived
here. The source's thermal BdG energy in (283)–(291) is half the band energy ε_k used here. -/
theorem spinPartitionFunction_configurations (n : ℕ) (hn : 1 ≤ n) (β J h : ℝ) :
    spinPartitionFunction n β J h =
      (∑ config : ZMod (n + 1) → Bool,
        (Real.exp (-β * occupationEnergy J h false config) : ℂ) *
          (Module.finrank ℂ (LinearMap.range
            (physicalStateProjector J h false config).toLin') : ℂ)) +
      (∑ config : ZMod (n + 1) → Bool,
        (Real.exp (-β * occupationEnergy J h true config) : ℂ) *
          (Module.finrank ℂ (LinearMap.range
            (physicalStateProjector J h true config).toLin') : ℂ)) := by
  simp only [spinPartitionFunction, spinThermalOperator_resolution n hn,
    Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, physicalStateProjector_trace,
    smul_eq_mul]

end PhyslibExt.CondensedMatter.QuantumIsingThermalTrace
