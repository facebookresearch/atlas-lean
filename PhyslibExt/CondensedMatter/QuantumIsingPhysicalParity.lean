/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingOccupations

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Physical parity of quantum Ising occupation states

## i. Overview

The original N-qubit parity is P = ∏_j Z_j. The canonical fermions are the
Fourier–Bogoliubov matrices on that same computational space. Their joint
occupation projections E_q(σ) resolve the quadratic Hamiltonian H_q.
The physical projection is Q_q(σ) = P_q E_q(σ), where P_q = (I + (−1)^q P)/2.
It may vanish: the unrestricted canonical resolution contains both spin parities.

The proofs transport the original parity through the site, Fourier and
Bogoliubov operators. Real coupling and field may have either sign, and zero
band energies are included. The projected spin-Hamiltonian results use N ≥ 2.

## ii. Key results

* `parity_bogoliubov`: the original spin parity anticommutes with each canonical fermion.
* `physicalStateProjector_idempotent`, `physicalStateProjector_hermitian`: physical projections.
* `physicalStateProjector_sum`: the configurations resolve the physical parity sector.
* `spinHamiltonian_physicalStateProjector`: the physical occupation energy equation.
* `spinHamiltonian_physical_resolution`: the original periodic spin Hamiltonian resolution.
* `physicalStateProjector_rank`: every physical configuration range has dimension zero or one.
* `physicalStateProjector_total_rank`: the physical ranges have total dimension 2^(N−1).

## iii. Structure

* A. Original parity and canonical fermions.
* B. Physical occupation projections and the spin Hamiltonian.
* C. Physical dimensions and traces.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(33), pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity

open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov QuantumIsingOccupations
open MathlibExt.Quantum.PauliXZ

variable {N : ℕ}

/-! ## A. Original parity and canonical fermions -/

private lemma parity_pauli_site (j : Fin N) (b : Basis N) :
    parity N * pauliXZ (siteMask j) b = -(pauliXZ (siteMask j) b * parity N) := by
  classical
  have hd : (fun _ : Fin N => (1 : ZMod 2)) ⬝ᵥ siteMask j = 1 := by
    simp [dotProduct, siteMask]
  unfold parity
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [hd, add_comm, show (1 : ZMod 2).val = 1 by decide]

/-- Original spin parity P = ∏ Z_j anticommutes with a_j = (∏_{r<j} Z_r) X_j. -/
lemma parity_majoranaX (j : Fin N) :
    parity N * majoranaX j = -(majoranaX j * parity N) :=
  parity_pauli_site j (prefixMask j)

/-- Original spin parity P = ∏ Z_j anticommutes with b_j = (∏_{r<j} Z_r) Y_j. -/
lemma parity_majoranaY (j : Fin N) :
    parity N * majoranaY j = -(majoranaY j * parity N) := by
  unfold majoranaY
  rw [Matrix.mul_smul, Matrix.smul_mul, parity_pauli_site]
  simp

/-- On N qubits, P = ∏ Z_j anticommutes with c_j = (a_j + i b_j)/2. -/
lemma parity_annihilation (j : Fin N) :
    parity N * annihilation j = -(annihilation j * parity N) := by
  simp only [annihilation, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    parity_majoranaX, parity_majoranaY]
  module

/-- On N qubits, P = ∏ Z_j anticommutes with c_j† = (a_j − i b_j)/2. -/
lemma parity_creation (j : Fin N) :
    parity N * creation j = -(creation j * parity N) := by
  simp only [creation, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    parity_majoranaX, parity_majoranaY]
  module

private lemma parity_adjoint_anticommute (A : Operator N)
    (hA : parity N * A = -(A * parity N)) :
    parity N * A.conjTranspose = -(A.conjTranspose * parity N) := by
  have ha := congrArg Matrix.conjTranspose hA
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, parity_adjoint] at ha
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using eq_neg_iff_add_eq_zero.mp ha

variable [NeZero N]

/-- For N ≥ 1 and a unit-circle twist t, original spin parity anticommutes with
c̃_k = N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N) c_j. The sum uses j : ZMod N. -/
lemma parity_fourier (t : Circle) (k : ZMod N) :
    parity N * fourierAnnihilation t k = -(fourierAnnihilation t k * parity N) := by
  rw [fourierAnnihilation_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    siteAnnihilation, parity_annihilation, smul_neg, Finset.sum_neg_distrib]

/-- For N ≥ 1 and a unit-circle twist t, P = ∏ Z_j anticommutes with c̃_k†,
the conjugate transpose of the Fourier annihilation matrix. -/
lemma parity_fourierCreation (t : Circle) (k : ZMod N) :
    parity N * fourierCreation t k = -(fourierCreation t k * parity N) :=
  parity_adjoint_anticommute _ (parity_fourier t k)

/-- For N ≥ 1, real J,h and parity label q, put t_q = 1 for odd spin parity and exp(iπ/N)
for even parity, p(k) = −k or −k−1 respectively, λ_k = t_q exp(2πi k/N),
w_k = 2(h−J Re λ_k)+2iJ Im λ_k, u_k = cos(arg(w_k)/2) and v_k = sin(arg(w_k)/2).
The original spin parity P = ∏ Z_j anticommutes with γ_k = u_k c̃_k − i v_k c̃_p†.
Here c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j and c_j = (a_j + i b_j)/2.
The equality includes signed J,h, zero w_k and the negative-real-axis chart.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(28), p. 10; §3, (62), p. 15)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and the nonsingular chart (56). Original-spin-space
anticommutation, odd lengths, signed J,h and zero/negative-axis charts are derived here. -/
theorem parity_bogoliubov (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * bogoliubovAnnihilation J h odd k =
      -(bogoliubovAnnihilation J h odd k * parity N) := by
  simp only [bogoliubovAnnihilation, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    parity_fourier, parity_fourierCreation]
  module

/-- P = ∏ Z_j anticommutes with γ_k†, for the canonical Ising mode at real J,h and parity q. -/
lemma parity_bogoliubovCreation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * (bogoliubovAnnihilation J h odd k).conjTranspose =
      -((bogoliubovAnnihilation J h odd k).conjTranspose * parity N) :=
  parity_adjoint_anticommute _ (parity_bogoliubov J h odd k)

/-- Original spin parity commutes with n_k = γ_k†γ_k for real J,h and either parity label. -/
lemma parity_number (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Commute (parity N) (number J h odd k) := by
  change parity N * (_ * _) = (_ * _) * parity N
  rw [← Matrix.mul_assoc, parity_bogoliubovCreation, neg_mul, Matrix.mul_assoc,
    parity_bogoliubov, mul_neg, neg_neg, Matrix.mul_assoc]

/-- Original spin parity anticommutes with the canonical Majorana flip F_k = γ_k + γ_k†. -/
lemma parity_modeFlip (J h : ℝ) (odd : Bool) (k : ZMod N) :
    parity N * modeFlip J h odd k = -(modeFlip J h odd k * parity N) := by
  simp only [modeFlip, mul_add, add_mul, parity_bogoliubov, parity_bogoliubovCreation]
  module

/-- P commutes with the selected factor n_k for b=true and I−n_k for b=false. -/
lemma parity_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    Commute (parity N) (selected J h odd k b) := by
  cases b
  · change parity N * (1 - number J h odd k) = (1 - number J h odd k) * parity N
    simp only [mul_sub, sub_mul, mul_one, one_mul, (parity_number J h odd k).eq]
  · exact parity_number J h odd k

/-- P commutes with E_s(σ) = ∏_{k∈s} (n_k if σ_k=true, otherwise I−n_k). -/
lemma parity_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) : Commute (parity N) (occupationProjector J h odd s config) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [occupationProjector_empty]; exact Commute.one_right _
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config]
    exact (parity_selected J h odd k (config k)).mul_right ih

/-- The physical parity projection P_q commutes with every canonical occupation projection. -/
lemma parityProjector_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    Commute (parityProjector N odd) (occupationProjector J h odd s config) := by
  change parityProjector N odd * _ = _ * parityProjector N odd
  simp only [parityProjector, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    one_mul, mul_one, (parity_occupationProjector J h odd s config).eq]

/-! ## B. Physical occupation projections and the spin Hamiltonian -/

/-- For N ≥ 1, real J,h, spin parity q and σ : ZMod N → Bool, define Q_q(σ) = P_q E_q(σ)
on the original N-qubit computational space. Here P_q = (I−P)/2 for odd parity and
(I+P)/2 for even parity, P = ∏ Z_j, and E_q(σ) = ∏_k (γ_k†γ_k if σ_k=true,
otherwise I−γ_k†γ_k). The commuting product is over all k : ZMod N. -/
noncomputable def physicalStateProjector (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) : Operator N :=
  parityProjector N odd * occupationProjector J h odd Finset.univ config

/-- Q_q(σ) = P_q E_q(σ) is idempotent, including zero physical projections. -/
lemma physicalStateProjector_idempotent (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    physicalStateProjector J h odd config * physicalStateProjector J h odd config =
      physicalStateProjector J h odd config := by
  let P := parityProjector N odd
  let E := occupationProjector J h odd Finset.univ config
  have hc : Commute P E := parityProjector_occupationProjector J h odd Finset.univ config
  change (P * E) * (P * E) = P * E
  calc
    _ = P * (E * P) * E := by noncomm_ring
    _ = P * (P * E) * E := by rw [hc.eq.symm]
    _ = (P * P) * (E * E) := by noncomm_ring
    _ = P * E := by
      rw [show P * P = P from parity_projector_square N odd,
        show E * E = E from occupationProjector_idempotent J h odd Finset.univ config]

/-- Q_q(σ) = P_q E_q(σ) is Hermitian on the original computational space. -/
lemma physicalStateProjector_hermitian (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    (physicalStateProjector J h odd config).conjTranspose =
      physicalStateProjector J h odd config := by
  rw [physicalStateProjector, Matrix.conjTranspose_mul,
    occupationProjector_hermitian, parity_projector_adjoint]
  exact (parityProjector_occupationProjector J h odd Finset.univ config).eq.symm

/-- For N ≥ 1 and real J,h, the physical configuration projections satisfy ∑_σ Q_q(σ) = P_q.
Here σ ranges over ZMod N → Bool, E_q(σ) selects each canonical occupation and
Q_q(σ) = P_q E_q(σ) on the original spin space; zero projections remain in the sum.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and the nonsingular chart (56). This projected
configuration resolution, including odd lengths, signed J,h and singular charts, is derived here. -/
theorem physicalStateProjector_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, physicalStateProjector J h odd config) =
      parityProjector N odd := by
  simp only [physicalStateProjector, ← Finset.mul_sum, occupationProjector_sum, mul_one]

/-- For N = n+1 ≥ 2, real J,h, spin parity q and σ : ZMod N → Bool, H_spin Q_q(σ) =
E_q(σ) Q_q(σ), with E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k and
ε_k = 2√((h−J Re λ_k)²+J²(Im λ_k)²). Here λ_k = exp(2πi k/N) for odd parity and
exp((2k+1)πi/N) for even parity, and Q_q(σ) = P_q ∏_k (γ_k†γ_k if σ_k=true,
otherwise I−γ_k†γ_k). The original periodic Hamiltonian is
H_spin = −J(∑_{j=0}^{N−2} X_j X_(j+1)+X_(N−1) X_0)−h∑_j Z_j.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The source uses
even lengths, J > 0 and a nonsingular chart. Odd lengths, arbitrary real J,h and
zero/negative-axis charts are derived here. -/
theorem spinHamiltonian_physicalStateProjector (n : ℕ) (hn : 1 ≤ n) (J h : ℝ)
    (odd : Bool) (config : ZMod (n + 1) → Bool) :
    spinHamiltonian n J h * physicalStateProjector J h odd config =
      (occupationEnergy J h odd config : ℂ) • physicalStateProjector J h odd config := by
  simp only [physicalStateProjector]
  rw [← Matrix.mul_assoc, spin_hamiltonian_bogoliubov n hn J h odd, Matrix.mul_assoc,
    (parityProjector_occupationProjector J h odd Finset.univ config).eq,
    ← Matrix.mul_assoc, bogoliubovHamiltonian_occupationProjector, Matrix.smul_mul,
    (parityProjector_occupationProjector J h odd Finset.univ config).eq.symm]

/-- For N = n+1 ≥ 2 and real J,h, the original periodic spin Hamiltonian is
H_spin = ∑_σ E₀(σ) Q₀(σ) + ∑_σ E₁(σ) Q₁(σ). Here σ : ZMod N → Bool,
Q_q(σ) = P_q ∏_k (n_k if σ_k=true, otherwise I−n_k), P₀ = (I+∏ Z_j)/2,
P₁ = (I−∏ Z_j)/2 and n_k = γ_k†γ_k. The energies are
E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k, ε_k = 2√((h−J Re λ_k)²+J²(Im λ_k)²),
with λ_k = exp((2k+1)πi/N) for q=0 and exp(2πi k/N) for q=1.
Zero physical projections are included and equal energies retain their separate terms.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The source uses
even lengths, J > 0 and a nonsingular chart. The configuration projection resolution
and odd lengths, arbitrary real J,h and zero/negative-axis charts are derived here. -/
theorem spinHamiltonian_physical_resolution (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) :
    spinHamiltonian n J h =
      (∑ config : ZMod (n + 1) → Bool, (occupationEnergy J h false config : ℂ) •
        physicalStateProjector J h false config) +
      (∑ config : ZMod (n + 1) → Bool, (occupationEnergy J h true config : ℂ) •
        physicalStateProjector J h true config) := by
  calc
    _ = spinHamiltonian n J h *
        (parityProjector (n + 1) false + parityProjector (n + 1) true) := by
      rw [parity_projectors_add, mul_one]
    _ = spinHamiltonian n J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h false config) +
        spinHamiltonian n J h * (∑ config : ZMod (n + 1) → Bool,
          physicalStateProjector J h true config) := by
      rw [physicalStateProjector_sum, physicalStateProjector_sum, mul_add]
    _ = _ := by simp only [Finset.mul_sum, spinHamiltonian_physicalStateProjector n hn]

/-! ## C. Physical dimensions and traces -/

/-- The range of Q_q(σ) = P_q E_q(σ) is contained in the rank-one canonical range E_q(σ). -/
lemma physicalStateProjector_range_le (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    LinearMap.range (physicalStateProjector J h odd config).toLin' ≤
      LinearMap.range (occupationProjector J h odd Finset.univ config).toLin' := by
  let E := occupationProjector J h odd Finset.univ config
  let P := parityProjector N odd
  have hQ : physicalStateProjector J h odd config = E * P :=
    (parityProjector_occupationProjector J h odd Finset.univ config).eq
  have hm : (physicalStateProjector J h odd config).toLin' = E.toLin' * P.toLin' := by
    change Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) =
      Matrix.toLinAlgEquiv' E * Matrix.toLinAlgEquiv' P
    rw [← map_mul, hQ]
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨P.toLin' x, ?_⟩
  change (E.toLin' * P.toLin') x = (physicalStateProjector J h odd config).toLin' x
  rw [hm]

/-- For N ≥ 1, real J,h, spin parity q and σ : ZMod N → Bool, the complex dimension of the
range of Q_q(σ) = P_q E_q(σ) is zero or one. Here P_q = (I+(−1)^q∏ Z_j)/2 and
E_q(σ) = ∏_k (γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k) on the original spin space.
This statement does not yet identify which configurations have nonzero physical projection.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(33), pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and the nonsingular chart (56). The physical
configuration ranks, odd lengths, signed J,h and zero/negative-axis charts are derived here. -/
lemma physicalStateProjector_rank (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') = 0 ∨
      Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') = 1 := by
  have hl := Submodule.finrank_mono (physicalStateProjector_range_le J h odd config)
  rw [occupationProjector_full_rank] at hl
  omega

/-- For N ≥ 1, original spin parity P = ∏ Z_j has trace zero. -/
lemma parity_trace_zero : Matrix.trace (parity N) = 0 := by
  let j : Fin N := ⟨0, NeZero.pos N⟩
  have hm : spinX j * parity N * spinX j = -parity N := by
    calc
      _ = spinX j * (parity N * spinX j) := by rw [Matrix.mul_assoc]
      _ = spinX j * -(spinX j * parity N) := by rw [parity_spinX]
      _ = -(spinX j * spinX j * parity N) := by noncomm_ring
      _ = -parity N := by rw [spinX_square, one_mul]
  have ht : Matrix.trace (parity N) = -Matrix.trace (parity N) := by
    calc
      _ = Matrix.trace (spinX j * parity N * spinX j) := by
        rw [Matrix.trace_mul_cycle, spinX_square, one_mul]
      _ = -Matrix.trace (parity N) := by rw [hm, Matrix.trace_neg]
  linear_combination (1 / 2 : ℂ) * ht

/-- For N ≥ 1, either physical parity projector P_q = (I+(−1)^q∏ Z_j)/2 has trace 2^(N−1). -/
lemma parityProjector_trace (odd : Bool) :
    Matrix.trace (parityProjector N odd) = (2 : ℂ) ^ (N - 1) := by
  have ht : Matrix.trace (parityProjector N odd) = (1 / 2 : ℂ) * (2 : ℂ) ^ N := by
    cases odd <;>
      simp [parityProjector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
        parity_trace_zero, Basis, ZMod.card, Nat.cast_pow]
  rw [ht]
  have hN : N = N - 1 + 1 := by have hp := NeZero.pos N; omega
  conv_lhs => rw [hN, pow_succ]
  ring

/-- The trace of each physical projection equals its complex range dimension, cast to ℂ. -/
lemma physicalStateProjector_trace (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Matrix.trace (physicalStateProjector J h odd config) =
      (Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') : ℂ) := by
  have hi : IsIdempotentElem (physicalStateProjector J h odd config).toLin' := by
    change Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) *
      Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config) =
        Matrix.toLinAlgEquiv' (physicalStateProjector J h odd config)
    rw [← map_mul, physicalStateProjector_idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace (R := ℂ)
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht

/-- Summing tr(Q_q(σ)) over σ : ZMod N → Bool gives 2^(N−1) for either physical parity q. -/
lemma physicalStateProjector_trace_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, Matrix.trace (physicalStateProjector J h odd config)) =
      (2 : ℂ) ^ (N - 1) := by
  rw [← Matrix.trace_sum, physicalStateProjector_sum, parityProjector_trace]

/-- For N ≥ 1, real J,h and physical parity q, ∑_σ dimℂ range(Q_q(σ)) = 2^(N−1),
where σ : ZMod N → Bool, Q_q(σ) = P_q E_q(σ), P_q = (I+(−1)^q∏ Z_j)/2 and
E_q(σ) = ∏_k (γ_k†γ_k if σ_k=true, otherwise I−γ_k†γ_k). Each summand is zero or one.
The explicit configuration-parity rule and exceptional-mode vacuum sign are separate results.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, pp. 10–11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].
The source uses even lengths, J > 0 and the nonsingular chart (56). The original-spin
configuration count, odd lengths, signed J,h and zero/negative-axis charts are derived here. -/
lemma physicalStateProjector_total_rank (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool,
      Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin')) =
      2 ^ (N - 1) := by
  have ht := physicalStateProjector_trace_sum (N := N) J h odd
  simp only [physicalStateProjector_trace] at ht
  exact_mod_cast ht

end PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
