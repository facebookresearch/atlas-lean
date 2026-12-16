/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingCritical

/-!
# Actual critical quantum Ising transverse magnetization

## i. Overview

The observable is the original sum of Pauli Z matrices on the periodic N-spin
space, with Z = I − 2c†c. Its expectation is evaluated in a rank-one empty
Bogoliubov density matrix constructed from original spin operators.
At positive critical coupling h = J > 0, its chain average is
1/[N sin(π/(2N))] and tends to 2/π. For N ≥ 2 the same density attains the
global periodic-spin ground energy and satisfies a positive-semidefinite lower
bound. Odd lengths and the doubled two-site bond are included.

## ii. Key results

* `vacuum_fourier_occupation_trace`: actual Fourier occupation means.
* `vacuum_transverseSpin_trace`: total Pauli mean from Fourier Parseval.
* `critical_transverse_magnetization`: the exact finite chain average.
* `critical_ground_transverse_certificate`: an explicit physical ground density.
* `critical_transverse_magnetization_tendsto`: its thermodynamic 2/π limit.

## iii. Table of contents

* A. Empty-state matrices and actual occupation traces.
* B. Total transverse Pauli observable and critical evaluation.
* C. Physical periodic-spin ground density and thermodynamic limit.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21; §8, (230), p. 55)][mbeng2024quantumIsing].
The finite-chain evaluation is derived here from the actual occupation
resolution. The convention is Z = I − 2c†c, consistent with (230) and (234).
-/

@[expose] public section
open scoped BigOperators ComplexOrder
open PhyslibExt.CondensedMatter
open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov
  QuantumIsingOccupations QuantumIsingPhysicalParity QuantumIsingVacuumParity
  QuantumIsingPhysicalSelection QuantumIsingCritical

namespace PhyslibExt.CondensedMatter.QuantumIsingMagnetization

variable {N : ℕ} [NeZero N]

/-! ## A. Empty-state matrices and actual occupation traces -/

/-- For N ≥ 1, real couplings J and h and twist q, the rank-one empty
Bogoliubov occupation projector Q_q on the original N-qubit space.
It is the full product of I − γ†_k γ_k. Its physical-ground interpretation
is established below for q = false and h = J > 0; no ground-state assumption
is built into this definition.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
noncomputable def vacuum (J h : ℝ) (odd : Bool) : Operator N :=
  occupationProjector J h odd Finset.univ (fun _ => false)

/-- For N ≥ 1, any real J and h and either twist q, the actual empty
occupation projector satisfies tr(Q_q) = 1.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma vacuum_trace (J h : ℝ) (odd : Bool) :
    Matrix.trace (vacuum (N := N) J h odd) = 1 :=
  occupationProjector_full_trace J h odd (fun _ => false)

/-- For N ≥ 1, any real J and h and either twist q, the empty
occupation projector satisfies Q_q† = Q_q.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma vacuum_hermitian (J h : ℝ) (odd : Bool) :
    (vacuum (N := N) J h odd).conjTranspose = vacuum J h odd :=
  occupationProjector_hermitian J h odd Finset.univ (fun _ => false)

/-- For N ≥ 1, any real J and h, twist q and mode k,
the Bogoliubov number operator annihilates the empty projector: n_k Q_q = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma number_vacuum (J h : ℝ) (odd : Bool) (k : ZMod N) :
    number J h odd k * vacuum J h odd = 0 := by
  simpa only [vacuum, Bool.false_eq_true, ↓reduceIte] using
    number_occupationProjector J h odd Finset.univ k (Finset.mem_univ k) (fun _ => false)

/-- For N ≥ 1, any real J and h, twist q and mode k,
γ_k n_k = γ_k for n_k = γ†_k γ_k, by the concrete CAR and γ_k² = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma annihilator_number (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * number J h odd k =
      bogoliubovAnnihilation J h odd k := by
  let c := bogoliubovAnnihilation J h odd k
  have hz : number J h odd k * c = 0 := by
    dsimp [number, c]
    rw [Matrix.mul_assoc, bogoliubov_nilpotent, mul_zero]
  have hc := congrArg (fun A : Operator N => A * c) (bogoliubov_car J h odd k)
  rw [add_mul, one_mul] at hc
  change c * c.conjTranspose * c + number J h odd k * c = c at hc
  rw [hz, add_zero] at hc
  simpa only [number, Matrix.mul_assoc] using hc

/-- For N ≥ 1, any real J and h, twist q and mode k,
the actual Bogoliubov annihilation matrix satisfies γ_k Q_q = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma annihilator_vacuum (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * vacuum J h odd = 0 := by
  calc
    _ = bogoliubovAnnihilation J h odd k * (number J h odd k * vacuum J h odd) := by
      rw [← Matrix.mul_assoc, annihilator_number]
    _ = 0 := by rw [number_vacuum, mul_zero]

/-- For N ≥ 1, any real J and h, twist q and mode k,
the partner annihilator η_k also satisfies η_k Q_q = 0, with the
self-partner convention included.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma partner_vacuum (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovPartner J h odd k * vacuum J h odd = 0 := by
  have hc := annihilator_vacuum J h odd (partner odd k)
  rw [bogoliubov_at_partner] at hc
  split_ifs at hc <;> simpa using hc

/-- For N ≥ 1, any real J and h, twist q and mode k,
the actual empty projector satisfies Q_q γ†_k = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma vacuum_creation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    vacuum J h odd * (bogoliubovAnnihilation J h odd k).conjTranspose = 0 := by
  have hc := congrArg Matrix.conjTranspose (annihilator_vacuum J h odd k)
  simpa only [Matrix.conjTranspose_mul, vacuum_hermitian, Matrix.conjTranspose_zero] using hc

/-- For N ≥ 1, any real J and h, twist q and mode k,
the original Fourier annihilator is c̃_k = u_k γ_k + i v_k η†_k,
where u_k = mixingCos and v_k = mixingSin. This includes zero-energy
and self-partner modes under the existing mixing convention.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma inverse_bogoliubov (J h : ℝ) (odd : Bool) (k : ZMod N) :
    fourierAnnihilation (boundaryTwist N odd) k =
      (mixingCos J h odd k : ℂ) • bogoliubovAnnihilation J h odd k +
        (Complex.I * (mixingSin J h odd k : ℂ)) •
          (bogoliubovPartner J h odd k).conjTranspose := by
  have hn : (mixingCos J h odd k : ℂ) ^ 2 + (mixingSin J h odd k : ℂ) ^ 2 = 1 := by
    exact_mod_cast mixing_normalization J h odd k
  symm
  calc
    _ = ((mixingCos J h odd k : ℂ) ^ 2 + (mixingSin J h odd k : ℂ) ^ 2) •
        fourierAnnihilation (boundaryTwist N odd) k := by
      rw [bogoliubovAnnihilation, bogoliubov_partner_adjoint]
      simp only [smul_sub, smul_smul]
      match_scalars <;> ring_nf
      simp
    _ = _ := by rw [hn, one_smul]

/-- For N ≥ 1, any real J and h, twist q and mode k,
tr(γ†_k η†_k Q_q) = 0 in the actual empty-state density matrix.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma vacuum_pair_creation_trace (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Matrix.trace ((bogoliubovAnnihilation J h odd k).conjTranspose *
      (bogoliubovPartner J h odd k).conjTranspose * vacuum J h odd) = 0 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, vacuum_creation, zero_mul,
    Matrix.trace_zero]

/-- For N ≥ 1, any real J and h, twist q and mode k,
η_k η†_k Q_q = Q_q, using the partner CAR and η_k Q_q = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma partner_creation_vacuum (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovPartner J h odd k * (bogoliubovPartner J h odd k).conjTranspose *
      vacuum J h odd = vacuum J h odd := by
  have hc := congrArg (fun A : Operator N => A * vacuum J h odd)
    (bogoliubov_partner_car J h odd k)
  simp only [add_mul, one_mul] at hc
  rw [Matrix.mul_assoc (bogoliubovPartner J h odd k).conjTranspose,
    partner_vacuum, mul_zero, add_zero] at hc
  exact hc

/-- For N ≥ 1, any real J and h, twist q and mode k,
tr(c̃†_k c̃_k Q_q) = v_k² in the actual normalized empty-state projector.
The Fourier annihilator, its adjoint and Q_q are all original-spin matrices.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1.2, (82)–(83), p. 21)][mbeng2024quantumIsing].
The original-spin construction and identities are derived here from
the concrete CAR and occupation projectors. -/
lemma vacuum_fourier_occupation_trace (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Matrix.trace (fourierCreation (boundaryTwist N odd) k *
      fourierAnnihilation (boundaryTwist N odd) k * vacuum J h odd) =
        (mixingSin J h odd k : ℂ) ^ 2 := by
  rw [fourierCreation, inverse_bogoliubov J h odd k]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, map_mul,
    Complex.conj_ofReal, Complex.conj_I, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_add, Matrix.trace_smul]
  rw [Matrix.mul_assoc (bogoliubovAnnihilation J h odd k).conjTranspose,
    annihilator_vacuum, mul_zero, Matrix.trace_zero,
    Matrix.mul_assoc (bogoliubovPartner J h odd k), annihilator_vacuum,
    mul_zero, Matrix.trace_zero, vacuum_pair_creation_trace,
    partner_creation_vacuum, vacuum_trace]
  ring_nf
  simp

/-! ## B. Total transverse Pauli observable and critical evaluation -/

/-- For N ≥ 1, the original total transverse Pauli observable
Σ_j Z_j, using cyclic ZMod N labels. Bit 0 has Z = +1 and bit 1 has Z = −1.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
noncomputable def transverseSpin : Operator N :=
  ∑ j : ZMod N, spinZ ((ZMod.finEquiv N).symm j)

/-- For N ≥ 1, the original total transverse observable satisfies
Σ_j Z_j = N I − 2 Σ_j c†_j c_j as an equality of original-spin matrices.
In particular, the occupation-to-Pauli conversion retains the factor 2.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
lemma transverseSpin_occupation :
    transverseSpin (N := N) = (N : ℂ) • (1 : Operator N) -
      (2 : ℂ) • ∑ j : ZMod N, siteCreation j * siteAnnihilation j := by
  unfold transverseSpin
  have he (j : ZMod N) : spinZ ((ZMod.finEquiv N).symm j) =
      (1 : Operator N) - (2 : ℂ) • (siteCreation j * siteAnnihilation j) := by
    rw [siteCreation, siteAnnihilation, ← occupation]
    rw [occupation_eq, smul_smul]
    norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp [Nat.cast_smul_eq_nsmul]

/-- For N ≥ 1, any real J and h and twist q,
tr((Σ_j Z_j) Q_q) = Σ_k (u_k² − v_k²), obtained from Fourier Parseval
and the actual vacuum occupation traces. This is a total observable,
without a claim about translation invariance of individual-site means.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
lemma vacuum_transverseSpin_trace (J h : ℝ) (odd : Bool) :
    Matrix.trace (transverseSpin * vacuum (N := N) J h odd) =
      ∑ k : ZMod N, ((mixingCos J h odd k : ℂ) ^ 2 -
        (mixingSin J h odd k : ℂ) ^ 2) := by
  rw [transverseSpin_occupation, ← total_occupation_fourier (boundaryTwist N odd),
    sub_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_sub, Matrix.trace_smul, vacuum_trace, Matrix.trace_smul,
    Matrix.trace_sum]
  simp_rw [vacuum_fourier_occupation_trace]
  have he (k : ZMod N) : (mixingCos J h odd k : ℂ) ^ 2 -
      (mixingSin J h odd k : ℂ) ^ 2 = 1 - 2 * (mixingSin J h odd k : ℂ) ^ 2 := by
    have hn : (mixingCos J h odd k : ℂ) ^ 2 + (mixingSin J h odd k : ℂ) ^ 2 = 1 := by
      exact_mod_cast mixing_normalization J h odd k
    linear_combination hn
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- For N ≥ 1 and every mode k, the antiperiodic half-momentum
t_k = π k.val/N + π/(2N) lies strictly between 0 and π, hence sin(t_k) > 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1, (66)–(74), pp. 17–19; (78), p. 20)][mbeng2024quantumIsing],
for the critical momentum and vacuum conventions.
The finite original-spin identity is derived here; odd lengths are included. -/
lemma critical_halfMomentum_sin_pos (k : ZMod N) :
    0 < Real.sin (halfMomentum false k) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hN
  have he : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hN.ne'
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_iff.mpr k.val_lt
  have ha : halfAngle N = Real.pi / (N : ℝ) / 2 := by unfold halfAngle; ring
  apply Real.sin_pos_of_pos_of_lt_pi
  · dsimp [halfMomentum]
    exact add_pos_of_nonneg_of_pos (by positivity) halfAngle_pos
  · dsimp [halfMomentum]
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hk hs.le]

/-- For N ≥ 1, positive J, h = J and every antiperiodic mode k,
u_k² − v_k² = sin(t_k), with t_k = π k.val/N + π/(2N).
Positivity of J avoids the zero-energy mixing convention.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1, (66)–(74), pp. 17–19; (78), p. 20)][mbeng2024quantumIsing],
for the critical momentum and vacuum conventions.
The finite original-spin identity is derived here; odd lengths are included. -/
lemma mixing_difference_critical (J : ℝ) (hJ : 0 < J) (k : ZMod N) :
    mixingCos J J false k ^ 2 - mixingSin J J false k ^ 2 =
      Real.sin (halfMomentum false k) := by
  apply mul_left_cancel₀ (show 4 * J * Real.sin (halfMomentum false k) ≠ 0 by
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) hJ) (critical_halfMomentum_sin_pos k)))
  calc
    _ = (bandVector J J false k).re := by
      simpa only [bandEnergy_critical J hJ.le] using energy_cos_coordinate J J false k
    _ = _ := by
      simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, modePhase_re, Real.cos_two_mul_eq_one_sub]
      ring

/-- For N ≥ 1, positive J and h = J, the actual antiperiodic
empty-state density has total transverse-spin mean
tr((Σ_j Z_j) Q_0) = 1/sin(π/(2N)).
The physical periodic-spin ground interpretation is proved for N ≥ 2 below.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
lemma critical_transverseSpin_trace (J : ℝ) (hJ : 0 < J) :
    Matrix.trace (transverseSpin * vacuum (N := N) J J false) =
      ((1 / Real.sin (halfAngle N) : ℝ) : ℂ) := by
  rw [vacuum_transverseSpin_trace]
  calc
    _ = ∑ k : ZMod N, ((Real.sin (halfMomentum false k) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact_mod_cast mixing_difference_critical J hJ k
    _ = ((∑ k : ZMod N, Real.sin (halfMomentum false k) : ℝ) : ℂ) := by
      push_cast
      rfl
    _ = _ := by rw [halfMomentum_sine_sum]; simp

/-- For N ≥ 1, positive J and h = J, the actual normalized
chain-average transverse Pauli mean is
Re(tr((Σ_j Z_j) Q_0))/N = 1/[N sin(π/(2N))].
This divides the total observable by N; it does not assume a
single-site translation-invariance theorem. J = 0 is excluded.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
theorem critical_transverse_magnetization (J : ℝ) (hJ : 0 < J) :
    (Matrix.trace (transverseSpin * vacuum (N := N) J J false)).re / N =
      1 / ((N : ℝ) * Real.sin (halfAngle N)) := by
  rw [critical_transverseSpin_trace J hJ, Complex.ofReal_re]
  ring

/-! ## C. Physical periodic-spin ground density and thermodynamic limit -/

/-- For N ≥ 1 and h = J ≥ 0, the antiperiodic empty projector
equals the physical even occupation projector. This equality includes J = 0
and does not assert the positive-coupling magnetization formula there.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§3.1, (66)–(74), pp. 17–19; (78), p. 20)][mbeng2024quantumIsing],
for the critical momentum and vacuum conventions.
The finite original-spin identity is derived here; odd lengths are included. -/
lemma critical_vacuum_physical (J : ℝ) (hJ : 0 ≤ J) :
    physicalStateProjector (N := N) J J false (fun _ => false) = vacuum J J false := by
  classical
  have hp : physicalConfiguration (N := N) J J false (fun _ => false) := by
    rw [physicalConfiguration_critical J hJ]
    simp [occupationCount]
  simp only [physicalStateProjector_eq_ite, hp, ↓reduceIte, vacuum]

/-- For n ≥ 1, N = n + 1 ≥ 2 and h = J > 0, there is an actual
physical even density Q with Q ≠ 0, tr(Q) = 1, Q² = Q and Q† = Q,
P_even Q = Q, H Q = E_NS Q and H − E_NS I positive semidefinite,
where H = −J Σ_j X_j X_(j+1) − J Σ_j Z_j and
E_NS = −2J/sin(π/(2N)). Its transverse chain average is
Re(tr((Σ_j Z_j) Q))/N = 1/[N sin(π/(2N))].
The periodic closing bond, both directed N = 2 bonds and odd lengths
are retained. The density is constructed, without assuming a spectrum or mean.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
lemma critical_ground_transverse_certificate (n : ℕ) (hn : 1 ≤ n)
    (J : ℝ) (hJ : 0 < J) :
    ∃ Q : Operator (n + 1), Q ≠ 0 ∧ Matrix.trace Q = 1 ∧ Q * Q = Q ∧
      Q.IsHermitian ∧ parityProjector (n + 1) false * Q = Q ∧
      spinHamiltonian n J J * Q =
        ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) • Q ∧
      (spinHamiltonian n J J -
        ((-(2 * J / Real.sin (halfAngle (n + 1))) : ℝ) : ℂ) •
          (1 : Operator (n + 1))).PosSemidef ∧
      (Matrix.trace (transverseSpin * Q)).re / (n + 1 : ℕ) =
        1 / (((n + 1 : ℕ) : ℝ) * Real.sin (halfAngle (n + 1))) := by
  refine ⟨vacuum J J false, ?_, vacuum_trace J J false,
    occupationProjector_idempotent J J false Finset.univ (fun _ => false),
    vacuum_hermitian J J false, ?_, ?_,
    critical_spin_ground_posSemidef n hn J hJ.le,
    critical_transverse_magnetization J hJ⟩
  · rw [← critical_vacuum_physical J hJ.le]
    exact critical_even_vacuum_nonzero J hJ.le
  · rw [← critical_vacuum_physical J hJ.le]
    exact parityProjector_physicalStateProjector J J false (fun _ => false)
  · rw [← critical_vacuum_physical J hJ.le]
    have he := spinHamiltonian_physicalStateProjector n hn J J false (fun _ => false)
    rw [emptyEnergy_critical J hJ.le false] at he
    simpa using he

/-- For fixed J > 0 and h = J, the actual antiperiodic empty-state
chain-average transverse Pauli means along N = n + 1 tend to 2/π.
Every N ≥ 2 term has the physical periodic-spin ground certificate above;
the N = 1 initial term uses only the canonical empty-projector formula.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (arXiv:2009.09208v2,
§8, (230), p. 55)][mbeng2024quantumIsing], for the transverse-spin convention.
The finite-chain formula is derived here on the original spin space. -/
theorem critical_transverse_magnetization_tendsto (J : ℝ) (hJ : 0 < J) :
    Filter.Tendsto (fun n : ℕ =>
      (Matrix.trace (transverseSpin * vacuum (N := n + 1) J J false)).re / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (2 / Real.pi)) := by
  have ht := (critical_ground_energy_density_tendsto J hJ.le).div_const (-2 * J)
  have hi (n : ℕ) :
      (Matrix.trace (transverseSpin * vacuum (N := n + 1) J J false)).re / (n + 1 : ℕ) =
        (occupationEnergy (N := n + 1) J J false (fun _ => false) / (n + 1 : ℕ)) /
          (-2 * J) := by
    rw [critical_transverse_magnetization J hJ, emptyEnergy_critical J hJ.le false]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs0 := ne_of_gt (sin_halfAngle_pos (N := n + 1))
    field_simp [hn0, hs0, hJ.ne']
  have hl : (-4 * J / Real.pi) / (-2 * J) = 2 / Real.pi := by
    field_simp [hJ.ne', Real.pi_ne_zero]
    ring
  rw [hl] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun n => (hi n).symm)

end PhyslibExt.CondensedMatter.QuantumIsingMagnetization

end
