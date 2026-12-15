/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic.Module

/-!
# Bogoliubov operators of the quantum Ising chain

## i. Overview

The operators act on the original finite-qubit computational basis. Each pair
of opposite Fourier momenta admits a canonical mixing of annihilation and
creation. Half of the argument of its complex band vector supplies normalized
coefficients, including zero energy and the negative-real-axis chart.

## ii. Main results

* `mixing_normalization`: the Bogoliubov coefficients are normalized.
* `energy_cos_coordinate`, `energy_sin_coordinate`: the coefficients recover
  both coordinates of the physical band vector, without nonzero hypotheses.
* `bandEnergy_eq`: the Ising dispersion for arbitrary signed coupling and field.
* `bogoliubov_all_car`, `bogoliubov_all_anticommute`, `bogoliubov_all_creation_car`:
  all canonical CAR on the original finite-qubit space, including self-inverse momenta.
* `paired_occupation_energy`: the actual opposite-momentum energy in canonical occupations.
* `spin_hamiltonian_bogoliubov`: the complete actual spin Hamiltonian has the canonical
  occupation form after projection to either physical parity sector, for every `N ≥ 2`.

No nonzero-energy, distinct-momentum or even-length hypothesis is needed for the
canonical operators. The one-site physical self-bond is covered separately by the
Fourier dependency. Physical parity state counts, many-body energy multiplicities
and thermal traces remain further results.

## iii. Table of contents

* A. Physical band energy and normalized mixing coefficients.
* B. Actual Fourier-mode Bogoliubov operators.
* C. Canonical CAR, exceptional momenta and physical dispersion.
* D. Complete Hamiltonian reconstruction and physical parity.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (48)–(64), pp. 14–15)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingBogoliubov

open QuantumIsingJordanWigner QuantumIsingFourier

variable {N : ℕ} [NeZero N]

/-! ## A. Physical band energy and normalized mixing coefficients -/

/-- The physical band vector, valid for arbitrary real coupling and field. -/
noncomputable def bandVector (J h : ℝ) (odd : Bool) (k : ZMod N) : ℂ :=
  (2 * (h - J * (modePhase odd k).re) : ℝ) +
    (2 * J * (modePhase odd k).im : ℝ) * Complex.I

/-- The nonnegative Bogoliubov energy of an actual Fourier mode.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (55), p. 15)][mbeng2024quantumIsing]. -/
noncomputable def bandEnergy (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  ‖bandVector J h odd k‖

/-- The real annihilation coefficient in the half-argument chart. -/
noncomputable def mixingCos (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.cos ((bandVector J h odd k).arg / 2)

/-- The real coefficient of the imaginary creation amplitude. -/
noncomputable def mixingSin (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.sin ((bandVector J h odd k).arg / 2)

/-- Normalization holds at every band vector, including zero. -/
theorem mixing_normalization (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd k ^ 2 + mixingSin J h odd k ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- The energy recovers the diagonal coordinate without excluding a singular chart. -/
theorem energy_cos_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k *
      (mixingCos J h odd k ^ 2 - mixingSin J h odd k ^ 2) =
        (bandVector J h odd k).re := by
  let w := bandVector J h odd k
  change ‖w‖ * (Real.cos (w.arg / 2) ^ 2 - Real.sin (w.arg / 2) ^ 2) = w.re
  calc
    _ = ‖w‖ * Real.cos w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      conv_rhs => rw [ha, Real.cos_add]
      ring
    _ = _ := Complex.norm_mul_cos_arg w

/-- The energy recovers the pairing coordinate, also at zero energy. -/
theorem energy_sin_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k * (2 * mixingCos J h odd k * mixingSin J h odd k) =
      (bandVector J h odd k).im := by
  let w := bandVector J h odd k
  change ‖w‖ * (2 * Real.cos (w.arg / 2) * Real.sin (w.arg / 2)) = w.im
  calc
    _ = ‖w‖ * Real.sin w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      conv_rhs => rw [ha, Real.sin_add]
      ring
    _ = _ := Complex.norm_mul_sin_arg w

/-- The physical band energy is nonnegative, including degenerate modes. -/
theorem bandEnergy_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N) :
    0 ≤ bandEnergy J h odd k := norm_nonneg _

/-! ## B. Actual Fourier-mode Bogoliubov operators -/

/-- The first canonical operator of an opposite-momentum pair on the original qubit space. -/
noncomputable def bogoliubovAnnihilation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Operator N :=
  (mixingCos J h odd k : ℂ) • fourierAnnihilation (boundaryTwist N odd) k -
    (Complex.I * (mixingSin J h odd k : ℂ)) •
      fourierCreation (boundaryTwist N odd) (partner odd k)

/-- The second canonical operator, using the same coefficients for the chosen pair. -/
noncomputable def bogoliubovPartner (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  (mixingCos J h odd k : ℂ) •
    fourierAnnihilation (boundaryTwist N odd) (partner odd k) +
    (Complex.I * (mixingSin J h odd k : ℂ)) • fourierCreation (boundaryTwist N odd) k

/-- The actual adjoint of the first Bogoliubov operator. -/
lemma bogoliubov_adjoint (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose =
      (mixingCos J h odd k : ℂ) • fourierCreation (boundaryTwist N odd) k +
        (Complex.I * (mixingSin J h odd k : ℂ)) •
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) := by
  simp only [bogoliubovAnnihilation, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    fourierCreation, Matrix.conjTranspose_conjTranspose]
  module

omit [NeZero N] in
/-- Bilinearity of the anticommutator of two two-term operator combinations. -/
private lemma two_term_anticommutator (A B C D : Operator N) (a b c d : ℂ) :
    (a • A + b • B) * (c • C + d • D) + (c • C + d • D) * (a • A + b • B) =
      (a * c) • (A * C + C * A) + (a * d) • (A * D + D * A) +
        (b * c) • (B * C + C * B) + (b * d) • (B * D + D * B) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

/-- The first actual Bogoliubov operator has the canonical adjoint anticommutator. -/
theorem bogoliubov_car (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * (bogoliubovAnnihilation J h odd k).conjTranspose +
      (bogoliubovAnnihilation J h odd k).conjTranspose *
        bogoliubovAnnihilation J h odd k = 1 := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hp : fourierCreation q p * fourierAnnihilation q p +
      fourierAnnihilation q p * fourierCreation q p = (1 : Operator N) := by
    simpa only [ite_true, add_comm] using fourier_annihilation_creation_car q p p
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hv : (-(Complex.I * v)) * (Complex.I * v) = v ^ 2 := by
    calc
      _ = -(Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_adjoint, bogoliubovAnnihilation]
  simp only [sub_eq_add_neg, ← neg_smul]
  change (u • fourierAnnihilation q k + (-(Complex.I * v)) • fourierCreation q p) *
      (u • fourierCreation q k + (Complex.I * v) • fourierAnnihilation q p) +
    (u • fourierCreation q k + (Complex.I * v) • fourierAnnihilation q p) *
      (u • fourierAnnihilation q k + (-(Complex.I * v)) • fourierCreation q p) = 1
  rw [two_term_anticommutator, fourier_annihilation_creation_car,
    fourier_annihilation_car, fourier_creation_car, hp, hv]
  simp only [ite_true, smul_zero, add_zero, ← add_smul, ← pow_two, hn, one_smul]

/-- The actual adjoint of the second Bogoliubov operator. -/
lemma bogoliubov_partner_adjoint (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovPartner J h odd k).conjTranspose =
      (mixingCos J h odd k : ℂ) •
        fourierCreation (boundaryTwist N odd) (partner odd k) -
          (Complex.I * (mixingSin J h odd k : ℂ)) •
            fourierAnnihilation (boundaryTwist N odd) k := by
  simp only [bogoliubovPartner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    fourierCreation, Matrix.conjTranspose_conjTranspose]
  module

/-- The second actual Bogoliubov operator also has canonical normalization. -/
theorem bogoliubov_partner_car (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovPartner J h odd k * (bogoliubovPartner J h odd k).conjTranspose +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k = 1 := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hk : fourierCreation q k * fourierAnnihilation q k +
      fourierAnnihilation q k * fourierCreation q k = (1 : Operator N) := by
    simpa only [ite_true, add_comm] using fourier_annihilation_creation_car q k k
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hv : (Complex.I * v) * (-(Complex.I * v)) = v ^ 2 := by
    calc
      _ = -(Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_partner_adjoint, bogoliubovPartner]
  simp only [sub_eq_add_neg, ← neg_smul]
  change (u • fourierAnnihilation q p + (Complex.I * v) • fourierCreation q k) *
      (u • fourierCreation q p + (-(Complex.I * v)) • fourierAnnihilation q k) +
    (u • fourierCreation q p + (-(Complex.I * v)) • fourierAnnihilation q k) *
      (u • fourierAnnihilation q p + (Complex.I * v) • fourierCreation q k) = 1
  rw [two_term_anticommutator, fourier_annihilation_creation_car,
    fourier_annihilation_car, fourier_creation_car, hk, hv]
  simp only [ite_true, smul_zero, add_zero, ← add_smul, ← pow_two, hn, one_smul]

/-- Creation-annihilation CAR with creation written first. -/
private lemma creation_annihilation_car (q : Circle) (k l : ZMod N) :
    fourierCreation q k * fourierAnnihilation q l +
      fourierAnnihilation q l * fourierCreation q k =
        if k = l then (1 : Operator N) else 0 := by
  simpa only [add_comm, eq_comm] using fourier_annihilation_creation_car q l k

/-- Opposite, distinct canonical modes have zero off-diagonal adjoint CAR. -/
theorem bogoliubov_pair_car (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : k ≠ partner odd k) :
    bogoliubovAnnihilation J h odd k * (bogoliubovPartner J h odd k).conjTranspose +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k = 0 := by
  rw [bogoliubov_partner_adjoint, bogoliubovAnnihilation]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [two_term_anticommutator]
  simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
    fourier_creation_car, creation_annihilation_car, hk, Ne.symm hk, ite_false,
    smul_zero, add_zero]

/-- The two paired annihilation operators anticommute. -/
theorem bogoliubov_pair_anticommute (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovPartner J h odd k +
      bogoliubovPartner J h odd k * bogoliubovAnnihilation J h odd k = 0 := by
  rw [bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [two_term_anticommutator]
  simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
    fourier_creation_car, creation_annihilation_car, ite_true, smul_zero, zero_add,
    add_zero]
  module

/-- The physical opposite-momentum contribution, expressed with the actual Fourier matrices.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (46)–(48), pp. 13–14)][mbeng2024quantumIsing]. -/
noncomputable def pairedHamiltonian (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  ((bandVector J h odd k).re : ℂ) •
    (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
      fourierCreation (boundaryTwist N odd) (partner odd k) *
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
    (Complex.I * ((bandVector J h odd k).im : ℂ)) •
      (fourierCreation (boundaryTwist N odd) k *
        fourierCreation (boundaryTwist N odd) (partner odd k) -
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) *
          fourierAnnihilation (boundaryTwist N odd) k)

/-- The actual Bogoliubov occupations in the original Fourier matrices. -/
private lemma bogoliubov_occupation_expansion (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k - 1 =
    ((mixingCos J h odd k : ℂ) ^ 2 - (mixingSin J h odd k : ℂ) ^ 2) •
      (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
        fourierCreation (boundaryTwist N odd) (partner odd k) *
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
      (2 * Complex.I * (mixingCos J h odd k : ℂ) * (mixingSin J h odd k : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k *
          fourierCreation (boundaryTwist N odd) (partner odd k) -
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) *
            fourierAnnihilation (boundaryTwist N odd) k) := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hkk : fourierAnnihilation q k * fourierCreation q k =
      (1 : Operator N) - fourierCreation q k * fourierAnnihilation q k := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q k k
  have hpp : fourierAnnihilation q p * fourierCreation q p =
      (1 : Operator N) - fourierCreation q p * fourierAnnihilation q p := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q p p
  have hcc : fourierCreation q p * fourierCreation q k =
      -(fourierCreation q k * fourierCreation q p) :=
    eq_neg_of_add_eq_zero_left (fourier_creation_car q p k)
  have haa : fourierAnnihilation q k * fourierAnnihilation q p =
      -(fourierAnnihilation q p * fourierAnnihilation q k) :=
    eq_neg_of_add_eq_zero_left (fourier_annihilation_car q k p)
  have hv : (Complex.I * v) * (Complex.I * v) = -(v ^ 2) := by
    calc
      _ = (Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_adjoint, bogoliubov_partner_adjoint,
    bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  change _ = (u ^ 2 - v ^ 2) •
      (fourierCreation q k * fourierAnnihilation q k +
        fourierCreation q p * fourierAnnihilation q p - 1) -
      (2 * Complex.I * u * v) •
        (fourierCreation q k * fourierCreation q p -
          fourierAnnihilation q p * fourierAnnihilation q k)
  calc
    _ = (u ^ 2 - v ^ 2) •
        (fourierCreation q k * fourierAnnihilation q k +
          fourierCreation q p * fourierAnnihilation q p - 1) -
        (2 * Complex.I * u * v) •
          (fourierCreation q k * fourierCreation q p -
            fourierAnnihilation q p * fourierAnnihilation q k) +
        (u ^ 2 + v ^ 2 - 1) • (1 : Operator N) := by
      dsimp only [u, v, q, p] at hv hkk hpp hcc haa ⊢
      simp only [hv, hkk, hpp, hcc, haa]
      module
    _ = _ := by rw [hn, sub_self, zero_smul, add_zero]

/-- Actual Bogoliubov occupation energy, with no nonzero-energy or chart hypothesis.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. -/
theorem paired_occupation_energy (J h : ℝ) (odd : Bool) (k : ZMod N) :
    pairedHamiltonian J h odd k = (bandEnergy J h odd k : ℂ) •
      ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k +
        (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k - 1) := by
  rw [pairedHamiltonian, bogoliubov_occupation_expansion]
  simp only [smul_sub, smul_smul]
  have hz : (bandEnergy J h odd k : ℂ) *
      ((mixingCos J h odd k : ℂ) ^ 2 - (mixingSin J h odd k : ℂ) ^ 2) =
        ((bandVector J h odd k).re : ℂ) := by
    exact_mod_cast energy_cos_coordinate J h odd k
  have hy : (bandEnergy J h odd k : ℂ) *
      (2 * Complex.I * (mixingCos J h odd k : ℂ) * (mixingSin J h odd k : ℂ)) =
        Complex.I * ((bandVector J h odd k).im : ℂ) := by
    have he := congrArg (fun x : ℝ => (x : ℂ)) (energy_sin_coordinate J h odd k)
    push_cast at he
    linear_combination Complex.I * he
  rw [hz, hy]

/-! ## C. Canonical CAR, exceptional momenta and physical dispersion -/

/-- Every physical momentum has a unit translation phase. -/
lemma modePhase_norm (odd : Bool) (k : ZMod N) : ‖modePhase odd k‖ = 1 := by
  have hc : ‖ZMod.stdAddChar k‖ = 1 := Circle.norm_coe (ZMod.toCircle k)
  rw [modePhase, norm_mul, Circle.norm_coe, hc, one_mul]

/-- The partner band vector is its complex conjugate. -/
lemma bandVector_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandVector J h odd (partner odd k) = starRingEnd ℂ (bandVector J h odd k) := by
  have hp : modePhase odd (partner odd k) = starRingEnd ℂ (modePhase odd k) := by
    rw [modePhase_partner, Complex.inv_eq_conj (modePhase_norm odd k)]
  apply Complex.ext <;> simp [bandVector, hp]

/-- Opposite momenta have the same physical band energy. -/
lemma bandEnergy_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd (partner odd k) = bandEnergy J h odd k := by
  simp only [bandEnergy, bandVector_partner, Complex.norm_conj]

/-- The real mixing coefficient is unchanged at the partner momentum. -/
lemma mixingCos_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd (partner odd k) = mixingCos J h odd k := by
  simp only [mixingCos, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · rw [ha]
  · simp only [neg_div, Real.cos_neg]

/-- Pairing amplitudes cancel canonically, also on the negative-real-axis chart. -/
lemma mixing_pair_cancellation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd k *
      (mixingSin J h odd k + mixingSin J h odd (partner odd k)) = 0 := by
  simp only [mixingCos, mixingSin, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · simp only [ha, Real.cos_pi_div_two, zero_mul]
  · simp only [neg_div, Real.sin_neg, add_neg_cancel, mul_zero]

/-- The actual Bogoliubov operators satisfy adjoint CAR across all momentum labels. -/
theorem bogoliubov_all_car (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    bogoliubovAnnihilation J h odd k * (bogoliubovAnnihilation J h odd l).conjTranspose +
      (bogoliubovAnnihilation J h odd l).conjTranspose * bogoliubovAnnihilation J h odd k =
        if k = l then (1 : Operator N) else 0 := by
  by_cases hk : k = l
  · subst l
    simpa only [ite_true] using bogoliubov_car J h odd k
  · have hp : partner odd k ≠ partner odd l := by
      intro he
      have hv := congrArg (partner odd) he
      simp only [partner_partner] at hv
      exact hk hv
    rw [bogoliubov_adjoint, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
      fourier_creation_car, creation_annihilation_car, hk, hp, ite_false,
      smul_zero, add_zero]

/-- Actual canonical Bogoliubov annihilation matrices anticommute for all labels. -/
theorem bogoliubov_all_anticommute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd l +
      bogoliubovAnnihilation J h odd l * bogoliubovAnnihilation J h odd k = 0 := by
  by_cases hk : k = partner odd l
  · have hl : l = partner odd k := by
      simpa only [partner_partner] using congrArg (partner odd) hk.symm
    subst l
    have hx : (mixingCos J h odd k : ℂ) *
        ((mixingSin J h odd k : ℂ) + (mixingSin J h odd (partner odd k) : ℂ)) = 0 := by
      exact_mod_cast mixing_pair_cancellation J h odd k
    rw [bogoliubovAnnihilation, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [partner_partner, mixingCos_partner, fourier_annihilation_creation_car,
      fourier_annihilation_car, fourier_creation_car, creation_annihilation_car,
      ite_true, smul_zero, zero_add, add_zero]
    calc
      _ = -(Complex.I * ((mixingCos J h odd k : ℂ) *
          ((mixingSin J h odd k : ℂ) +
            (mixingSin J h odd (partner odd k) : ℂ)))) • (1 : Operator N) := by module
      _ = 0 := by rw [hx, mul_zero, neg_zero, zero_smul]
  · have hp : partner odd k ≠ l := by
      intro he
      apply hk
      simpa only [partner_partner] using congrArg (partner odd) he
    rw [bogoliubovAnnihilation, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
      fourier_creation_car, creation_annihilation_car, hk, hp, ite_false,
      smul_zero, add_zero]

/-- The corresponding actual Bogoliubov creation matrices also anticommute. -/
theorem bogoliubov_all_creation_car (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose *
        (bogoliubovAnnihilation J h odd l).conjTranspose +
      (bogoliubovAnnihilation J h odd l).conjTranspose *
        (bogoliubovAnnihilation J h odd k).conjTranspose = 0 := by
  have he := congrArg Matrix.conjTranspose (bogoliubov_all_anticommute J h odd k l)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero, add_comm] using he

/-- Choosing the partner chart changes at most the phase of the second paired operator. -/
lemma bogoliubov_at_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd (partner odd k) =
      if (bandVector J h odd k).arg = Real.pi then -bogoliubovPartner J h odd k
      else bogoliubovPartner J h odd k := by
  simp only [bogoliubovAnnihilation, bogoliubovPartner, mixingCos, mixingSin,
    partner_partner, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · simp only [ha, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, mul_one, zero_sub, zero_add]
  · simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    module

/-- Partner chart phases leave the physical occupation unchanged. -/
lemma bogoliubov_partner_occupation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k =
      (bogoliubovAnnihilation J h odd (partner odd k)).conjTranspose *
        bogoliubovAnnihilation J h odd (partner odd k) := by
  rw [bogoliubov_at_partner]
  split_ifs <;> simp only [Matrix.conjTranspose_neg, neg_mul_neg]

/-- The squared energy is the signed-coupling Ising dispersion polynomial. -/
theorem bandEnergy_sq (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k ^ 2 =
      4 * ((h - J * (modePhase odd k).re) ^ 2 + J ^ 2 * (modePhase odd k).im ^ 2) := by
  rw [bandEnergy, Complex.sq_norm, Complex.normSq_apply]
  simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add, mul_one]
  ring

/-- The physical dispersion is valid for arbitrary signed coupling, including zero energy. -/
theorem bandEnergy_eq (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k =
      2 * Real.sqrt ((h - J * (modePhase odd k).re) ^ 2 + J ^ 2 * (modePhase odd k).im ^ 2) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = Real.sqrt (bandEnergy J h odd k ^ 2) :=
      (Real.sqrt_sq (bandEnergy_nonneg J h odd k)).symm
    _ = _ := by rw [bandEnergy_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

/-- Pauli exclusion for every actual canonical Bogoliubov mode, including self-inverse momenta. -/
theorem bogoliubov_nilpotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd k = 0 := by
  have hc := bogoliubov_all_anticommute J h odd k k
  have he : (2 : ℂ) •
      (bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd k) = 0 := by
    simpa only [two_smul] using hc
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- Reindexing a finite sum by the involution of opposite physical momenta. -/
private lemma sum_partner {V : Type*} [AddCommMonoid V] (odd : Bool) (f : ZMod N → V) :
    ∑ k : ZMod N, f (partner odd k) = ∑ k : ZMod N, f k := by
  let e : ZMod N ≃ ZMod N :=
    ⟨partner odd, partner odd, partner_partner odd, partner_partner odd⟩
  exact Equiv.sum_comp e f

/-- The translation phases sum to zero for every chain with at least two sites. -/
lemma sum_modePhase (hN : 2 ≤ N) (odd : Bool) :
    ∑ k : ZMod N, modePhase odd k = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hc : ∑ k : ZMod N, ZMod.stdAddChar k = 0 := by
    simpa only [sub_zero, mul_one, zero_ne_one, ite_false] using
      character_orthogonality (0 : ZMod N) (1 : ZMod N)
  simp only [modePhase, ← Finset.mul_sum, hc, mul_zero]

/-- The real translation phases also sum to zero, fixing the energy constant. -/
lemma sum_modePhase_re (hN : 2 ≤ N) (odd : Bool) :
    ∑ k : ZMod N, (modePhase odd k).re = 0 := by
  simpa only [Complex.re_sum, Complex.zero_re] using
    congrArg Complex.re (sum_modePhase hN odd)

/-! ## D. Complete Hamiltonian reconstruction and physical parity -/

/-- Opposite momenta have conjugate phases. -/
private lemma modePhase_partner_conj (odd : Bool) (k : ZMod N) :
    modePhase odd (partner odd k) = starRingEnd ℂ (modePhase odd k) := by
  rw [modePhase_partner, Complex.inv_eq_conj (modePhase_norm odd k)]

/-- The momentum bond resolved into its real and imaginary translation amplitudes. -/
private lemma momentumBond_cartesian (odd : Bool) (k : ZMod N) :
    momentumBond odd k =
      ((modePhase odd k).re : ℂ) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) k *
            fourierCreation (boundaryTwist N odd) (partner odd k)) +
      (Complex.I * ((modePhase odd k).im : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) k *
            fourierCreation (boundaryTwist N odd) (partner odd k)) := by
  have hp : modePhase odd k =
      ((modePhase odd k).re : ℂ) + Complex.I * ((modePhase odd k).im : ℂ) := by
    apply Complex.ext <;> simp
  unfold momentumBond
  conv_lhs => rw [hp, add_smul]

/-- A paired energy is the two physical bond contributions plus their constant shift. -/
lemma paired_hamiltonian_bonds (J h : ℝ) (odd : Bool) (k : ZMod N) :
    pairedHamiltonian J h odd k =
      (2 * (h : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) (partner odd k) *
            fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
      (J : ℂ) • (momentumBond odd k + momentumBond odd (partner odd k) +
        (momentumBond odd k + momentumBond odd (partner odd k)).conjTranspose) +
      (2 * (J : ℂ) * ((modePhase odd k).re : ℂ)) • (1 : Operator N) := by
  let q := boundaryTwist N odd
  have hA (j : ZMod N) : (fourierAnnihilation q j).conjTranspose = fourierCreation q j := rfl
  have hC (j : ZMod N) : (fourierCreation q j).conjTranspose = fourierAnnihilation q j := by
    simp only [fourierCreation, Matrix.conjTranspose_conjTranspose]
  have hcc : fourierCreation q (partner odd k) * fourierCreation q k =
      -(fourierCreation q k * fourierCreation q (partner odd k)) :=
    eq_neg_of_add_eq_zero_left (fourier_creation_car q (partner odd k) k)
  dsimp only [q] at hA hC hcc
  rw [pairedHamiltonian]
  simp only [momentumBond_cartesian, modePhase_partner_conj, Complex.conj_re,
    Complex.conj_im, partner_partner, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.conj_I, hA, hC, hcc]
  simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add, mul_one]
  push_cast
  module

/-- The constant shifts vanish when summed over the physical momenta of a nontrivial chain. -/
private lemma sum_pair_shift (hN : 2 ≤ N) (J : ℝ) (odd : Bool) :
    ∑ k : ZMod N, (2 * (J : ℂ) * ((modePhase odd k).re : ℂ)) • (1 : Operator N) = 0 := by
  have hr : ∑ k : ZMod N, ((modePhase odd k).re : ℂ) = 0 := by
    exact_mod_cast sum_modePhase_re hN odd
  rw [← Finset.sum_smul, ← Finset.mul_sum, hr, mul_zero, zero_smul]

/-- Opposite-momentum pairs reconstruct twice the complete actual momentum Hamiltonian. -/
theorem sum_paired_hamiltonian (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    ∑ k : ZMod (n + 1), pairedHamiltonian J h odd k =
      (2 : ℂ) • momentumHamiltonian n J h odd := by
  have hO := sum_partner odd (fun k : ZMod (n + 1) =>
    fourierCreation (boundaryTwist (n + 1) odd) k *
      fourierAnnihilation (boundaryTwist (n + 1) odd) k)
  have hB := sum_partner odd (fun k : ZMod (n + 1) => momentumBond odd k)
  have hI : (∑ _ : ZMod (n + 1), (1 : Operator (n + 1))) =
      ((n + 1 : ℕ) : ℂ) • (1 : Operator (n + 1)) := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
  have hshift := sum_pair_shift (N := n + 1) (by omega) J odd
  simp only [paired_hamiltonian_bonds, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Matrix.conjTranspose_add, ← Matrix.conjTranspose_sum]
  rw [hO, hB, hI, hshift]
  simp only [momentumHamiltonian]
  module

/-- The actual canonical occupation Hamiltonian on the original qubit space.

Each mode contributes its nonnegative energy times its occupation, with the
zero-point energy subtracted once. Physical spin parity is imposed separately. -/
noncomputable def bogoliubovHamiltonian (J h : ℝ) (odd : Bool) : Operator N :=
  (∑ k : ZMod N, (bandEnergy J h odd k : ℂ) •
    ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k)) -
    (1 / 2 : ℂ) • (∑ k : ZMod N, (bandEnergy J h odd k : ℂ)) • (1 : Operator N)

/-- Summing the paired occupation energies counts every canonical mode twice. -/
lemma sum_paired_occupation (J h : ℝ) (odd : Bool) :
    ∑ k : ZMod N, pairedHamiltonian J h odd k =
      (2 : ℂ) • bogoliubovHamiltonian J h odd := by
  have hp := sum_partner odd (fun k : ZMod N => (bandEnergy J h odd k : ℂ) •
    ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k))
  simp only [bandEnergy_partner] at hp
  rw [bogoliubovHamiltonian]
  simp only [paired_occupation_energy, bogoliubov_partner_occupation,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hp, ← Finset.sum_smul]
  module

/-- The complete actual momentum Hamiltonian is its canonical occupation Hamiltonian.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. -/
theorem momentum_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    momentumHamiltonian n J h odd = bogoliubovHamiltonian (N := n + 1) J h odd := by
  have he := sum_paired_hamiltonian n hn J h odd
  rw [sum_paired_occupation] at he
  have hh := congrArg (fun A : Operator (n + 1) => (1 / 2 : ℂ) • A) he.symm
  have htwo : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  simpa only [smul_smul, htwo, one_smul] using hh

/-- The actual scalar-boundary Ising Hamiltonian has canonical occupation energies. -/
theorem sector_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    sectorHamiltonian n J h odd = bogoliubovHamiltonian (N := n + 1) J h odd := by
  rw [sector_hamiltonian_fourier n hn J h odd]
  exact momentum_hamiltonian_bogoliubov n hn J h odd

/-- The original spin Hamiltonian equals the canonical occupation Hamiltonian on physical parity.

Every length of at least two sites is covered, including odd lengths and self-inverse
momenta. Coupling and field are arbitrary real numbers. Counting the allowed parity
states and their many-body energy multiplicities is a separate theorem.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (31)–(33), p. 11;
§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. -/
theorem spin_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      bogoliubovHamiltonian (N := n + 1) J h odd * parityProjector (n + 1) odd := by
  rw [spin_hamiltonian_fourier n hn J h odd, momentum_hamiltonian_bogoliubov n hn J h odd]

end PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
