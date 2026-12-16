/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingVacuumParity

/-!
# Explicit physical occupations of the finite quantum Ising chain

## i. Overview

For every positive length, real J,h and either spin-parity sector q, a canonical
occupation configuration σ is physical precisely when (m_q+|σ|) mod 2 = q.
Here m_q counts the negative fixed partner modes in the prescribed Bogoliubov
chart. Zero band energy is not counted. This criterion follows from the
original-spin vacuum sign; it does not choose that sign to fit the sector.

The actual projected matrix Q_q(σ) equals the rank-one canonical projection E_q(σ)
when this criterion holds, and equals zero otherwise. Exactly 2^(N−1)
configurations are selected in each sector, including N=1 and degenerate energies.

## ii. Key results

* `physicalStateProjector_eq_ite`: the explicit rank-one or zero matrix selection.
* `physicalStateProjector_rank_eq`: the dimension indicator of the arithmetic criterion.
* `physicalConfigurationCount_eq`: the number of selected configurations in either sector.

## iii. Structure

* A. Occupation counts and the original-spin parity criterion.
* B. Physical matrices, ranks and configuration counts.
* C. The positive-field Fourier reference.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
((27)–(33), pp. 10–11; (62)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The finite original-spin arithmetic selection, every positive length, arbitrary real
J,h, prescribed zero-energy branch and configuration counts are derived here.
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection

open QuantumIsingJordanWigner QuantumIsingBogoliubov QuantumIsingOccupations
open QuantumIsingPhysicalParity
open QuantumIsingVacuumParity

variable {N : ℕ} [NeZero N]

/-! ## A. Occupation counts and the original-spin parity criterion -/

/-- For σ : ZMod N → Bool, the number |σ| of occupied canonical labels,
with true counted as 1 and false counted as 0. -/
def occupationCount (config : ZMod N → Bool) : ℕ :=
  ∑ k : ZMod N, if config k then 1 else 0

/-- A canonical configuration is physical in sector q exactly when
(m_q+|σ|) mod 2 = q, where q=1 for odd=true and q=0 for odd=false,
and m_q counts negative fixed partner modes in the prescribed chart. -/
def physicalConfiguration (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) : Prop :=
  (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 =
    if odd then 1 else 0

/-- The arithmetic physical-configuration predicate is decidable by equality of natural
numbers. Its fixed-mode count uses the chosen noncomputable real band data. -/
noncomputable instance physicalConfiguration_decidable (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) : Decidable (physicalConfiguration J h odd config) :=
  inferInstanceAs (Decidable
    ((negativeFixedCount (N := N) J h odd + occupationCount config) % 2 =
      if odd then 1 else 0))

/-- The number of Boolean occupation configurations satisfying the explicit
physical parity criterion (m_q+|σ|) mod 2 = q. -/
noncomputable def physicalConfigurationCount (J h : ℝ) (odd : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun config : ZMod N → Bool =>
    physicalConfiguration J h odd config).card

private lemma neg_one_pow_mod_two (n : ℕ) :
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  apply neg_one_pow_congr
  simp [Nat.even_iff]

omit [NeZero N] in
private lemma finrank_range_zero :
    Module.finrank ℂ (LinearMap.range (0 : Operator N).toLin') = 0 := by
  change Module.finrank ℂ (LinearMap.range (Matrix.toLinAlgEquiv' (0 : Operator N))) = 0
  rw [map_zero]
  simp

/-- Original spin parity acts on E_q(σ) by (−1)^(m_q+|σ|), where m_q
counts negative fixed modes and |σ| counts occupied labels. -/
lemma parity_occupationProjector_count (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    parity N * occupationProjector J h odd Finset.univ config =
      (-1 : ℂ) ^ (negativeFixedCount (N := N) J h odd + occupationCount config) •
        occupationProjector J h odd Finset.univ config := by
  rw [QuantumIsingVacuumParity.parity_occupationProjector,
    vacuumSign_eq_neg_one_pow, pow_add]
  rfl

/-! ## B. Physical matrices, ranks and configuration counts -/

/-- For N ≥ 1, real J,h and either sector q, the actual original-spin physical
projection Q_q(σ)=P_q E_q(σ) equals E_q(σ) precisely when (m_q+|σ|) mod 2=q,
and is zero otherwise. Zero energy, arbitrary signed parameters and odd lengths
are included. This arithmetic matrix selection is derived here. -/
lemma physicalStateProjector_eq_ite (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    physicalStateProjector J h odd config =
      if physicalConfiguration J h odd config then
        occupationProjector J h odd Finset.univ config else 0 := by
  classical
  have hm : (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 = 0 ∨
      (negativeFixedCount (N := N) J h odd + occupationCount config) % 2 = 1 := by omega
  rw [physicalStateProjector, parityProjector, Matrix.smul_mul, add_mul, one_mul,
    Matrix.smul_mul, parity_occupationProjector_count, neg_one_pow_mod_two]
  cases odd <;> rcases hm with hm | hm <;> simp [physicalConfiguration, hm] <;> module

/-- The complex range dimension of Q_q(σ) is 1 exactly when
(m_q+|σ|) mod 2=q, and is 0 otherwise, for every positive chain length. -/
lemma physicalStateProjector_rank_eq (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range (physicalStateProjector J h odd config).toLin') =
      if physicalConfiguration J h odd config then 1 else 0 := by
  classical
  by_cases hc : physicalConfiguration J h odd config
  · have hQ : physicalStateProjector J h odd config =
        occupationProjector J h odd Finset.univ config := by
      rw [physicalStateProjector_eq_ite, ite_eq_left hc]
    rw [hQ, ite_eq_left hc]
    exact occupationProjector_full_rank J h odd config
  · have hQ : physicalStateProjector J h odd config = 0 := by
      rw [physicalStateProjector_eq_ite, ite_eq_right hc]
    rw [hQ, ite_eq_right hc]
    exact finrank_range_zero

/-- The physical projection Q_q(σ) is nonzero if and only if
(m_q+|σ|) mod 2=q. The canonical projection is rank one, even at degenerate energies. -/
lemma physicalStateProjector_ne_zero_iff (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    physicalStateProjector J h odd config ≠ 0 ↔ physicalConfiguration J h odd config := by
  classical
  have hE : occupationProjector J h odd Finset.univ config ≠ 0 := by
    intro hz
    have hr := occupationProjector_full_rank J h odd config
    rw [hz, finrank_range_zero] at hr
    norm_num at hr
  by_cases hc : physicalConfiguration J h odd config <;>
    simp [physicalStateProjector_eq_ite, hc, hE]

/-- For N ≥ 1, real J,h and either sector, exactly 2^(N−1) Boolean occupation
configurations satisfy (m_q+|σ|) mod 2=q. Derived here by the explicit rank
indicator and the original-spin physical dimension, including zero energy and odd lengths. -/
lemma physicalConfigurationCount_eq (J h : ℝ) (odd : Bool) :
    physicalConfigurationCount (N := N) J h odd = 2 ^ (N - 1) := by
  classical
  have ht := physicalStateProjector_total_rank (N := N) J h odd
  simp only [physicalStateProjector_rank_eq] at ht
  simpa [physicalConfigurationCount] using ht

/-! ## C. The positive-field Fourier reference -/

/-- At J=0,h=1, there are no negative fixed modes in either momentum sector. -/
lemma negativeFixedCount_free (odd : Bool) : negativeFixedCount (N := N) 0 1 odd = 0 := by
  classical
  simp [negativeFixedCount, bandVector]

/-- At J=0,h=1, the canonical vacuum has original spin parity +1 in either sector. -/
lemma vacuumSign_free (odd : Bool) : vacuumSign (N := N) 0 1 odd = 1 := by
  rw [vacuumSign_eq_neg_one_pow, negativeFixedCount_free]
  simp

/-- At J=0,h=1, a configuration is physical exactly when |σ| mod 2=q,
with q=1 for odd=true and q=0 for odd=false. -/
lemma physicalConfiguration_free (odd : Bool) (config : ZMod N → Bool) :
    physicalConfiguration 0 1 odd config ↔
      occupationCount config % 2 = if odd then 1 else 0 := by
  simp [physicalConfiguration, negativeFixedCount_free]

end PhyslibExt.CondensedMatter.QuantumIsingPhysicalSelection
