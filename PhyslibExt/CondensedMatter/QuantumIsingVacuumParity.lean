/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingPhysicalParity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Original spin parity and Fourier occupation states

Computational spin parity and its transformation through finite Ising fermion modes.

## i. Overview

The original spin parity P = ∏_j Z_j is fixed by its action on the computational
basis. It equals exp(iπ T), where T = ∑_j c_j†c_j is the total site occupation.
Transporting this matrix identity through the finite Fourier transformation
fixes the parity of its joint occupation states on the original spin space.

The Fourier occupation projections are the existing Bogoliubov projections at
J = 0 and h = 1. At these parameters γ_k is exactly the Fourier annihilator.
The projections therefore retain their already established rank and completeness.
Both spin-parity momentum sectors and every positive length are included.

## ii. Key results

* `totalOccupation_diagonal`: total occupation counts the computational bits.
* `parity_diagonal`: original spin parity is the sign of that bit count.
* `exp_totalOccupation`: original parity is the exponential exp(iπ T).
* `bogoliubovAnnihilation_free`: the reference canonical modes are Fourier modes.
* `parity_occupationProjector_free`: original parity is the Fourier occupation sign.

## iii. Structure

* A. Computational-basis number and parity matrices.
* B. Fourier occupation states on the original spin space.
* C. Paired canonical occupations and their parity.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10; (287), p. 67)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Operator

namespace PhyslibExt.CondensedMatter.QuantumIsingVacuumParity

open QuantumIsingJordanWigner QuantumIsingFourier QuantumIsingBogoliubov QuantumIsingOccupations
open MathlibExt.Quantum.PauliXZ

variable {N : ℕ}

/-! ## A. Computational-basis number and parity matrices -/

/-- On N qubits, c_j†c_j is diagonal with the computational occupation bit x_j ∈ {0,1}.
The basis is x : Fin N → ZMod 2, and the bit is read as its natural representative. -/
lemma occupation_diagonal (j : Fin N) :
    occupation j = Matrix.diagonal (fun x : Basis N => ((x j).val : ℂ)) := by
  classical
  ext y x
  rw [occupation_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
    spinZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst y
    simp only [ite_true]
    have hb : x j = 0 ∨ x j = 1 :=
      (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x j)
    rcases hb with hb | hb <;> rw [hb] <;>
      norm_num [show (1 : ZMod 2).val = 1 by decide]
  · simp [h]

/-- On N qubits, the total site occupation T = ∑_j c_j†c_j is diagonal with eigenvalue
∑_j x_j on the computational state x : Fin N → ZMod 2. The empty chain is included. -/
lemma totalOccupation_diagonal :
    (∑ j : Fin N, occupation j) =
      Matrix.diagonal (fun x : Basis N => ((∑ j : Fin N, (x j).val : ℕ) : ℂ)) := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp only [Matrix.sum_apply, occupation_diagonal, Matrix.diagonal_apply_eq, Nat.cast_sum]
  · simp [Matrix.sum_apply, occupation_diagonal, h]

/-- On N qubits, original spin parity P = ∏_j Z_j is diagonal with eigenvalue
(−1)^(∑_j x_j) on the computational state x : Fin N → ZMod 2.
The empty chain has parity +1. -/
lemma parity_diagonal :
    parity N = Matrix.diagonal
      (fun x : Basis N => (-1 : ℂ) ^ (∑ j : Fin N, (x j).val)) := by
  classical
  ext y x
  rw [parity, pauliXZ_apply]
  simp only [add_zero, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst y
    simp only [ite_true]
    have hd : (fun _ : Fin N => (1 : ZMod 2)) ⬝ᵥ x =
        ((∑ j : Fin N, (x j).val : ℕ) : ZMod 2) := by
      simp [dotProduct, Nat.cast_sum]
    rw [hd, ZMod.val_natCast]
    apply neg_one_pow_congr
    simp [Nat.even_iff]
  · simp [h]

/-- On the original N-qubit computational space, exp(iπ∑_j c_j†c_j) = P = ∏_j Z_j.
The exponential is the Banach-algebra matrix exponential, and N = 0 is included.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16), p. 8; §2, (27)–(28), p. 10; (287), p. 67)][mbeng2024quantumIsing].
The computational-basis exponential identity and its inclusion of the empty chain
are derived here. The source's canonical-vacuum sign in (287) is a separate result. -/
theorem exp_totalOccupation :
    NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • (∑ j : Fin N, occupation j)) =
      parity N := by
  classical
  rw [totalOccupation_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal, parity_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  change Complex.exp (((Real.pi : ℂ) * Complex.I) *
    ((∑ j : Fin N, (x j).val : ℕ) : ℂ)) = _
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-! ## B. Fourier occupation states on the original spin space -/

variable [NeZero N]

/-- For N ≥ 1, in either spin-parity momentum sector q, the reference Bogoliubov
annihilator γ_k at J = 0, h = 1 equals c̃_k, the Fourier annihilator on the original
N-qubit computational space. Its band vector is the positive real number 2. -/
lemma bogoliubovAnnihilation_free (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation 0 1 odd k =
      fourierAnnihilation (boundaryTwist N odd) k := by
  have hw : bandVector 0 1 odd k = 2 := by simp [bandVector]
  have hu : mixingCos 0 1 odd k = 1 := by simp [mixingCos, hw]
  have hv : mixingSin 0 1 odd k = 0 := by simp [mixingSin, hw]
  simp [bogoliubovAnnihilation, hu, hv]

/-- For N ≥ 1, in either momentum sector q, the reference canonical number matrix
at J = 0, h = 1 is exactly c̃_k†c̃_k on the original N-qubit computational space. -/
lemma number_free (odd : Bool) (k : ZMod N) :
    number 0 1 odd k = fourierCreation (boundaryTwist N odd) k *
      fourierAnnihilation (boundaryTwist N odd) k := by
  rw [number, bogoliubovAnnihilation_free]
  rfl

/-- For N ≥ 1 and either momentum sector q, the total site occupation ∑_j c_j†c_j
equals ∑_k γ_k†γ_k at J = 0, h = 1, on the original N-qubit computational space.
These γ_k are the Fourier annihilators in the chosen sector. -/
lemma totalOccupation_free (odd : Bool) :
    (∑ j : Fin N, occupation j) = ∑ k : ZMod N, number 0 1 odd k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hs : (∑ j : ZMod (n + 1), siteCreation j * siteAnnihilation j) =
      ∑ j : Fin (n + 1), occupation j := rfl
  simp only [number_free]
  rw [total_occupation_fourier, hs]

/-- For N ≥ 1, momentum sector q and σ : ZMod N → Bool, let
E_q(σ) = ∏_k (c̃_k†c̃_k if σ_k=true, otherwise I−c̃_k†c̃_k) on the original
N-qubit computational space. Then (∑_j c_j†c_j) E_q(σ) = |σ| E_q(σ), where
|σ| = ∑_k (1 if σ_k=true, otherwise 0). The existing reference projections
at J = 0, h = 1 are exactly these Fourier occupation projections. -/
lemma totalOccupation_occupationProjector_free (odd : Bool) (config : ZMod N → Bool) :
    (∑ j : Fin N, occupation j) * occupationProjector 0 1 odd Finset.univ config =
      ((∑ k : ZMod N, if config k then 1 else 0 : ℕ) : ℂ) •
        occupationProjector 0 1 odd Finset.univ config := by
  let E := occupationProjector 0 1 odd Finset.univ config
  change (∑ j : Fin N, occupation j) * E = _ • E
  have hn (k : ZMod N) : number 0 1 odd k * E = if config k then E else 0 :=
    number_occupationProjector 0 1 odd Finset.univ k (Finset.mem_univ k) config
  calc
    _ = ∑ k : ZMod N, if config k then E else 0 := by
      rw [totalOccupation_free odd, Finset.sum_mul]
      simp only [hn]
    _ = (∑ k : ZMod N, ((if config k then 1 else 0 : ℕ) : ℂ)) • E := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro k _
      cases config k <;> simp
    _ = _ := by simp only [Nat.cast_sum]

set_option backward.isDefEq.respectTransparency false in
/-- For N ≥ 1, momentum sector q and σ : ZMod N → Bool, let
E_q(σ) = ∏_k (c̃_k†c̃_k if σ_k=true, otherwise I−c̃_k†c̃_k) on the original
N-qubit computational space. Original spin parity satisfies
P E_q(σ) = (−1)^|σ| E_q(σ), where P = ∏_j Z_j and
|σ| = ∑_k (1 if σ_k=true, otherwise 0). These are the existing reference
Bogoliubov occupation projections at J = 0, h = 1, with γ_k = c̃_k.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (27)–(28), p. 10; §3, (38)–(41), pp. 12–13; (287), p. 67)][mbeng2024quantumIsing].
The reference Fourier occupation sign is derived here on the original spin space
for every positive length and either sector. The source uses even lengths;
the canonical-vacuum sign for general J,h is a separate result. -/
theorem parity_occupationProjector_free (odd : Bool) (config : ZMod N → Bool) :
    parity N * occupationProjector 0 1 odd Finset.univ config =
      (-1 : ℂ) ^ (∑ k : ZMod N, if config k then 1 else 0 : ℕ) •
        occupationProjector 0 1 odd Finset.univ config := by
  let E := occupationProjector 0 1 odd Finset.univ config
  let m : ℕ := ∑ k : ZMod N, if config k then 1 else 0
  let s : ℂ := ((Real.pi : ℂ) * Complex.I) * (m : ℂ)
  have hs : SemiconjBy E (s • (1 : Operator N))
      (((Real.pi : ℂ) * Complex.I) • (∑ j : Fin N, occupation j)) := by
    dsimp only [SemiconjBy, E, s, m]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one,
      totalOccupation_occupationProjector_free, smul_smul]
  have he := hs.exp_right
  have hc : NormedSpace.exp (s • (1 : Operator N)) = (-1 : ℂ) ^ m • (1 : Operator N) := by
    calc
      _ = Complex.exp s • (1 : Operator N) := by
        simpa only [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using
          (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Operator N) s).symm
      _ = _ := by
        rw [show s = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by dsimp [s]; ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  change parity N * E = (-1 : ℂ) ^ m • E
  rw [← exp_totalOccupation, ← he.eq, hc, Matrix.mul_smul, mul_one]

/-- For N ≥ 1 and either momentum sector q, the rank-one empty Fourier occupation
projection E_q(0) has original spin parity +1. It is the existing joint vacancy
projection at J = 0, h = 1, on the original N-qubit computational space. -/
lemma parity_fourierVacuum (odd : Bool) :
    parity N * occupationProjector 0 1 odd Finset.univ (fun _ => false) =
      occupationProjector 0 1 odd Finset.univ (fun _ => false) := by
  simpa using parity_occupationProjector_free (N := N) odd (fun _ => false)

/-! ## C. Paired canonical occupations and their parity -/

/-- For N ≥ 1, real J,h and either momentum sector, the difference of canonical
occupations at k and p(k) equals the difference of Fourier occupations on the original
spin space. This includes fixed partner labels, zero energy and the negative-axis chart.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15)][mbeng2024quantumIsing].
The source supplies the paired canonical operators for even lengths and its nonsingular
chart. The matrix occupation-difference identity, every positive length, arbitrary real
J,h and all charts are derived here. -/
lemma number_sub_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    number J h odd k - number J h odd (partner odd k) =
      fourierCreation (boundaryTwist N odd) k *
        fourierAnnihilation (boundaryTwist N odd) k -
      fourierCreation (boundaryTwist N odd) (partner odd k) *
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) := by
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
  rw [number, number, ← bogoliubov_partner_occupation J h odd k,
    bogoliubov_adjoint, bogoliubov_partner_adjoint,
    bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  change _ = fourierCreation q k * fourierAnnihilation q k -
    fourierCreation q p * fourierAnnihilation q p
  calc
    _ = (u ^ 2 + v ^ 2) •
        (fourierCreation q k * fourierAnnihilation q k -
          fourierCreation q p * fourierAnnihilation q p) := by
      dsimp only [u, v, q, p] at hv hkk hpp hcc haa ⊢
      simp only [hv, hkk, hpp, hcc, haa]
      module
    _ = _ := by rw [hn, one_smul]

/-- The parity of one canonical Ising mode on the original N-qubit spin space:
I−2n_k, with n_k = γ_k†γ_k. -/
noncomputable def modeParity (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  1 - (2 : ℂ) • number J h odd k

/-- Canonical mode-parity matrices commute, including fixed partner labels. -/
lemma modeParity_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    Commute (modeParity J h odd k) (modeParity J h odd l) := by
  change (1 - (2 : ℂ) • number J h odd k) * (1 - (2 : ℂ) • number J h odd l) =
    (1 - (2 : ℂ) • number J h odd l) * (1 - (2 : ℂ) • number J h odd k)
  simp only [mul_sub, sub_mul, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [(number_commute J h odd k l).eq]
  module

/-- The product of two canonical mode parities is determined by the squared difference
of their commuting occupation projections. The labels may coincide. -/
lemma modeParity_pair (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    modeParity J h odd k * modeParity J h odd l =
      1 - (2 : ℂ) • (number J h odd k - number J h odd l) ^ 2 := by
  simp only [modeParity, pow_two, mul_sub, sub_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, number_idempotent,
    (number_commute J h odd k l).eq]
  module

/-- A canonical mode-parity matrix is an involution on the original spin space. -/
lemma modeParity_involution (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeParity J h odd k * modeParity J h odd k = 1 := by
  rw [modeParity_pair]
  simp

/-- For N ≥ 1, real J,h and either sector, the two-mode parity at k,p(k) equals
the Fourier two-mode parity on the original spin space. Both particle-hole flips
in a negative-axis pair leave this product unchanged.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The source supplies the paired canonical operators for even lengths and its nonsingular
chart. This matrix pair-parity identity for every positive length, arbitrary real J,h,
zero energy and the negative-axis chart is derived here. -/
lemma modeParity_pair_free (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeParity J h odd k * modeParity J h odd (partner odd k) =
      modeParity 0 1 odd k * modeParity 0 1 odd (partner odd k) := by
  rw [modeParity_pair, modeParity_pair, number_sub_partner, number_free, number_free]

/-- On a joint canonical occupation projection, each mode parity reads its occupation bit:
it acts by −1 on an occupied mode and +1 on an empty mode. -/
lemma modeParity_occupationProjector (J h : ℝ) (odd : Bool) (k : ZMod N)
    (config : ZMod N → Bool) :
    modeParity J h odd k * occupationProjector J h odd Finset.univ config =
      (-1 : ℂ) ^ (if config k then 1 else 0 : ℕ) •
        occupationProjector J h odd Finset.univ config := by
  simp only [modeParity, sub_mul, one_mul, Matrix.smul_mul,
    number_occupationProjector J h odd Finset.univ k (Finset.mem_univ k) config]
  cases config k <;> simp
  module

/-- The band vector is real at a fixed partner label, for arbitrary real J,h. -/
lemma bandVector_fixed_im (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) : (bandVector J h odd k).im = 0 := by
  have hw := bandVector_partner J h odd k
  rw [hk] at hw
  have hi := congrArg Complex.im hw
  simp only [Complex.conj_im] at hi
  linarith

/-- At a fixed partner label with nonnegative real band vector, the canonical annihilator
is the Fourier annihilator. The zero-energy case uses arg(0)=0 and is included. -/
lemma bogoliubovAnnihilation_fixed_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : 0 ≤ (bandVector J h odd k).re) :
    bogoliubovAnnihilation J h odd k =
      fourierAnnihilation (boundaryTwist N odd) k := by
  have ha : (bandVector J h odd k).arg = 0 :=
    Complex.arg_eq_zero_iff.mpr ⟨hw, bandVector_fixed_im J h odd k hk⟩
  simp [bogoliubovAnnihilation, mixingCos, mixingSin, ha]

/-- At a fixed partner label with negative real band vector, the canonical annihilator
is −i times the Fourier creator, in the prescribed arg=π chart. -/
lemma bogoliubovAnnihilation_fixed_neg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : (bandVector J h odd k).re < 0) :
    bogoliubovAnnihilation J h odd k =
      (-Complex.I) • fourierCreation (boundaryTwist N odd) k := by
  have ha : (bandVector J h odd k).arg = Real.pi :=
    Complex.arg_eq_pi_iff.mpr ⟨hw, bandVector_fixed_im J h odd k hk⟩
  simp [bogoliubovAnnihilation, mixingCos, mixingSin, ha, hk,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- A nonnegative fixed band vector leaves its Fourier occupation unchanged. -/
lemma number_fixed_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : 0 ≤ (bandVector J h odd k).re) :
    number J h odd k = number 0 1 odd k := by
  rw [number, bogoliubovAnnihilation_fixed_nonneg J h odd k hk hw, number_free]
  rfl

/-- A negative fixed band vector exchanges Fourier occupancy and vacancy. -/
lemma number_fixed_neg (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) (hw : (bandVector J h odd k).re < 0) :
    number J h odd k = 1 - number 0 1 odd k := by
  calc
    _ = fourierAnnihilation (boundaryTwist N odd) k *
        fourierCreation (boundaryTwist N odd) k := by
      rw [number, bogoliubovAnnihilation_fixed_neg J h odd k hk hw]
      simp [Matrix.conjTranspose_smul, smul_smul, fourierCreation, Complex.I_mul_I]
    _ = _ := by
      rw [number_free]
      apply eq_sub_of_add_eq
      simpa only [ite_true] using
        fourier_annihilation_creation_car (boundaryTwist N odd) k k

/-- For N ≥ 1, real J,h and a fixed partner label, the canonical mode parity equals
the Fourier mode parity, with a minus sign precisely when the real band vector is negative.
This sign is determined on the original spin space, independently of a physical-sector choice.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55)–(64), p. 15; (287), p. 67)][mbeng2024quantumIsing].
The fixed-mode sign in this prescribed chart, including zero energy, odd lengths and
arbitrary real J,h, is derived here from the actual Fourier and canonical matrices. -/
lemma modeParity_fixed (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : partner odd k = k) :
    modeParity J h odd k =
      if (bandVector J h odd k).re < 0 then -modeParity 0 1 odd k
      else modeParity 0 1 odd k := by
  by_cases hw : (bandVector J h odd k).re < 0
  · rw [ite_eq_left hw]
    dsimp only [modeParity]
    rw [number_fixed_neg J h odd k hk hw]
    simp only [smul_sub]
    module
  · rw [ite_eq_right hw]
    dsimp only [modeParity]
    rw [number_fixed_nonneg J h odd k hk (le_of_not_gt hw)]

end PhyslibExt.CondensedMatter.QuantumIsingVacuumParity
