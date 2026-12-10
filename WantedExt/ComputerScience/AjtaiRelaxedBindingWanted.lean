/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.LatticeFolding.StrongSamplingSet
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

open Polynomial
open scoped NNReal ENNReal

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- The modular power-of-two cyclotomic ring used by the commitment. -/
abbrev AjtaiRing (q j : ℕ) := AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])

/-- The integer cyclotomic polynomial is monic. -/
theorem ajtaiMonic (j : ℕ) : (X ^ (2 ^ j) + 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ℤ) (by positivity : 2 ^ j ≠ 0)

/-- Centered coefficient representative of a modular ring element. -/
noncomputable def ajtaiLift {q j : ℕ} (a : AjtaiRing q j) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) :=
  AdjoinRoot.centeredLift (q := q) (ajtaiMonic j)
    (by simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using a)

/-- Maximum centered coefficient norm of a vector, with value zero for an empty vector. -/
noncomputable def ajtaiVectorNorm {q j m : ℕ} (w : Fin m → AjtaiRing q j) : ℝ :=
  (Finset.univ.sup fun i =>
    (AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i))).toNNReal : ℝ≥0)

/-- Maximum operator norm of centered modular challenge differences, including zero differences.
The maximum is zero for an empty challenge set. -/
noncomputable def ajtaiChallengeBound {q j : ℕ} (𝒞 : Finset (AjtaiRing q j)) : ℝ :=
  (𝒞.sup fun a => 𝒞.sup fun b =>
    (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal : ℝ≥0)

/-- A relaxed opening uses a difference of distinct challenges, satisfies the scaled commitment
 equation, and has centered coefficient norm strictly below the bound. -/
def IsAjtaiRelaxedOpening {q j κ m : ℕ} (𝒞 : Finset (AjtaiRing q j))
    (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (B : ℝ)
    (C : Fin κ → AjtaiRing q j) (w : Fin m → AjtaiRing q j) (c : AjtaiRing q j) : Prop :=
  (∃ a ∈ 𝒞, ∃ b ∈ 𝒞, a ≠ b ∧ c = a - b) ∧
    A.mulVec w = c • C ∧ ajtaiVectorNorm w < B

/-- A commitment C ∈ R_q^κ together with two candidate openings (w, c) and (w', c'), where
w, w' ∈ R_q^m and c, c' ∈ R_q. -/
structure AjtaiOpeningPair (q j κ m : ℕ) where
  commitment : Fin κ → AjtaiRing q j
  witness : Fin m → AjtaiRing q j
  challenge : AjtaiRing q j
  witness' : Fin m → AjtaiRing q j
  challenge' : AjtaiRing q j

/-- Cross-product difference extracted from two openings, with arithmetic in the modular ring. -/
noncomputable def ajtaiExtract {q j κ m : ℕ} (o : AjtaiOpeningPair q j κ m) :
    Fin m → AjtaiRing q j :=
  o.challenge' • o.witness - o.challenge • o.witness'

/-- Both (w, c) and (w', c') are relaxed openings of the same commitment C, for the challenge
set 𝒞, the matrix A and the bound B, and c'·w ≠ c·w'. -/
def IsAjtaiBindingViolation {q j κ m : ℕ} (𝒞 : Finset (AjtaiRing q j))
    (B : ℝ) (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j))
    (o : AjtaiOpeningPair q j κ m) : Prop :=
  IsAjtaiRelaxedOpening 𝒞 A B o.commitment o.witness o.challenge ∧
    IsAjtaiRelaxedOpening 𝒞 A B o.commitment o.witness' o.challenge' ∧
    o.challenge' • o.witness ≠ o.challenge • o.witness'

/-- A Module-SIS solution is a nonzero modular kernel vector with the given strict norm bound. -/
def IsAjtaiModuleSIS {q j κ m : ℕ} (β : ℝ)
    (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (z : Fin m → AjtaiRing q j) : Prop :=
  z ≠ 0 ∧ A.mulVec z = 0 ∧ ajtaiVectorNorm z < β

/-- Success probability with a uniform matrix and the algorithm's conditional output law.
`toOuterMeasure` measures every event of a probability mass function. -/
noncomputable def ajtaiSuccess {q j κ m : ℕ} [Fintype (AjtaiRing q j)] {O : Type*}
    (run : Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF O)
    (wins : Matrix (Fin κ) (Fin m) (AjtaiRing q j) → O → Prop) : ℝ≥0∞ :=
  ((PMF.ofFintype
      (fun _ : Matrix (Fin κ) (Fin m) (AjtaiRing q j) =>
        (Fintype.card (Matrix (Fin κ) (Fin m) (AjtaiRing q j)) : ℝ≥0∞)⁻¹)
      (by simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel,
        Fintype.card_ne_zero])).bind fun A =>
    (run A).map fun o => (A, o)).toOuterMeasure {p | wins p.1 p.2}

/-- **Relaxed binding of Ajtai commitments.** For a prime modulus `q > 2`, a finite strong
sampling set `𝒞`, and `B > 0`, two relaxed openings of `C` satisfying `c' • w ≠ c • w'`
yield the nonzero vector `z = c' • w - c • w'` with `Az = 0` and
`‖z‖∞ < β = 2 * B * max_{c ∈ 𝒞 - 𝒞} ‖c‖op`.

Norms use centered coefficient representatives in the integral cyclotomic quotient. Challenge
subtraction and extraction take place modulo `q` before centering; no multiplicativity of the
centered lift is assumed. The finite maximum includes diagonal differences of norm zero.
The source's prime `q > 2` hypothesis is explicit, as is the finite-ring instance needed to
sample the matrix uniformly.

The computational consequence is stated quantitatively: if all admissible Module-SIS solvers
have success at most `ε`, and admissible binding adversaries remain admissible solvers under
`ajtaiExtract`, then every admissible binding adversary has success at most `ε`. The caller
supplies the algorithm classes (in particular, probabilistic polynomial time) and their closure
under this deterministic reduction. Applying the bound at each security parameter transfers
negligible Module-SIS success to negligible relaxed-binding violation probability.

Sources: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and Its
Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257; and
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247. -/
theorem_wanted ajtaiRelaxedBinding {q j κ m : ℕ} [Fintype (AjtaiRing q j)]
    (hq : q.Prime) (hq₂ : 2 < q) (𝒞 : Finset (AjtaiRing q j))
    (h𝒞 : IsStrongSamplingSet 𝒞) (B : ℝ) (hB : 0 < B) :
    let β := 2 * B * ajtaiChallengeBound 𝒞
    (∀ (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (o : AjtaiOpeningPair q j κ m)
      (hViolation : IsAjtaiBindingViolation 𝒞 B A o),
      IsAjtaiModuleSIS β A (ajtaiExtract o)) ∧
    (∀ (AdmissibleBinding :
          (Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF (AjtaiOpeningPair q j κ m)) → Prop)
        (AdmissibleSIS :
          (Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF (Fin m → AjtaiRing q j)) → Prop)
        (ε : ℝ≥0∞)
        (hClosed : ∀ run, AdmissibleBinding run →
          AdmissibleSIS (fun A => (run A).map ajtaiExtract))
        (hSIS : ∀ solve, AdmissibleSIS solve →
          ajtaiSuccess solve (IsAjtaiModuleSIS β) ≤ ε),
      ∀ run (hRun : AdmissibleBinding run),
        ajtaiSuccess run (IsAjtaiBindingViolation 𝒞 B) ≤ ε)

end Cslib.Crypto.Protocols.LatticeFolding

end
