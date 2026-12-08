/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Finset.Basic

/-! # Molecular Coulomb Hamiltonian -/

open MeasureTheory
open scoped BigOperators Laplacian

namespace WantedExt.Chemistry

/-- Single-particle position space `ℝ³`, as Euclidean space over `Fin 3`. -/
public abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Molecular wavefunctions: complex-valued functions of the nuclear positions `R`,
electronic positions `r`, and electronic spins `s : Fin N → Fin 2` (spin up/down).
Nuclear spins are not modeled. -/
public abbrev Wavefunction (N M : ℕ) :=
  (Fin M → E3) → (Fin N → E3) → (Fin N → Fin 2) → ℂ

/-- Antisymmetry under simultaneous exchange of two electrons' positions and spins:
for `i ≠ j`, swapping electrons `i` and `j` negates the wavefunction. -/
public def IsAntisymmetric (N M : ℕ) (Ψ : Wavefunction N M) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ R r s,
    Ψ R (r ∘ Equiv.swap i j) (s ∘ Equiv.swap i j) = -Ψ R r s

/-- Coincidence sets on which the Coulomb terms are singular: electron–nucleus,
electron–electron, and nucleus–nucleus collisions. -/
public def coincidenceSet (N M : ℕ) : Set ((Fin M → E3) × (Fin N → E3)) :=
  {p | (∃ i A, p.2 i = p.1 A) ∨ (∃ i j, i ≠ j ∧ p.2 i = p.2 j) ∨
    (∃ A B, A ≠ B ∧ p.1 A = p.1 B)}

/-- The time-independent Schrödinger equation `H Ψ = E Ψ` for a Hamiltonian operator `H`
and energy `E`, stated only off the coincidence set `coincidenceSet N M` where the
Coulomb terms are singular; no equation is imposed at collisions. -/
public def SatisfiesSchrodinger (N M : ℕ) (H : Wavefunction N M → Wavefunction N M)
    (Ψ : Wavefunction N M) (E : ℝ) : Prop :=
  ∀ R r s, (R, r) ∉ coincidenceSet N M → H Ψ R r s = (E : ℂ) * Ψ R r s

/-- The molecular Coulomb Hamiltonian in atomic units (`ℏ = m_e = e = 4π ε₀ = 1`): the
nonrelativistic energy operator of `N` electrons and `M` point nuclei interacting only
through Coulomb forces. The data are the Coulomb potential `V` and the Hamiltonian
operator `H` acting on wavefunctions `Ψ` of nuclear positions, electronic positions,
and electronic spins.

`V` is the sum of the electron–nucleus attraction, the electron–electron repulsion over
strict pairs `i < j`, and the nucleus–nucleus repulsion over strict pairs `A < B`, and
`H` adds to the multiplicative potential the nuclear kinetic terms
`-Δ_{R_A} / (2 M_A)` (with nuclear masses in electron masses) and the electronic kinetic
terms `-Δ_{r_i} / 2`, where each Laplacian differentiates the frozen wavefunction slice
in one particle's position. Both identities hold only off the coincidence set
`coincidenceSet N M`, where every Coulomb denominator is nonzero. On the coincidence
set some Coulomb denominator vanishes, so the Coulomb terms are singular there, and the
differential-expression identities claim no value for `V` or `H` at collisions (the
formula expressions would evaluate there through Lean's `1 / 0 = 0` convention, which
carries no physical meaning). The coincidence set has Lebesgue measure zero. `H` is
defined on all wavefunctions and preserves fermionic antisymmetry (`IsAntisymmetric`);
physical wavefunctions are the antisymmetric ones, and the stationary states of this
`H` are exactly the solutions of the explicit differential equation off the coincidence
set (`SatisfiesSchrodinger`). `H` is a bare differential expression, not a self-adjoint
realization: no domain is fixed. No nuclear permutation symmetry is imposed.

Spins take values in `Fin 2`; the `i ≠ j` guards make antisymmetry and the coincidence
sets nontrivial.

Sources: Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev.
119 (2019) 10856–10915, §2, Eqs. (1)–(2) and §2.1, Eq. (3) (per arXiv:1812.09976v2),
https://doi.org/10.1021/acs.chemrev.8b00803, https://arxiv.org/abs/1812.09976v2;
K. Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*, lecture
notes, University of Delaware (2017), §III.A, pp. 13–15,
https://www.physics.udel.edu/~szalewic/teach/838-17/lectures.pdf. -/
public def_wanted molecularCoulombHamiltonian (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (Z : Fin M → ℤ) (hZ : ∀ A, 0 < Z A)
    (mass : Fin M → ℝ) (hmass : ∀ A, 0 < mass A) :
    { data : ((Fin M → E3) → (Fin N → E3) → ℝ) ×
        (Wavefunction N M → Wavefunction N M) //
      let (V, H) := data
      (∀ (R : Fin M → E3) (r : Fin N → E3),
        (R, r) ∉ coincidenceSet N M → V R r =
        -(∑ i : Fin N, ∑ A : Fin M, (Z A : ℝ) / ‖r i - R A‖) +
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, 1 / ‖r i - r j‖) +
        (∑ A : Fin M, ∑ B ∈ Finset.Ioi A, (Z A : ℝ) * (Z B : ℝ) / ‖R A - R B‖)) ∧
      (∀ (Ψ : Wavefunction N M) (R : Fin M → E3) (r : Fin N → E3) s,
        (R, r) ∉ coincidenceSet N M → H Ψ R r s =
        -(∑ A : Fin M, Δ (fun y : E3 => Ψ (Function.update R A y) r s) (R A) /
          ((2 * mass A : ℝ) : ℂ)) -
        (∑ i : Fin N, Δ (fun y : E3 => Ψ R (Function.update r i y) s) (r i) / 2) +
        (V R r : ℂ) * Ψ R r s) ∧
      (∀ (R : Fin M → E3) (r : Fin N → E3), (R, r) ∈ coincidenceSet N M →
        (∃ i A, ‖r i - R A‖ = 0) ∨
        (∃ i j, i ≠ j ∧ ‖r i - r j‖ = 0) ∨
        (∃ A B, A ≠ B ∧ ‖R A - R B‖ = 0)) ∧
      (∀ (R : Fin M → E3) (r : Fin N → E3), (R, r) ∉ coincidenceSet N M →
        (∀ i A, ‖r i - R A‖ ≠ 0) ∧
        (∀ i j, i ≠ j → ‖r i - r j‖ ≠ 0) ∧
        (∀ A B, A ≠ B → ‖R A - R B‖ ≠ 0)) ∧
      volume (coincidenceSet N M) = 0 ∧
      (∀ (Ψ : Wavefunction N M),
        IsAntisymmetric N M Ψ → IsAntisymmetric N M (H Ψ)) ∧
      (∀ (Ψ : Wavefunction N M) (E : ℝ), SatisfiesSchrodinger N M H Ψ E ↔
        (∀ (R : Fin M → E3) (r : Fin N → E3) s,
          (R, r) ∉ coincidenceSet N M →
          (-(∑ A : Fin M, Δ (fun y : E3 => Ψ (Function.update R A y) r s) (R A) /
            ((2 * mass A : ℝ) : ℂ)) -
          (∑ i : Fin N, Δ (fun y : E3 => Ψ R (Function.update r i y) s) (r i) / 2) +
          (V R r : ℂ) * Ψ R r s) = (E : ℂ) * Ψ R r s)) }

end WantedExt.Chemistry
