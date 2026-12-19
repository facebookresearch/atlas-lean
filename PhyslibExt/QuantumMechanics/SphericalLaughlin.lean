/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
import Batteries.Tactic.Lint.Basic

/-!
# Spherical Laughlin sector energies and gaps

Fermionic occupation space, pair annihilators, and the ground energies and gaps of the spherical
Laughlin Hamiltonian at fixed flux.

## i. Overview

At flux `Q`, the occupation space has one orthonormal coordinate for each set of occupied modes
among `0, …, Q`. Fermionic annihilators, spherical pair coefficients and pair annihilators define
the Hamiltonian `H_Q = ∑ P_{Qp}^* P_{Qp}` and the energy of a vector. The ground energies, neutral
gaps and charge gaps of the particle sectors are infima of that energy and a second difference.

The ordered-pair annihilator equals the expression over pairs `i < j` with coefficient `√2 b`:
the annihilators anticommute for distinct modes, the coefficient is antisymmetric and vanishes on
the diagonal, so the two orders of each pair contribute equally.

## ii. Key results

- `WantedExt.Physics.sphericalLaughlin_sectorEnergiesAndGaps`: the ground energies, neutral gaps
  and charge gaps at flux `Q`, with the `i < j` form of the pair annihilators.

## iii. Table of contents

- A. Occupation space and pair operators
- B. Anticommutation and the ordered-pair expression
- C. Sector energies and gaps

## iv. References

- OpenAI Math, *A Fock-space inequality and the Laughlin spectral gap*, section "Charge versus
  neutral gap at fixed flux" (definitions of the ground energy, neutral gap and charge gap at fixed
  flux), with the occupation-space and pair-operator conventions of the same source's Lean files
  `lean/OAI/Analysis/Laughlin/Charge/Model.lean` and `lean/OAI/Analysis/Laughlin/Model.lean`.
-/

@[expose] public section

namespace WantedExt.Physics

/-! ## A. Occupation space and pair operators -/

/-- All occupation subsets of the modes `0, …, Q`. -/
abbrev sphericalOccupation (Q : ℕ) := Finset (Fin (Q + 1))

/-- The complex Euclidean space at flux `Q`, with one orthonormal coordinate for each set of
occupied modes among `0, …, Q`. -/
abbrev sphericalFockSpace (Q : ℕ) := EuclideanSpace ℂ (sphericalOccupation Q)

/-- The standard orthonormal basis `e_A` of the occupation space at flux `Q`, one vector for each
set `A` of occupied modes. -/
noncomputable def sphericalOccupationBasis (Q : ℕ) :
    OrthonormalBasis (sphericalOccupation Q) ℂ (sphericalFockSpace Q) :=
  EuclideanSpace.basisFun (sphericalOccupation Q) ℂ

/-- Fermionic annihilation of the mode `j` at flux `Q`: the linear map sending the basis vector
`e_A` to `0` when `j ∉ A` and otherwise to `(-1) ^ m • e_(A \ {j})`, where `m` is the number of
modes of `A` below `j`. -/
noncomputable def sphericalAnnihilator (Q : ℕ) (j : Fin (Q + 1)) :
    sphericalFockSpace Q →ₗ[ℂ] sphericalFockSpace Q :=
  (sphericalOccupationBasis Q).toBasis.constr ℂ fun A =>
    if j ∈ A then
      (-1 : ℂ) ^ (A.filter (fun i => i < j)).card •
        sphericalOccupationBasis Q (A.erase j)
    else 0

/-- The spherical pair coefficient `b_{Qp}(i, j)`: zero unless `i + j = p + 1`, and then
`(i - j) / √2 * √([Q]_i [Q]_j p! / (Q [2Q - 2]_p i! j!))`, where `[m]_r` is the falling
factorial `m (m - 1) ⋯ (m - r + 1)` of natural numbers and `2 * Q - 2` is natural
subtraction. -/
noncomputable def sphericalPairCoefficient (Q p : ℕ) (i j : Fin (Q + 1)) : ℝ :=
  if i.val + j.val = p + 1 then
    ((i.val : ℝ) - (j.val : ℝ)) / Real.sqrt 2 *
      Real.sqrt
        ((Q.descFactorial i.val : ℝ) * (Q.descFactorial j.val : ℝ) * (p.factorial : ℝ) /
          ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) *
            (i.val.factorial : ℝ) * (j.val.factorial : ℝ)))
  else 0

/-- The pair annihilator `P_{Qp} = ∑_{i, j} (b_{Qp}(i, j) / √2) a_j a_i` at flux `Q`, summed
over all ordered pairs of modes `i, j` of `0, …, Q`, where `b_{Qp}` is the spherical pair
coefficient and `a_i` the fermionic annihilators. -/
noncomputable def sphericalPairAnnihilator (Q p : ℕ) :
    sphericalFockSpace Q →ₗ[ℂ] sphericalFockSpace Q :=
  ∑ i : Fin (Q + 1), ∑ j : Fin (Q + 1),
    ((sphericalPairCoefficient Q p i j / Real.sqrt 2 : ℝ) : ℂ) •
      (sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i)

/-- The Hamiltonian `H_Q = ∑_{0 ≤ p < 2Q - 1} P_{Qp}^* P_{Qp}` at flux `Q`, where `P_{Qp}` is
the pair annihilator and `P_{Qp}^*` its adjoint; with natural subtraction in `2 * Q - 1`, the
sum is empty at zero flux. -/
noncomputable def sphericalHamiltonian (Q : ℕ) :
    sphericalFockSpace Q →ₗ[ℂ] sphericalFockSpace Q :=
  ∑ p ∈ Finset.range (2 * Q - 1),
    (LinearMap.adjoint (sphericalPairAnnihilator Q p)).comp (sphericalPairAnnihilator Q p)

/-- The energy `∑_{0 ≤ p < 2Q - 1} ‖P_{Qp} x‖ ^ 2` of a vector `x` of the occupation space at
flux `Q`, where `P_{Qp}` is the pair annihilator; with natural subtraction in `2 * Q - 1`, the
sum is empty at zero flux, where the energy is therefore zero. -/
noncomputable def sphericalEnergy (Q : ℕ) (x : sphericalFockSpace Q) : ℝ :=
  ∑ p ∈ Finset.range (2 * Q - 1), ‖sphericalPairAnnihilator Q p x‖ ^ 2

/-- Vectors supported on occupations of cardinality `k`. -/
def sphericalParticleSector (Q k : ℕ) : Submodule ℂ (sphericalFockSpace Q) where
  carrier := {x | ∀ A, A.card ≠ k → x A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy A hA
    simp [hx A hA, hy A hA]
  smul_mem' := by
    intro c x hx A hA
    simp [hx A hA]

/-- Unit vectors in the `k`-particle sector. -/
def sphericalUnitSector (Q k : ℕ) : Set (sphericalFockSpace Q) :=
  {x | x ∈ sphericalParticleSector Q k ∧ ‖x‖ ^ 2 = 1}

/-- The zero-energy kernel within the particle sector. -/
noncomputable def sphericalSectorKernel (Q k : ℕ) : Submodule ℂ (sphericalFockSpace Q) :=
  sphericalParticleSector Q k ⊓ LinearMap.ker (sphericalHamiltonian Q)

/-! ## B. Anticommutation and the ordered-pair expression -/

private lemma annihilator_basis (Q : ℕ) (j : Fin (Q + 1)) (A : sphericalOccupation Q) :
    sphericalAnnihilator Q j (sphericalOccupationBasis Q A) =
      if j ∈ A then
        (-1 : ℂ) ^ (A.filter (fun i => i < j)).card • sphericalOccupationBasis Q (A.erase j)
      else 0 := by
  have h := (sphericalOccupationBasis Q).toBasis.constr_basis ℂ
    (fun A : sphericalOccupation Q => if j ∈ A then
      (-1 : ℂ) ^ (A.filter (fun i => i < j)).card • sphericalOccupationBasis Q (A.erase j)
      else 0) A
  rw [OrthonormalBasis.coe_toBasis] at h
  exact h

private lemma card_filter_lt_erase {Q : ℕ} (A : sphericalOccupation Q) {i j : Fin (Q + 1)}
    (hj : j ∈ A) :
    (A.filter (fun k => k < i)).card =
      ((A.erase j).filter (fun k => k < i)).card + if j < i then 1 else 0 := by
  rw [Finset.filter_erase]
  split_ifs with hji
  · rw [Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, hji⟩)]
  · rw [Finset.erase_eq_of_notMem (s := A.filter (fun k => k < i)) (a := j)
      (fun h => hji (Finset.mem_filter.1 h).2), add_zero]

/-- Annihilators of distinct modes anticommute. -/
private lemma annihilator_anticomm (Q : ℕ) {i j : Fin (Q + 1)} (hij : i ≠ j) :
    (sphericalAnnihilator Q i).comp (sphericalAnnihilator Q j) =
      -((sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i)) := by
  refine (sphericalOccupationBasis Q).toBasis.ext fun A => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.neg_apply,
    annihilator_basis]
  by_cases hjA : j ∈ A <;> by_cases hiA : i ∈ A
  · have hi' : i ∈ A.erase j := Finset.mem_erase.2 ⟨hij, hiA⟩
    have hj' : j ∈ A.erase i := Finset.mem_erase.2 ⟨hij.symm, hjA⟩
    simp only [hjA, hiA, ite_true, map_smul, annihilator_basis, hi', hj', smul_smul,
      Finset.erase_right_comm (s := A) (a := i) (b := j)]
    rw [← neg_smul]
    congr 1
    rw [card_filter_lt_erase A (i := i) hjA, card_filter_lt_erase A (i := j) hiA]
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [h, ite_true, not_lt.2 h.le, ite_false, pow_add, pow_one, add_zero]
      ring
    · simp only [h, ite_true, not_lt.2 h.le, ite_false, pow_add, pow_one, add_zero]
      ring
  · have hi' : i ∉ A.erase j := fun h => hiA (Finset.mem_of_mem_erase h)
    simp [hjA, hiA, hi', annihilator_basis]
  · have hj' : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
    simp [hjA, hiA, hj', annihilator_basis]
  · simp [hjA, hiA]

private lemma pairCoefficient_self (Q p : ℕ) (i : Fin (Q + 1)) :
    sphericalPairCoefficient Q p i i = 0 := by
  simp [sphericalPairCoefficient]

private lemma pairCoefficient_swap (Q p : ℕ) (i j : Fin (Q + 1)) :
    sphericalPairCoefficient Q p j i = -sphericalPairCoefficient Q p i j := by
  unfold sphericalPairCoefficient
  rw [add_comm j.val i.val]
  split_ifs
  · rw [show (Q.descFactorial j.val : ℝ) * (Q.descFactorial i.val : ℝ) * (p.factorial : ℝ) /
          ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) * (j.val.factorial : ℝ) *
            (i.val.factorial : ℝ)) =
        (Q.descFactorial i.val : ℝ) * (Q.descFactorial j.val : ℝ) * (p.factorial : ℝ) /
          ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) * (i.val.factorial : ℝ) *
            (j.val.factorial : ℝ)) by ring]
    ring
  · simp

/-- A double sum over `Fin n` splits into the pairs `i < j`, each taken in both orders, and the
diagonal. -/
private lemma sum_sum_eq_upper {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    ∑ i, ∑ j, f i j =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i j + f j i) + ∑ i, f i i := by
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have hlow : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) :=
    Finset.sum_comm
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0) +
          (if i = j then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = ∑ i, ∑ j, (if i < j then f i j else 0) + ∑ i, ∑ j, (if j < i then f i j else 0) +
          ∑ i, ∑ j, (if i = j then f i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (if i < j then f i j + f j i else 0) + ∑ i, f i i := by
        rw [hlow, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ite_true]
    _ = _ := by
        simp only [Finset.sum_filter]

/-- The ordered-pair annihilator as a sum over the pairs `i < j` with coefficient `√2 b`. -/
private lemma pairAnnihilator_upper (Q p : ℕ) :
    sphericalPairAnnihilator Q p =
      ∑ i : Fin (Q + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (Q + 1) => i < j),
        ((Real.sqrt 2 * sphericalPairCoefficient Q p i j : ℝ) : ℂ) •
          (sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i) := by
  unfold sphericalPairAnnihilator
  rw [sum_sum_eq_upper]
  have hdiag : ∑ i : Fin (Q + 1),
      ((sphericalPairCoefficient Q p i i / Real.sqrt 2 : ℝ) : ℂ) •
        (sphericalAnnihilator Q i).comp (sphericalAnnihilator Q i) = 0 := by
    simp [pairCoefficient_self]
  rw [hdiag, add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.1 hj).2
  rw [pairCoefficient_swap, annihilator_anticomm Q hij.ne, smul_neg, ← neg_smul, ← add_smul]
  congr 1
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_add]
  congr 1
  have key : (√2)⁻¹ = √2 / 2 := by
    rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ h2]
    linear_combination -hs
  simp only [div_eq_mul_inv, key]
  ring

/-! ## C. Sector energies and gaps -/

/-- The spherical Laughlin ground energies, neutral gaps, and charge gaps at fixed flux.
The data are the three real-valued functions of the particle number. Ground energy is
the infimum of the energy on the unit sector; the neutral gap restricts to vectors
orthogonal to the sector's zero-energy kernel. Real infima of empty sets are zero.
The charge gap is the second difference at the same flux, with natural subtraction
in `k - 1`. In the charge–neutral results `Q = 3 * (n - 1)` and `n ≥ 2`, so the neighboring
sector indices are available at the same flux.

The ordered-pair annihilator also has the equivalent `i < j` expression with
coefficient `√2 b`, recorded below with the same order `aⱼ aᵢ`.

Source: OpenAI Math, *A Fock-space inequality and the Laughlin spectral gap*,
"Charge versus neutral gap at fixed flux",
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/build/sections/06-gap.tex#L102-L122.
The occupation-space and pair-operator conventions are those specified in the
same source's `lean/OAI/Analysis/Laughlin/Charge/Model.lean` and
`lean/OAI/Analysis/Laughlin/Model.lean`. -/
@[nolint defsWithUnderscore]
noncomputable def sphericalLaughlin_sectorEnergiesAndGaps (Q : ℕ) :
    {E : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) //
      (∀ p ∈ Finset.range (2 * Q - 1), sphericalPairAnnihilator Q p =
        ∑ i : Fin (Q + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (Q + 1) => i < j),
          ((Real.sqrt 2 * sphericalPairCoefficient Q p i j : ℝ) : ℂ) •
            (sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i)) ∧
      ∀ k : ℕ,
        E.1 k = sInf (sphericalEnergy Q '' sphericalUnitSector Q k) ∧
        E.2.1 k = sInf (sphericalEnergy Q ''
          (sphericalUnitSector Q k ∩ (sphericalSectorKernel Q k).orthogonal)) ∧
        E.2.2 k = E.1 (k + 1) + E.1 (k - 1) - 2 * E.1 k} :=
  ⟨(fun k => sInf (sphericalEnergy Q '' sphericalUnitSector Q k),
    fun k => sInf (sphericalEnergy Q ''
      (sphericalUnitSector Q k ∩ (sphericalSectorKernel Q k).orthogonal)),
    fun k => sInf (sphericalEnergy Q '' sphericalUnitSector Q (k + 1)) +
      sInf (sphericalEnergy Q '' sphericalUnitSector Q (k - 1)) -
        2 * sInf (sphericalEnergy Q '' sphericalUnitSector Q k)),
    by exact ⟨fun p _ => pairAnnihilator_upper Q p, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

end WantedExt.Physics
