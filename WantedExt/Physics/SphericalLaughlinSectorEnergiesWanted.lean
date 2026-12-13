/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace WantedExt.Physics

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
public def_wanted sphericalLaughlin_sectorEnergiesAndGaps (Q : ℕ) :
    {E : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) //
      (∀ p ∈ Finset.range (2 * Q - 1), sphericalPairAnnihilator Q p =
        ∑ i : Fin (Q + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (Q + 1) => i < j),
          ((Real.sqrt 2 * sphericalPairCoefficient Q p i j : ℝ) : ℂ) •
            (sphericalAnnihilator Q j).comp (sphericalAnnihilator Q i)) ∧
      ∀ k : ℕ,
        E.1 k = sInf (sphericalEnergy Q '' sphericalUnitSector Q k) ∧
        E.2.1 k = sInf (sphericalEnergy Q ''
          (sphericalUnitSector Q k ∩ (sphericalSectorKernel Q k).orthogonal)) ∧
        E.2.2 k = E.1 (k + 1) + E.1 (k - 1) - 2 * E.1 k}

end WantedExt.Physics
