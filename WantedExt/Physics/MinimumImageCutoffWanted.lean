/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace WantedExt.Physics

/-- **Cut-off restriction of the minimum image convention.** Let `Λ` be a discrete,
full-rank lattice in Euclidean `d`-space, where `d ≥ 1`, and write `λ = ZLattice.firstMinimum Λ`.
The first minimum is positive and is attained by a nonzero lattice vector. For `r_c > 0` and
`r_c < λ / 2`, at most one periodic image `y + v`, with `v ∈ Λ`, lies in the closed ball of
radius `r_c` about `x`. If an image lies in that ball, it is strictly closer than every other
image, so it is the unique nearest image, including exclusion of distance ties.

The relative decoding radius `r_c / λ` is less than `1 / 2`; translating by `-y` gives the
bounded-distance problem with target `x - y`. For a rectangular box with positive edge lengths
`L i`, the lattice is the integer span of the coordinate vectors `L i • eᵢ`, its first minimum
is `minᵢ L i`, and the same conclusions hold when `r_c < (minᵢ L i) / 2`. The finite minimum
is written `sInf (Set.range L)`.

Sources: H. Bennett and C. Peikert, *Hardness of Bounded Distance Decoding on Lattices in
ℓₚ Norms*, CCC 2020, LIPIcs 169, Article 36, Section 1, p. 36:2,
doi:10.4230/LIPIcs.CCC.2020.36; GROMACS development team, *GROMACS Reference Manual*,
version 2026.4, Algorithms, “Periodic boundary conditions”, “Cut-off restrictions”. -/
public theorem_wanted minimumImage_cutoffRestriction (d : ℕ) (hd : 0 < d) :
    let cutoffImages : Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ → Prop := fun Λ r_c =>
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (∀ v ∈ Λ, ∀ w ∈ Λ,
          dist x (y + v) ≤ r_c → dist x (y + w) ≤ r_c → v = w) ∧
        (∀ v ∈ Λ, dist x (y + v) ≤ r_c → ∀ w ∈ Λ, w ≠ v →
          dist x (y + v) < dist x (y + w))
    (∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
        [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      0 < ZLattice.firstMinimum Λ ∧
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < ZLattice.firstMinimum Λ / 2 →
        r_c / ZLattice.firstMinimum Λ < 1 / 2 ∧ cutoffImages Λ r_c) ∧
    ∀ (L : Fin d → ℝ), (∀ i, 0 < L i) →
      let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i))))
      ZLattice.firstMinimum Λ = sInf (Set.range L) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < sInf (Set.range L) / 2 → cutoffImages Λ r_c

end WantedExt.Physics
