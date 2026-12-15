/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.BooleanCubeRectangles
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rank orders of three-locus systems

A genotype of a biallelic three-locus system is the set of its loci carrying allele `1`, and a
rank order of the eight genotypes with respect to fitness is a total order of them, recorded here
by the rank of each genotype. A rank order has sign epistasis when the sign of the effect of a
mutation at one locus depends on the genetic background, that is, when it has a rectangular
perturbation of size one in the sense of `CubeRectangle.sideProduct`. It is compatible with
additive fitness when some fitness in which the effects of individual mutations sum induces it.
There are `8! = 40320` rank orders (`card_rankOrder`).

## References

* Kristina Crona, *Sign epistasis and the geometry of interactions*, arXiv:1802.05228v1 (2018),
  §1 (sign epistasis) and §2 (rank orders, Definition 2.2 of rectangular perturbations, and the
  three-locus rank orders); published as *Rank orders and signed interactions in evolutionary
  biology*, eLife 9 (2020) e51004.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ThreeLocusRankOrders

open Finset

/-- A rank order of the genotypes of a biallelic three-locus system with respect to fitness. A
genotype is the set of its loci carrying allele `1`, and the order assigns to each of the eight
genotypes its rank in `Fin 8`, a higher rank meaning a higher fitness; distinct genotypes have
distinct ranks, so the order is total and has no ties.

Source: [K. Crona, *Sign epistasis and the geometry of interactions* (§2, p. 2)][crona2018sign]. -/
abbrev RankOrder := Finset (Fin 3) ≃ Fin 8

/-- A rank order has *sign epistasis* when the sign of the effect of a mutation at some locus
depends on the genetic background: replacing the allele at one locus, from a genotype `s` and from
the genotype `s ∆ b` that differs from it at a nonempty set `b` of other loci, changes the rank
in opposite directions. This is a rectangular perturbation of size one, read with the ranks as
fitness values through `CubeRectangle.sideProduct`.

Source: [K. Crona, *Sign epistasis and the geometry of interactions* (§1, p. 1, and §2,
Definition 2.2, p. 3)][crona2018sign]. -/
def HasSignEpistasis (r : RankOrder) : Prop :=
  ∃ s a b : Finset (Fin 3), a.card = 1 ∧ b.Nonempty ∧ Disjoint a b ∧
    CubeRectangle.sideProduct (fun g => ((r g : ℕ) : ℝ)) s a b < 0

/-- A rank order is *compatible with additive fitness* when some additive fitness induces it:
fitness values `w g = w₀ + ∑_{i ∈ g} e i`, in which the effects `e i` of the individual
mutations sum, ordered exactly as the ranks are. The source speaks of rank orders compatible
with additive fitness but does not define additive fitness; this additive form is introduced
here.

Source: [K. Crona, *Sign epistasis and the geometry of interactions*
(§2, pp. 4–5)][crona2018sign]. -/
def IsAdditiveCompatible (r : RankOrder) : Prop :=
  ∃ (w₀ : ℝ) (e : Fin 3 → ℝ), ∀ g h : Finset (Fin 3),
    r g < r h ↔ w₀ + ∑ i ∈ g, e i < w₀ + ∑ i ∈ h, e i

/-- There are `8! = 40320` rank orders of the eight genotypes of a biallelic three-locus system.

Source: [K. Crona, *Sign epistasis and the geometry of interactions* (§2, p. 5)][crona2018sign]. -/
theorem card_rankOrder : Nat.card RankOrder = 40320 := by
  have h8 : Fintype.card (Finset (Fin 3)) = Fintype.card (Fin 8) := by
    simp [Fintype.card_finset]
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h8)]
  simp [Fintype.card_finset, Nat.factorial]

end Domains.Biology.PopulationGenetics.ThreeLocusRankOrders
