/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.BooleanCubeRectangles
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rank orders of three-locus systems without sign epistasis

A genotype of a biallelic three-locus system is the set of its loci carrying allele `1`, and a
rank order of the eight genotypes with respect to fitness is a total order without ties,
recorded here by the rank of each genotype. A rank order has sign epistasis when the sign of
the effect of a mutation at one locus depends on the genetic background, that is, when it has a
rectangular perturbation of size one in the sense of `CubeRectangle.sideProduct`. It is
compatible with additive fitness when some fitness in which the effects of individual mutations
sum induces it. There are `8! = 40320` rank orders (`card_rankOrder`), and we state Crona's count
(`card_rankOrders_noSignEpistasis_additive`): exactly `384` of them have no sign epistasis and
exactly `96` are compatible with additive fitness.

## References

* Kristina Crona, *Rank orders and signed interactions in evolutionary biology*, eLife 9:e51004
  (2020), doi:10.7554/eLife.51004, Results (definitions of a rank order, sign epistasis, additive
  fitness and rectangular perturbations; the three-locus enumeration).
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.ThreeLocusRankOrdersWanted

open Finset

/-- A rank order of the genotypes of a biallelic three-locus system with respect to fitness. A
genotype is the set of its loci carrying allele `1`, and the order assigns to each of the eight
genotypes its rank in `Fin 8`, a higher rank meaning a higher fitness; distinct genotypes have
distinct ranks, so no two genotypes have equal fitness.

Source: [K. Crona, *Rank orders and signed interactions in evolutionary biology*
(Results)][crona2020rank]. -/
abbrev RankOrder := Finset (Fin 3) ≃ Fin 8

/-- A rank order has *sign epistasis* when the sign of the effect of a mutation at some locus
depends on the genetic background: replacing the allele at one locus, from a genotype `s` and from
the genotype `s ∆ b` that differs from it at a nonempty set `b` of other loci, changes the rank
in opposite directions. This is a rectangular perturbation of size one, read with the ranks as
fitness values through `CubeRectangle.sideProduct`.

Source: [K. Crona, *Rank orders and signed interactions in evolutionary biology*
(Results)][crona2020rank]. -/
def HasSignEpistasis (r : RankOrder) : Prop :=
  ∃ s a b : Finset (Fin 3), a.card = 1 ∧ b.Nonempty ∧ Disjoint a b ∧
    CubeRectangle.sideProduct (fun g => ((r g : ℕ) : ℝ)) s a b < 0

/-- A rank order is *compatible with additive fitness* when some additive fitness induces it:
fitness values `w g = w₀ + ∑_{i ∈ g} e i`, in which the effects `e i` of the individual
mutations sum, ordered exactly as the ranks are.

Source: [K. Crona, *Rank orders and signed interactions in evolutionary biology*
(Results)][crona2020rank]. -/
def IsAdditiveCompatible (r : RankOrder) : Prop :=
  ∃ (w₀ : ℝ) (e : Fin 3 → ℝ), ∀ g h : Finset (Fin 3),
    r g < r h ↔ w₀ + ∑ i ∈ g, e i < w₀ + ∑ i ∈ h, e i

/-- There are `8! = 40320` rank orders of the eight genotypes of a biallelic three-locus system.

Source: [K. Crona, *Rank orders and signed interactions in evolutionary biology*
(Results)][crona2020rank]. -/
theorem card_rankOrder : Nat.card RankOrder = 40320 := by
  have h8 : Fintype.card (Finset (Fin 3)) = Fintype.card (Fin 8) := by
    simp [Fintype.card_finset]
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h8)]
  simp [Fintype.card_finset, Nat.factorial]

/-- **Three-locus rank orders without sign epistasis.** Of the `8! = 40320` rank orders of the
eight genotypes of a biallelic three-locus system (`card_rankOrder`), exactly `384` have no sign
epistasis, and exactly `96` are compatible with additive fitness; every rank order compatible
with additive fitness has no sign epistasis, so these `96` are among the `384`.

Source: [K. Crona, *Rank orders and signed interactions in evolutionary biology*
(Results, three-locus enumeration)][crona2020rank]. The source attributes the count `384` to
Crona et al. (2017) and verified the count `96` by applying order perturbations and by
inspection. -/
public theorem_wanted card_rankOrders_noSignEpistasis_additive :
    Nat.card {r : RankOrder // ¬ HasSignEpistasis r} = 384 ∧
      Nat.card {r : RankOrder // IsAdditiveCompatible r} = 96 ∧
      ∀ r : RankOrder, IsAdditiveCompatible r → ¬ HasSignEpistasis r

end WantedExt.Biology.PopulationGenetics.ThreeLocusRankOrdersWanted
