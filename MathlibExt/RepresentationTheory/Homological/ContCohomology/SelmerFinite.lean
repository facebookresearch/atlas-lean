/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.SelmerGroup

/-! # Finiteness of Selmer groups, Tate-Shafarevich torsion and Kummer quotients

Let `G` be a locally compact topological group, `M` a discrete topological representation of `G`
over `ℤ` that is discrete divisible for a set `𝓜` of natural numbers, `φ` and `loc` a family of
local comparison maps, and `m ∈ 𝓜`. The exact sequence `0 → M^G/m → Sel_m → Ш[m] → 0` of
`TopRep.ker_kummerMapSelmer`, `TopRep.range_kummerMapSelmer` and `TopRep.range_selmerToSha`
transfers finiteness between its terms: the `m`-Selmer group `M.selmerGroup φ loc m` is finite if
and only if the `m`-torsion of the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong φ loc 1` and the quotient `M^G / m M^G` of the invariants
are both finite (`TopRep.finite_selmerGroup_iff`).

This is Milne, *Arithmetic Duality Theorems*, 2nd ed., Remark I.6.7, p. 77 ("Therefore its subgroup
S_S(K, A)_m is finite when S is finite, and (6.4) then shows that Ш_S(K, A)_m is finite", and "(6.4)
in turn shows that S(K, A)_m is finite"), for the exact sequence of Proposition I.6.4, p. 75, with
the Selmer and Tate-Shafarevich groups defined through the given local comparison maps. Cohomology
groups are the underlying `ℤ`-modules of continuous cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe v w

namespace TopRep

section SelmerFinite

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{v} ℤ G) {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i)
  [LocallyCompactSpace G] [DiscreteTopology M] {𝓜 : Set ℕ} [M.IsDiscreteDivisible 𝓜] {m : ℕ}

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `φ` and `loc` be local
comparison maps, and let `m ∈ 𝓜`. Then the `m`-Selmer group `M.selmerGroup φ loc m` is finite if and
only if the `m`-torsion subgroup `AddSubgroup.torsionBy _ m` of the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong φ loc 1` and the quotient of the invariants `M^G` by the
subgroup `m • ⊤` of `m`-th multiples are both finite. -/
theorem finite_selmerGroup_iff (hm : m ∈ 𝓜) :
    Finite (M.selmerGroup φ loc m) ↔
      Finite (AddSubgroup.torsionBy (ContinuousCohomology.tateShafarevichAlong φ loc 1) m) ∧
        Finite ((TopRep.invariantsFunctor ℤ G).obj M ⧸
          m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ G).obj M))) := by
  constructor
  · intro _
    constructor
    · rw [← M.range_selmerToSha φ loc hm]
      exact Finite.of_surjective _ (M.selmerToSha φ loc m).rangeRestrict_surjective
    · rw [← M.ker_kummerMapSelmer φ loc hm]
      exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange _).toEquiv.symm
  · rintro ⟨hT, hQ⟩
    have h1 : Finite ((TopRep.invariantsFunctor ℤ G).obj M ⧸
        (M.kummerMapSelmer φ loc hm).ker) := by
      rwa [M.ker_kummerMapSelmer φ loc hm]
    have h2 : Finite (M.selmerToSha φ loc m).ker := by
      rw [← M.range_kummerMapSelmer φ loc hm]
      exact Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange _).toEquiv
    have h3 : Finite (M.selmerToSha φ loc m).range := by
      rwa [M.range_selmerToSha φ loc hm]
    have h4 : Finite (M.selmerGroup φ loc m ⧸ (M.selmerToSha φ loc m).ker) :=
      Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange _).toEquiv.symm
    exact Finite.of_addSubgroup_quotient (M.selmerToSha φ loc m).ker

end SelmerFinite

end TopRep
