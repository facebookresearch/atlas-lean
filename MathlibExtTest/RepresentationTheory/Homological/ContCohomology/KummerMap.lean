/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.KummerMap

/-!
# The Kummer map of a discrete divisible representation

The kernel of the Kummer map read pointwise, the injectivity of the induced map on the quotient by
`m • ⊤`, exactness of `invariants → H¹(M[m]) → H¹(M)` as `Function.Exact`, and the `m`-torsion of
`Hⁿ(G, M)` as the image of `Hⁿ(G, M[m])`.
-/

open CategoryTheory
open scoped Pointwise

universe v

namespace MathlibExtTest.KummerMap

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (M : TopRep.{v} ℤ G) [DiscreteTopology M] [M.IsDiscreteDivisible {m | m ≠ 0}] {m : ℕ}

example (hm : m ≠ 0) (w : (TopRep.invariantsFunctor ℤ G).obj M) :
    M.kummerMap (𝓜 := {m | m ≠ 0}) hm w = 0 ↔
      ∃ u : (TopRep.invariantsFunctor ℤ G).obj M, m • u = w := by
  rw [← AddMonoidHom.mem_ker, M.ker_kummerMap (𝓜 := {m | m ≠ 0}) hm,
    AddSubgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, trivial, h⟩⟩

example (hm : m ≠ 0) :
    Function.Injective (QuotientAddGroup.kerLift (M.kummerMap (𝓜 := {m | m ≠ 0}) hm)) :=
  QuotientAddGroup.kerLift_injective _

example (hm : m ≠ 0) :
    Function.Exact (M.kummerMap (𝓜 := {m | m ≠ 0}) hm)
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (M.torsionByι m) 1)).hom := by
  intro c
  exact ((SetLike.ext_iff.1 (M.range_kummerMap (𝓜 := {m | m ≠ 0}) hm) c).trans Iff.rfl).symm

example (hm : m ≠ 0) (n : ℕ) (x : continuousCohomology n M) (hx : m • x = 0) :
    ∃ c, (ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) n).hom c = x := by
  have hx' : x ∈ Submodule.torsionBy ℤ (continuousCohomology n M) m :=
    (Submodule.mem_torsionBy_iff _ _).2 ((Nat.cast_smul_eq_nsmul ℤ m x).trans hx)
  rw [← M.range_map_torsionByι (𝓜 := {m | m ≠ 0}) hm n] at hx'
  exact hx'

end MathlibExtTest.KummerMap
