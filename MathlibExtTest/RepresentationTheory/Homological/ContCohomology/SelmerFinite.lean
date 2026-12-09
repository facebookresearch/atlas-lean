/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.SelmerFinite

/-!
# Finiteness of Selmer groups, Tate-Shafarevich torsion and Kummer quotients

The finiteness characterization along `0 → M^G/m → Sel_m → Ш[m] → 0`, applied for the set of nonzero
natural numbers: a finite Selmer group gives a finite `m`-torsion of the Tate-Shafarevich group and a
finite quotient `M^G / m M^G`, each in one line, and finiteness of these two groups gives back a
finite Selmer group.
-/

open CategoryTheory
open scoped Pointwise

universe v w

namespace MathlibExtTest.SelmerFinite

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{v} ℤ G) {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i)
  [LocallyCompactSpace G] [DiscreteTopology M] [M.IsDiscreteDivisible {m | m ≠ 0}] {m : ℕ}

example (hm : m ≠ 0) (h : Finite (M.selmerGroup φ loc m)) :
    Finite (AddSubgroup.torsionBy (ContinuousCohomology.tateShafarevichAlong φ loc 1) m) :=
  ((M.finite_selmerGroup_iff φ loc (𝓜 := {m | m ≠ 0}) hm).1 h).1

example (hm : m ≠ 0) (h : Finite (M.selmerGroup φ loc m)) :
    Finite ((TopRep.invariantsFunctor ℤ G).obj M ⧸
      m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ G).obj M))) :=
  ((M.finite_selmerGroup_iff φ loc (𝓜 := {m | m ≠ 0}) hm).1 h).2

example (hm : m ≠ 0)
    (hT : Finite (AddSubgroup.torsionBy (ContinuousCohomology.tateShafarevichAlong φ loc 1) m))
    (hQ : Finite ((TopRep.invariantsFunctor ℤ G).obj M ⧸
      m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ G).obj M)))) :
    Finite (M.selmerGroup φ loc m) :=
  (M.finite_selmerGroup_iff φ loc (𝓜 := {m | m ≠ 0}) hm).2 ⟨hT, hQ⟩

end MathlibExtTest.SelmerFinite
