/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.SelmerGroup

/-!
# Selmer groups of a discrete divisible representation

Membership in the Tate-Shafarevich group along comparison maps, the case of Mathlib's
Tate-Shafarevich group, and the exact sequence `0 → M^G/m → Sel_m → Ш[m] → 0` read pointwise: the
kernel of the Kummer map into the Selmer group, the injectivity of the induced map on the quotient,
exactness in the middle as `Function.Exact`, and the surjectivity onto the `m`-torsion.
-/

open CategoryTheory
open scoped Pointwise

universe v w

namespace MathlibExtTest.SelmerGroup

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{v} ℤ G) {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i)

example (m : ℕ) (c : (continuousCohomology 1 (M.torsionBy m)).toModuleCat) :
    c ∈ M.selmerGroup φ loc m ↔ ∀ i, (ContinuousCohomology.map (φ i) (loc i) 1).hom
      ((ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) 1).hom c) = 0 :=
  ContinuousCohomology.mem_tateShafarevichAlong _ _ _ _

example {K : Type v} [Field K] (f : V → Type v) [∀ i, Field (f i)] [∀ i, Algebra K (f i)]
    (A : TopRep.{v} ℤ (Field.absoluteGaloisGroup K)) (x : continuousCohomology 1 A) :
    x ∈ ContinuousCohomology.tateShafarevich f A 1 ↔ ∀ i, (ContinuousCohomology.map
      (Field.absoluteGaloisGroup.map (algebraMap K (f i))) (𝟙 _) 1).hom x = 0 := by
  rw [ContinuousCohomology.tateShafarevich_eq_tateShafarevichAlong]
  exact ContinuousCohomology.mem_tateShafarevichAlong _ _ _ _

variable [LocallyCompactSpace G] [DiscreteTopology M] [M.IsDiscreteDivisible {m | m ≠ 0}] {m : ℕ}

example (hm : m ≠ 0) (w : (TopRep.invariantsFunctor ℤ G).obj M) :
    M.kummerMapSelmer (𝓜 := {m | m ≠ 0}) φ loc hm w = 0 ↔
      ∃ u : (TopRep.invariantsFunctor ℤ G).obj M, m • u = w := by
  rw [← AddMonoidHom.mem_ker, M.ker_kummerMapSelmer φ loc (𝓜 := {m | m ≠ 0}) hm,
    AddSubgroup.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, trivial, h⟩⟩

example (hm : m ≠ 0) :
    Function.Injective
      (QuotientAddGroup.kerLift (M.kummerMapSelmer (𝓜 := {m | m ≠ 0}) φ loc hm)) :=
  QuotientAddGroup.kerLift_injective _

example (hm : m ≠ 0) :
    Function.Exact (M.kummerMapSelmer (𝓜 := {m | m ≠ 0}) φ loc hm) (M.selmerToSha φ loc m) :=
  AddMonoidHom.exact_iff.2 (M.range_kummerMapSelmer φ loc (𝓜 := {m | m ≠ 0}) hm).symm

example (hm : m ≠ 0) (x : ContinuousCohomology.tateShafarevichAlong φ loc 1)
    (hx : (m : ℤ) • x = 0) : ∃ c, M.selmerToSha φ loc m c = x :=
  AddMonoidHom.mem_range.1 ((M.range_selmerToSha φ loc (𝓜 := {m | m ≠ 0}) hm).symm ▸ hx)

end MathlibExtTest.SelmerGroup
