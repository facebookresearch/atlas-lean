/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.KummerMap
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-! # Selmer groups of a discrete divisible representation

Let `G` be a topological group, `M` a topological representation of `G` over `ℤ`, and, for each `i`
in an index type `V`, a topological group `H i`, a continuous homomorphism `φ i : H i →ₜ* G` and a
morphism `loc i : res (φ i) M ⟶ N i` of topological representations of `H i`: a family of local
comparison maps, as for a global field `K`, its completions and the points of an abelian variety
over their algebraic closures.

* `ContinuousCohomology.tateShafarevichAlong φ loc n` is the subgroup of the classes of `Hⁿ(G, M)`
  whose image under the map induced by `φ i` and `loc i` vanishes for every `i`. Mathlib's
  `ContinuousCohomology.tateShafarevich` is the case where every `loc i` is the identity
  (`ContinuousCohomology.tateShafarevich_eq_tateShafarevichAlong`).
* For a natural number `m`, `TopRep.selmerGroup M φ loc m` is the preimage of
  `tateShafarevichAlong φ loc 1` under the map `H¹(G, M[m]) → H¹(G, M)` induced by the inclusion of
  the `m`-torsion, and `TopRep.selmerToSha` is that map, from the Selmer group to the
  Tate-Shafarevich group.

When `G` is locally compact and `M` is discrete divisible for a set `𝓜` with `m ∈ 𝓜`, the Kummer map
`TopRep.kummerMap` lands in the Selmer group (`TopRep.range_kummerMap_le_selmerGroup`), which gives
`TopRep.kummerMapSelmer`, and the sequence `0 → M^G/m → Sel_m → Ш[m] → 0` is exact: the kernel of
`kummerMapSelmer` is `m • ⊤` (`TopRep.ker_kummerMapSelmer`), its range is the kernel of
`selmerToSha` (`TopRep.range_kummerMapSelmer`), and the range of `selmerToSha` is the `m`-torsion of
the Tate-Shafarevich group (`TopRep.range_selmerToSha`). This is Milne, *Arithmetic Duality
Theorems*, 2nd ed., Proposition I.6.4 and its proof, p. 75, with the Selmer and Tate-Shafarevich
groups of p. 75 defined through the given local comparison maps. Cohomology groups are the
underlying `ℤ`-modules of continuous cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe v w

namespace ContinuousCohomology

section Along

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : TopRep.{v} ℤ G} {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i)

/-- The Tate-Shafarevich group of a topological representation `M` of `G` over `ℤ` along a family
of local comparison maps, the continuous homomorphisms `φ i : H i →ₜ* G` and the morphisms
`loc i : res (φ i) M ⟶ N i`: the classes of `Hⁿ(G, M)` whose image under
`ContinuousCohomology.map (φ i) (loc i) n` vanishes for every `i`. -/
noncomputable def tateShafarevichAlong (n : ℕ) : AddSubgroup (continuousCohomology n M) :=
  ⨅ i, (map (φ i) (loc i) n).hom.toAddMonoidHom.ker

-- Membership in the Tate-Shafarevich group along the comparison maps, by definition.
@[simp]
theorem mem_tateShafarevichAlong (n : ℕ) (x : continuousCohomology n M) :
    x ∈ tateShafarevichAlong φ loc n ↔ ∀ i, (map (φ i) (loc i) n).hom x = 0 :=
  AddSubgroup.mem_iInf

end Along

/-- Mathlib's Tate-Shafarevich group `ContinuousCohomology.tateShafarevich f A n` of a Galois module
`A` over `K`, relative to a family `f` of field extensions of `K`, is the Tate-Shafarevich group
along the maps `Field.absoluteGaloisGroup.map (algebraMap K (f i))` and the identity morphisms of
the restrictions of `A`. -/
theorem tateShafarevich_eq_tateShafarevichAlong {K : Type v} [Field K] {V : Type w}
    (f : V → Type v) [∀ i, Field (f i)] [∀ i, Algebra K (f i)]
    (A : TopRep.{v} ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    tateShafarevich f A n = tateShafarevichAlong
      (fun i => Field.absoluteGaloisGroup.map (algebraMap K (f i)))
      (fun i => 𝟙 (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K (f i)) :
        Field.absoluteGaloisGroup (f i) →* Field.absoluteGaloisGroup K) A)) n :=
  rfl

end ContinuousCohomology

namespace TopRep

section Selmer

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : TopRep.{v} ℤ G) {V : Type w} {H : V → Type v} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] (φ : ∀ i, H i →ₜ* G)
  {N : ∀ i, TopRep.{v} ℤ (H i)} (loc : ∀ i, TopRep.res (φ i : H i →* G) M ⟶ N i) (m : ℕ)

/-- The `m`-Selmer group of a topological representation `M` of `G` over `ℤ` along the local
comparison maps `φ` and `loc`: the preimage of the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong φ loc 1` under the map `H¹(G, M[m]) → H¹(G, M)` on
continuous cohomology induced by the inclusion `M.torsionByι m` of the `m`-torsion. -/
noncomputable def selmerGroup :
    AddSubgroup (continuousCohomology 1 (M.torsionBy m)).toModuleCat :=
  (ContinuousCohomology.tateShafarevichAlong φ loc 1).comap
    (ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) 1).hom.toAddMonoidHom

/-- The map from the `m`-Selmer group `M.selmerGroup φ loc m` to the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong φ loc 1`: the restriction of the map
`H¹(G, M[m]) → H¹(G, M)` induced by the inclusion `M.torsionByι m` of the `m`-torsion. -/
noncomputable def selmerToSha :
    M.selmerGroup φ loc m →+ ContinuousCohomology.tateShafarevichAlong φ loc 1 :=
  ((ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) 1).hom.toAddMonoidHom
    |>.comp (M.selmerGroup φ loc m).subtype).codRestrict _ fun c => c.2

-- The value of `selmerToSha`, by definition.
theorem coe_selmerToSha_apply (c : M.selmerGroup φ loc m) :
    (M.selmerToSha φ loc m c : (continuousCohomology 1 M).toModuleCat) =
      (ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) 1).hom c :=
  rfl

variable [LocallyCompactSpace G] [DiscreteTopology M] {𝓜 : Set ℕ} [M.IsDiscreteDivisible 𝓜] {m}

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `φ` and `loc` be local
comparison maps, and let `m ∈ 𝓜`. Then the range of the Kummer map `M.kummerMap hm` is contained in
the `m`-Selmer group `M.selmerGroup φ loc m`. -/
theorem range_kummerMap_le_selmerGroup (hm : m ∈ 𝓜) :
    (M.kummerMap hm).range ≤ M.selmerGroup φ loc m := by
  intro c hc
  rw [M.range_kummerMap hm] at hc
  have h0 : (ContinuousCohomology.map (X := M.torsionBy m) (.id _)
      (M.torsionByι m) 1).hom c = 0 := hc
  change (ContinuousCohomology.map (X := M.torsionBy m) (.id _) (M.torsionByι m) 1).hom c ∈
    ContinuousCohomology.tateShafarevichAlong φ loc 1
  rw [h0]
  exact zero_mem _

/-- The Kummer map `M.kummerMap hm` of a discrete divisible topological representation `M`, for
`m ∈ 𝓜`, with codomain restricted to the `m`-Selmer group `M.selmerGroup φ loc m`
(`TopRep.range_kummerMap_le_selmerGroup`). -/
noncomputable def kummerMapSelmer (hm : m ∈ 𝓜) :
    (TopRep.invariantsFunctor ℤ G).obj M →+ M.selmerGroup φ loc m :=
  (M.kummerMap hm).codRestrict _ fun w => M.range_kummerMap_le_selmerGroup φ loc hm ⟨w, rfl⟩

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `φ` and `loc` be local
comparison maps, and let `m ∈ 𝓜`. Then the kernel of the Kummer map into the `m`-Selmer group,
`M.kummerMapSelmer φ loc hm`, is `m • ⊤`, the subgroup of `m`-th multiples of invariant elements of
`M`. -/
theorem ker_kummerMapSelmer (hm : m ∈ 𝓜) :
    (M.kummerMapSelmer φ loc hm).ker =
      m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ G).obj M)) := by
  rw [kummerMapSelmer, AddMonoidHom.ker_codRestrict]
  exact M.ker_kummerMap hm

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `φ` and `loc` be local
comparison maps, and let `m ∈ 𝓜`. Then the range of the Kummer map into the `m`-Selmer group,
`M.kummerMapSelmer φ loc hm`, is the kernel of the map `M.selmerToSha φ loc m` from the Selmer group
to the Tate-Shafarevich group. -/
theorem range_kummerMapSelmer (hm : m ∈ 𝓜) :
    (M.kummerMapSelmer φ loc hm).range = (M.selmerToSha φ loc m).ker := by
  ext c
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, ← Subtype.coe_inj, coe_selmerToSha_apply,
    ZeroMemClass.coe_zero]
  refine (exists_congr fun w => Subtype.ext_iff).trans ?_
  exact AddMonoidHom.mem_range.symm.trans ((SetLike.ext_iff.1 (M.range_kummerMap hm) c.1).trans
    Iff.rfl)

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `φ` and `loc` be local
comparison maps, and let `m ∈ 𝓜`. Then the range of the map `M.selmerToSha φ loc m` from the
`m`-Selmer group to the Tate-Shafarevich group `ContinuousCohomology.tateShafarevichAlong φ loc 1`
is the `m`-torsion subgroup `AddSubgroup.torsionBy _ m` of the Tate-Shafarevich group. -/
theorem range_selmerToSha (hm : m ∈ 𝓜) :
    (M.selmerToSha φ loc m).range =
      AddSubgroup.torsionBy (ContinuousCohomology.tateShafarevichAlong φ loc 1) m := by
  have h := M.range_map_torsionByι hm 1
  ext x
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (M.selmerToSha φ loc m c : (continuousCohomology 1 M).toModuleCat) ∈
        Submodule.torsionBy ℤ _ (m : ℤ) := h ▸ LinearMap.mem_range_self _ c.1
    exact show (m : ℤ) • M.selmerToSha φ loc m c = 0 from
      Subtype.ext ((int_smul_eq_zsmul _ _ _).symm.trans
        ((Submodule.mem_torsionBy_iff _ _).1 hc))
  · intro hx
    have hx' : (x : (continuousCohomology 1 M).toModuleCat) ∈
        Submodule.torsionBy ℤ _ (m : ℤ) :=
      (Submodule.mem_torsionBy_iff _ _).2 ((int_smul_eq_zsmul _ _ _).trans
        (congrArg Subtype.val (show (m : ℤ) • x = 0 from hx)))
    rw [← h] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨⟨c, show _ ∈ ContinuousCohomology.tateShafarevichAlong φ loc 1 from hc ▸ x.2⟩,
      Subtype.ext hc⟩

end Selmer

end TopRep
