/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteDivisible
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.MapAdditive
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ZeroIsoNaturality

/-! # The Kummer map of a discrete divisible representation

Let `G` be a locally compact topological group, `M` a discrete divisible topological representation
of `G` over `ℤ` for a set `𝓜` of natural numbers (`TopRep.IsDiscreteDivisible`), and `m ∈ 𝓜`. The
Kummer sequence `0 → M[m] → M → M → 0` (`TopRep.kummerShortComplex_contShortExact`) has a long exact
sequence of continuous cohomology. This file proves the two facts about it that the Selmer sequence
uses.

* The image of `Hⁿ(G, M[m]) → Hⁿ(G, M)` is the `m`-torsion of `Hⁿ(G, M)`
  (`TopRep.range_map_torsionByι`): the next map of the sequence is induced by `m • 𝟙 M`, and the map
  on continuous cohomology is additive in the morphism, so it is multiplication by `m`.
* The Kummer map `TopRep.kummerMap`, from the invariants of `M` to `H¹(G, M[m])`, is the connecting
  map of the sequence read through Mathlib's identification `ContinuousCohomology.zeroIso` of `H⁰`
  with the invariants. Its kernel is `m • ⊤` (`TopRep.ker_kummerMap`), so it induces an injection
  of the invariants modulo `m` into `H¹(G, M[m])`, and its range is the kernel of the map
  `H¹(G, M[m]) → H¹(G, M)` induced by the inclusion (`TopRep.range_kummerMap`).

Cohomology groups are the underlying `ℤ`-modules of continuous cohomology. This follows the
argument of Milne, *Arithmetic Duality Theorems*, 2nd ed., the proof of Proposition I.6.4, p. 75,
whose first row is the exact sequence `0 → A(K)^(m) → H¹(G_S, A_m) → H¹(G_S, A)_m → 0`.
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

universe v

namespace TopRep

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (M : TopRep.{v} ℤ G) [DiscreteTopology M] {𝓜 : Set ℕ} [M.IsDiscreteDivisible 𝓜] {m : ℕ}

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, let `m ∈ 𝓜` and let `n` be a
natural number. Then the range of the map `Hⁿ(G, M[m]) → Hⁿ(G, M)` on continuous cohomology induced
by the inclusion `M.torsionByι m` of the `m`-torsion is the `m`-torsion submodule
`Submodule.torsionBy ℤ _ m` of `Hⁿ(G, M)`. -/
theorem range_map_torsionByι (hm : m ∈ 𝓜) (n : ℕ) :
    LinearMap.range (ContinuousCohomology.map (X := M.torsionBy m) (.id _)
        (M.torsionByι m) n).hom.toLinearMap =
      Submodule.torsionBy ℤ (continuousCohomology n M) m := by
  have h := (ContinuousCohomology.mapShortComplex₂_exact
    (M.kummerShortComplex_contShortExact hm) n).moduleCat_range_eq_ker
  ext x
  rw [Submodule.mem_torsionBy_iff]
  refine Iff.trans ?_ (iff_of_eq (congrArg (· = 0) (Nat.cast_smul_eq_nsmul ℤ m x).symm))
  have hx : x ∈ LinearMap.range (ContinuousCohomology.map (X := M.torsionBy m) (.id _)
        (M.torsionByι m) n).hom.toLinearMap ↔
      x ∈ LinearMap.ker (ContinuousCohomology.mapShortComplex₂
        (M.kummerShortComplex m) n).g.hom := by
    rw [← h]
    exact Iff.rfl
  refine hx.trans ?_
  change ((TopRep.homogeneousCochainsFunctor ℤ G ⋙
    HomologicalComplex.homologyFunctor _ _ n).map (m • 𝟙 M)).hom x = 0 ↔ _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, TopModuleCat.hom_nsmul]
  exact Iff.rfl

omit [LocallyCompactSpace G] [DiscreteTopology M] in
-- The map on `H⁰` induced by multiplication by `m` is multiplication by `m` on invariants.
private lemma zeroIso_hom_map_nsmul (m : ℕ)
    (x : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 0 M)) :
    (ContinuousCohomology.zeroIso M).hom ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _) (m • 𝟙 M) 0) x) =
      m • (ContinuousCohomology.zeroIso M).hom x :=
  Subtype.ext (congrArg Subtype.val (ConcreteCategory.congr_hom
    (ContinuousCohomology.map_id_comp_zeroIso_hom (m • 𝟙 M)) x))

/-- The Kummer map of a discrete divisible topological representation `M` of a locally compact
group `G` over `ℤ`, for `m ∈ 𝓜`: the map from the invariants `(TopRep.invariantsFunctor ℤ G).obj M`
of `M` to the underlying `ℤ`-module of `continuousCohomology 1 (M.torsionBy m)` that sends an
invariant element to the image, under the connecting map
`ContinuousCohomology.δ (M.kummerShortComplex_contShortExact hm) 0 1 rfl` of the Kummer sequence
`0 → M[m] → M → M → 0`, of its inverse image under `ContinuousCohomology.zeroIso M`. -/
noncomputable def kummerMap (hm : m ∈ 𝓜) :
    (TopRep.invariantsFunctor ℤ G).obj M →+
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1 (M.torsionBy m)) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.zeroIso M).inv ≫
    ContinuousCohomology.δ (M.kummerShortComplex_contShortExact hm) 0 1 rfl).hom.toAddMonoidHom

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, and let `m ∈ 𝓜`. Then the kernel
of the Kummer map `M.kummerMap hm` is `m • ⊤`, the subgroup of `m`-th multiples of invariant
elements of `M`. -/
theorem ker_kummerMap (hm : m ∈ 𝓜) :
    (M.kummerMap hm).ker = m • (⊤ : AddSubgroup ((TopRep.invariantsFunctor ℤ G).obj M)) := by
  have hS := M.kummerShortComplex_contShortExact hm
  ext v
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (ContinuousCohomology.mapShortComplex₃_exact hS (i := 0) rfl)
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.zeroIso M).inv v) hv
    refine ⟨(ContinuousCohomology.zeroIso M).hom x, trivial, ?_⟩
    refine (M.zeroIso_hom_map_nsmul m x).symm.trans ?_
    exact (congrArg (fun z => (ContinuousCohomology.zeroIso M).hom z) hx).trans
      (Iso.inv_hom_id_apply _ _)
  · rintro ⟨w, -, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
        (continuousCohomology 0 M), (ContinuousCohomology.zeroIso M).hom y = w :=
      ⟨_, Iso.inv_hom_id_apply _ _⟩
    have h2 : (ContinuousCohomology.zeroIso M).hom ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (.id _) (m • 𝟙 M) 0) y) = m • w :=
      (M.zeroIso_hom_map_nsmul m y).trans (congrArg (m • ·) hy)
    have h3 := (Iso.hom_inv_id_apply (ContinuousCohomology.zeroIso M) _).symm.trans
      (congrArg (fun z => (ContinuousCohomology.zeroIso M).inv z) h2)
    refine (congrArg (fun z => ContinuousCohomology.δ hS 0 1 rfl z) h3.symm).trans ?_
    have hz := ConcreteCategory.congr_hom
      (ContinuousCohomology.mapShortComplex₃ hS (i := 0) rfl).zero y
    exact hz

/-- Let `G` be a locally compact topological group, let `M` be a discrete divisible topological
representation of `G` over `ℤ` for a set `𝓜` of natural numbers, and let `m ∈ 𝓜`. Then the range of
the Kummer map `M.kummerMap hm` is the kernel of the map `H¹(G, M[m]) ⟶ H¹(G, M)`, on the underlying
`ℤ`-modules of continuous cohomology, induced by the inclusion `M.torsionByι m` of the
`m`-torsion. -/
theorem range_kummerMap (hm : m ∈ 𝓜) :
    (M.kummerMap hm).range = (LinearMap.ker ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      (ContinuousCohomology.map (.id _) (M.torsionByι m) 1)).hom).toAddSubgroup := by
  have hS := M.kummerShortComplex_contShortExact hm
  have h := (ContinuousCohomology.mapShortComplex₁_exact hS (i := 0) rfl).moduleCat_range_eq_ker
  ext c
  refine Iff.trans ?_ (SetLike.ext_iff.1 h c)
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    have e := congrArg (fun z => ContinuousCohomology.δ hS 0 1 rfl z)
      (Iso.hom_inv_id_apply (ContinuousCohomology.zeroIso M) y)
    exact ⟨(ContinuousCohomology.zeroIso M).hom y, e⟩

end TopRep
