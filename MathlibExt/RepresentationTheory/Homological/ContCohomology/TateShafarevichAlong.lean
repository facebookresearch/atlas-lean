/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-! # Tate-Shafarevich groups along local comparison maps

Let `G` be a topological group, `M` a topological representation of `G` over `ℤ`, and, for each `i`
in an index type `V`, a topological group `H i`, a continuous homomorphism `φ i : H i →ₜ* G` and a
morphism `loc i : res (φ i) M ⟶ N i` of topological representations of `H i`: a family of local
comparison maps, as for a global field `K`, its completions and the points of an abelian variety
over their algebraic closures.

`ContinuousCohomology.tateShafarevichAlong φ loc n` is the subgroup of the classes of `Hⁿ(G, M)`
whose image under the map induced by `φ i` and `loc i` vanishes for every `i`
(`ContinuousCohomology.mem_tateShafarevichAlong`). Mathlib's `ContinuousCohomology.tateShafarevich`
is the case where every `loc i` is the identity
(`ContinuousCohomology.tateShafarevich_eq_tateShafarevichAlong`). Cohomology groups are the
underlying `ℤ`-modules of continuous cohomology.
-/

@[expose] public section

open CategoryTheory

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
