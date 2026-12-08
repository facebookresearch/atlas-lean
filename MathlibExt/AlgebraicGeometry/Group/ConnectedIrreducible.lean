/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.LocallyFinite
import Mathlib.AlgebraicGeometry.Noetherian
import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity
import MathlibExt.AlgebraicGeometry.IrreducibleComponentsStalk

/-!
# Connected group schemes locally of finite type over a field are irreducible

* `AlgebraicGeometry.irreducibleSpace_of_connectedSpace_of_grpObj`: a connected group scheme
  locally of finite type over a field is irreducible.
* `isOpen_of_mem_irreducibleComponents_of_locallyFinite`: in a topological space whose irreducible
  components are pairwise disjoint and form a locally finite family, every irreducible component
  is open.

Every point of a group scheme `G` over a field lies on exactly one irreducible component
(`existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit` with
`Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff`), so distinct components are
disjoint. If `G` is locally of finite type, it is locally Noetherian, so every point has an affine
open neighbourhood `U` that is a Noetherian space. Then `U` has finitely many irreducible
components, and by disjointness a component of `G` meeting `U` is the component of `G` containing
the image of a component of `U`, so only finitely many components of `G` meet `U`. The complement
of a component is the union of the other components, a locally finite family of closed sets, so
it is closed. Each component is therefore open and closed, and the connected scheme `G` is the
component of any of its points.

Reference: the Stacks project, Groupoid Schemes, Lemma 39.7.10 (Tag 0B7Q): "Let G be a group
scheme over a field k. If G is connected, then G is irreducible." This module proves the case
where `G` is locally of finite type, by a route that differs from Stacks': Stacks reduces to an
algebraically closed field and a Jacobson scheme whose closed points are rational, and translates
the component through the identity; here the proof uses local Noetherianity and the local
finiteness of the components. The disjointness of distinct components is the step "Then
Z ∩ Z′ = ∅" of Stacks' proof (by Lemma 39.7.4, Tag 047M). The local finiteness of the components,
and the openness of pairwise disjoint, locally finite components: No source cited here states this
step.
-/

@[expose] public section

open CategoryTheory

universe u

/-- **Disjoint, locally finite irreducible components are open.** Let `X` be a topological space
whose irreducible components are pairwise disjoint and form a locally finite family. Then every
irreducible component of `X` is open. -/
theorem isOpen_of_mem_irreducibleComponents_of_locallyFinite {X : Type*} [TopologicalSpace X]
    (hd : (irreducibleComponents X).PairwiseDisjoint id)
    (hf : LocallyFinite ((↑) : irreducibleComponents X → Set X))
    (s : Set X) (hs : s ∈ irreducibleComponents X) : IsOpen s := by
  let g : {Z : irreducibleComponents X // Z.1 ≠ s} → irreducibleComponents X := Subtype.val
  have hcl : IsClosed (⋃ Z : {Z : irreducibleComponents X // Z.1 ≠ s}, (Z.1 : Set X)) :=
    (hf.comp_injective (g := g) Subtype.val_injective).isClosed_iUnion
      fun Z => isClosed_of_mem_irreducibleComponents _ Z.1.2
  have heq : (⋃ Z : {Z : irreducibleComponents X // Z.1 ≠ s}, (Z.1 : Set X)) = sᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨Z, hxZ⟩ hxs
      exact Z.2 (hd.elim Z.1.2 hs (Set.not_disjoint_iff.2 ⟨x, hxZ, hxs⟩))
    · intro hxs
      refine ⟨⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
        fun h => hxs (h ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
  exact isClosed_compl_iff.1 (heq ▸ hcl)

namespace AlgebraicGeometry

-- With pairwise disjoint irreducible components, those of a locally Noetherian scheme form a
-- locally finite family: each component meeting a Noetherian affine open `U` is the component
-- containing the image of one of the finitely many components of `U`.
private theorem locallyFinite_irreducibleComponents_of_pairwiseDisjoint {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hd : (irreducibleComponents X).PairwiseDisjoint id) :
    LocallyFinite ((↑) : irreducibleComponents X → Set X) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : TopologicalSpace.NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := U)
  refine ⟨U, U.isOpen.mem_nhds hxU, ?_⟩
  let F : (C : Set U) → C ∈ irreducibleComponents U → Set X := fun C hC =>
    Classical.choose (exists_mem_irreducibleComponents_subset_of_isIrreducible
      (Subtype.val '' C) (hC.prop.image _ continuous_subtype_val.continuousOn))
  have hF : ∀ C hC, F C hC ∈ irreducibleComponents X ∧ Subtype.val '' C ⊆ F C hC := fun C hC =>
    Classical.choose_spec (exists_mem_irreducibleComponents_subset_of_isIrreducible
      (Subtype.val '' C) (hC.prop.image _ continuous_subtype_val.continuousOn))
  refine Set.Finite.of_finite_image ((hfin.dependent_image F).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨Z, ⟨y, hyZ, hyU⟩, rfl⟩
  let y' : U := ⟨y, hyU⟩
  have hC := irreducibleComponent_mem_irreducibleComponents y'
  refine ⟨irreducibleComponent y', hC, ?_⟩
  have hyF : y ∈ F _ hC := (hF _ hC).2 ⟨y', mem_irreducibleComponent, rfl⟩
  exact hd.elim (hF _ hC).1 Z.2 (Set.not_disjoint_iff.2 ⟨y, hyF, hyZ⟩)

-- Every point of a group scheme over a field lies on exactly one irreducible component: the
-- components through a point correspond to the minimal primes of its local ring, which is unique.
private theorem existsUnique_mem_irreducibleComponents_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] :
    ∀ g : G, ∃! Z : Set G, Z ∈ irreducibleComponents G ∧ g ∈ Z := fun g =>
  (Scheme.exists_equiv_minimalPrimes_stalk_and_existsUnique_iff G g).2.2
    ((existsUnique_minimalPrimes_stalk_and_irreducibleComponent_unit f).1 g)

-- Distinct irreducible components of a group scheme over a field are disjoint.
private theorem pairwiseDisjoint_irreducibleComponents_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)] :
    (irreducibleComponents G).PairwiseDisjoint id := by
  intro Z hZ Z' hZ' hne
  refine Set.disjoint_left.2 fun g hgZ hgZ' => hne ?_
  exact (existsUnique_mem_irreducibleComponents_of_grpObj f g).unique ⟨hZ, hgZ⟩ ⟨hZ', hgZ'⟩

/-- **Connected group schemes are irreducible.** Let `G` be a group scheme over a field `k` whose
structure morphism `f` is locally of finite type. If `G` is connected, then `G` is irreducible.
This is the case of the Stacks project, Groupoid Schemes, Lemma 39.7.10 (Tag 0B7Q), where `G` is
locally of finite type. -/
theorem irreducibleSpace_of_connectedSpace_of_grpObj {k : Type u} [Field k]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [GrpObj (Over.mk f)]
    [LocallyOfFiniteType f] [ConnectedSpace G] : IrreducibleSpace G := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hd := pairwiseDisjoint_irreducibleComponents_of_grpObj f
  obtain ⟨x⟩ := (inferInstance : Nonempty G)
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  have hopen := isOpen_of_mem_irreducibleComponents_of_locallyFinite hd
    (locallyFinite_irreducibleComponents_of_pairwiseDisjoint hd) _ hZ
  have huniv : irreducibleComponent x = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents _ hZ, hopen⟩
      ⟨x, mem_irreducibleComponent⟩
  rw [irreducibleSpace_def, Set.top_eq_univ, ← huniv]
  exact isIrreducible_irreducibleComponent

end AlgebraicGeometry
