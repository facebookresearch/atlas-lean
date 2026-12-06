/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Maps.Basic

/-!
# Closed-set gluing for colimits with finitely many objects

Let F : J ⥤ TopCat and c a cocone, with J having finitely many objects. If the underlying set
cocone is colimiting and each leg is a closed map, c is a topological colimit. A subset
of its vertex is closed exactly when its preimage along every leg is closed: the converse
follows from the finite union of the closed leg images of those preimages.

For a map f from a set-colimit vertex, every subset image is the finite union of its images
along the cocone legs. Closed composite maps therefore make f a closed map. If f is also
injective, its continuity and closedness give a closed embedding. The space, indexing-object
and indexing-morphism universes are independent.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits Topology

namespace TopCat

section FiniteClosedColimit

variable {J : Type v} [Category.{w} J] [Finite J]
variable {F : J ⥤ TopCat.{u}} (c : Cocone F)

omit [Finite J] in
/-- Closed sets in a supremum of coinduced cocone topologies.

For any index category J and cocone c, a subset S is closed in the topology sup_j
coinduced(c.ι_j) exactly when every preimage c.ι_j⁻¹(S) is closed in F(j). No finiteness or
colimit assumption is needed. -/
private lemma isClosed_sup_coinduced_iff (S : Set c.pt) :
    @IsClosed _ (⨆ j, (F.obj j).str.coinduced (c.ι.app j : F.obj j → c.pt)) S ↔
      ∀ j, IsClosed ((c.ι.app j : F.obj j → c.pt) ⁻¹' S) := by
  simp [isClosed_iSup_iff, isClosed_coinduced]

omit [Finite J] in
/-- Subset cover by traces along a set-colimit cocone.

If the underlying set cocone of c is colimiting, every S ⊆ c.pt satisfies S = ⋃_j
c.ι_j(c.ι_j⁻¹(S)). This uses joint surjectivity of the legs and allows any index category. -/
lemma coconePoint_cover_eq_biUnion_images
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (S : Set c.pt) :
    S = ⋃ j, (c.ι.app j : F.obj j → c.pt) '' ((c.ι.app j : F.obj j → c.pt) ⁻¹' S) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
  constructor
  · intro hx
    obtain ⟨j, y, rfl⟩ :=
      CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hcType x
    exact ⟨j, y, by simpa [hx], rfl⟩
  · rintro ⟨j, y, hy, rfl⟩
    exact hy

/-- Closed-set gluing along finitely many closed cocone maps.

Assume J has finitely many objects, the underlying set cocone is colimiting and every leg is a
closed map. If every leg preimage of S is closed, then S is closed in c.pt, as the
finite union of the corresponding closed images. -/
lemma isClosed_of_forall_preimage_isClosed
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (hclosed : ∀ j, IsClosedMap (c.ι.app j : F.obj j → c.pt))
    {S : Set c.pt} (hS : ∀ j, IsClosed ((c.ι.app j : F.obj j → c.pt) ⁻¹' S)) :
    IsClosed S := by
  have hEq := coconePoint_cover_eq_biUnion_images c hcType S
  rw [hEq]
  have hIm : ∀ j,
      IsClosed ((c.ι.app j : F.obj j → c.pt) '' ((c.ι.app j : F.obj j → c.pt) ⁻¹' S)) :=
    fun j => hclosed j _ (hS j)
  exact isClosed_iUnion_of_finite hIm

/-- Topological colimit from a set colimit and closed map legs.

For a cocone over a category J with finitely many objects, a colimit after forgetting to sets
and closedness of every leg imply IsColimit c in TopCat. Their closed-set gluing
identifies the vertex topology with the final cocone topology. -/
noncomputable def isColimitOfIsColimitForgetOfIsClosedMap
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (hclosed : ∀ j, IsClosedMap (c.ι.app j : F.obj j → c.pt)) :
    IsColimit c := by
  apply Nonempty.some
  rw [nonempty_isColimit_iff_eq_coinduced c hcType]
  apply TopologicalSpace.ext_isClosed
  intro S
  constructor
  · intro hS
    simpa only [isClosed_iSup_iff, isClosed_coinduced] using
      (show ∀ j, IsClosed ((c.ι.app j : F.obj j → c.pt) ⁻¹' S) from
        fun j => hS.preimage (c.ι.app j).hom.continuous)
  · intro hS
    exact isClosed_of_forall_preimage_isClosed c hcType hclosed
      (by simpa only [isClosed_iSup_iff, isClosed_coinduced] using hS)

/-!
## Descent of closed maps and closed embeddings

Let c have a colimiting underlying set cocone over a category with finitely many objects,
and let f : c.pt → Y be continuous. A closed subset S has f(S) equal to the finite union of
its component images. If every composite c.ι_j ≫ f is closed, then f is closed. Its range is
therefore closed; if f is injective, the native continuous closed-map criterion makes it a
closed embedding and supplies its inducing and embedding properties.
-/

section Descent

variable {Y : TopCat.{u}} (f : c.pt ⟶ Y)

omit [Finite J] in
/-- Range cover by composites with set-colimit legs.

For a map f : c.pt → Y and an underlying set colimit, range(f) = ⋃_j range(c.ι_j ≫ f). The
identity does not require a finite object set. -/
lemma range_eq_biUnion_range_comp
    (hcType : IsColimit ((forget TopCat).mapCocone c)) :
    Set.range (f : c.pt → Y) = ⋃ j, Set.range (c.ι.app j ≫ f : F.obj j → Y) := by
  ext y
  simp only [Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨j, z, rfl⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hcType x
    exact ⟨j, z, rfl⟩
  · rintro ⟨j, z, rfl⟩
    exact ⟨(c.ι.app j) z, rfl⟩

omit [Finite J] in
/-- Subset-image cover by composites with set-colimit legs.

For an underlying set colimit and S ⊆ c.pt, f(S) = ⋃_j (c.ι_j ≫ f)(c.ι_j⁻¹(S)). This holds for
any indexing category and continuous map f. -/
lemma image_eq_biUnion_image_comp_preimage
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (S : Set c.pt) :
    (f : c.pt → Y) '' S =
      ⋃ j, (c.ι.app j ≫ f : F.obj j → Y) '' ((c.ι.app j : F.obj j → c.pt) ⁻¹' S) := by
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, z, rfl⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hcType x
    exact ⟨j, z, hx, rfl⟩
  · rintro ⟨j, z, hz, rfl⟩
    exact ⟨(c.ι.app j) z, hz, rfl⟩

/-- If a cocone has finitely many objects, its underlying set cocone is colimiting and every
composite `c.ι.app j ≫ f` is a closed map, then `f` is a closed map. For every closed subset of
the vertex, its image is the finite union of the closed composite images of the leg preimages.
No topological colimit or injectivity of the legs is needed. -/
lemma isClosedMap_of_isColimit
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (hf : ∀ j, IsClosedMap (c.ι.app j ≫ f : F.obj j → Y)) :
    IsClosedMap (f : c.pt → Y) := by
  intro S hS
  rw [image_eq_biUnion_image_comp_preimage (c := c) (f := f) hcType S]
  exact isClosed_iUnion_of_finite fun j =>
    hf j _ (hS.preimage (c.ι.app j).hom.continuous)

/-- A continuous injective map from a finite set-colimit vertex is a closed embedding when
all its composites with the cocone legs are closed maps. The native closed-embedding criterion
also supplies the inducing and embedding conclusions. -/
theorem isClosedEmbedding_of_isColimit
    (hcType : IsColimit ((forget TopCat).mapCocone c))
    (hinj : Function.Injective (f : c.pt → Y))
    (hf : ∀ j, IsClosedMap (c.ι.app j ≫ f : F.obj j → Y)) :
    IsClosedEmbedding (f : c.pt → Y) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap f.hom.continuous hinj
    (isClosedMap_of_isColimit (c := c) (f := f) hcType hf)

end Descent

end FiniteClosedColimit

end TopCat
