/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.UnderCokernel
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact

/-!
# Boundary quotients of short exact sequences

For a short complex `S` and a boundary map `a : B ⟶ S.X₁`, the original
maps give `cokernel a ⟶ cokernel (a ≫ S.f) ⟶ S.X₃`. Its last map is the
descendant of `S.g`. If `S` is short exact, this is the native
cokernel-composition sequence with its last object identified by `S.g`.

Commuting maps of the original diagrams induce maps of these sequences.
The projection equations, identities and composition also assemble them
over any indexing category; no obstruction is assumed to vanish.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uJ vJ

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Quotient the first two terms by the given boundary and its composite,
while retaining the original third object and descendant of the last map. -/
def boundaryQuotientSequence (S : ShortComplex C) {B : C} (a : B ⟶ S.X₁) :
    ShortComplex C :=
  ShortComplex.mk
    ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ S.f) from Under.homMk S.f rfl))
    (cokernel.desc (a ≫ S.f) S.g (by rw [Category.assoc, S.zero, comp_zero]))
    (by
      apply (cancel_epi (cokernel.π a)).1
      simp only [Category.assoc, underCokernel_π_map_assoc,
        cokernel.π_desc, S.zero, comp_zero])

@[reassoc]
theorem boundaryQuotientSequence_π_f (S : ShortComplex C) {B : C}
    (a : B ⟶ S.X₁) :
    cokernel.π a ≫ (boundaryQuotientSequence S a).f =
      S.f ≫ cokernel.π (a ≫ S.f) :=
  underCokernel_π_map B _

@[reassoc]
theorem boundaryQuotientSequence_π_g (S : ShortComplex C) {B : C}
    (a : B ⟶ S.X₁) :
    cokernel.π (a ≫ S.f) ≫ (boundaryQuotientSequence S a).g = S.g :=
  cokernel.π_desc _ _ _

/-- The comparison with the existing cokernel-composition sequence is
constructed from the cokernel universal property of the original last map. -/
def boundaryQuotientSequenceIso (S : ShortComplex C) (hS : S.ShortExact)
    {B : C} (a : B ⟶ S.X₁) :
    cokernelCompShortComplex a S.f ≅ boundaryQuotientSequence S a := by
  let e : cokernel S.f ≅ S.X₃ :=
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel
  have he : cokernel.π S.f ≫ e.hom = S.g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · dsimp [cokernelCompShortComplex, boundaryQuotientSequence]
    simp only [Category.id_comp, Category.comp_id]
    rfl
  · dsimp [cokernelCompShortComplex, boundaryQuotientSequence]
    apply (cancel_epi (cokernel.π (a ≫ S.f))).1
    simp only [Category.assoc, Category.id_comp, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, he]

/-- Exactness is inherited from the native cokernel-composition sequence;
the original short exact sequence supplies the cokernel chart. -/
theorem boundaryQuotientSequence_shortExact (S : ShortComplex C)
    (hS : S.ShortExact) {B : C} (a : B ⟶ S.X₁) :
    (boundaryQuotientSequence S a).ShortExact := by
  letI : Mono S.f := hS.mono_f
  exact ShortComplex.shortExact_of_iso (boundaryQuotientSequenceIso S hS a)
    (cokernelCompShortComplex_shortExact a S.f)

/-- A map of the original short complexes and boundaries induces the
actual two cokernel maps and the original third component. -/
def boundaryQuotientSequenceMap {S T : ShortComplex C} (φ : S ⟶ T)
    {B B' : C} (a : B ⟶ S.X₁) (a' : B' ⟶ T.X₁) (b : B ⟶ B')
    (ha : a ≫ φ.τ₁ = b ≫ a') :
    boundaryQuotientSequence S a ⟶ boundaryQuotientSequence T a' where
  τ₁ := cokernel.map a a' b φ.τ₁ ha
  τ₂ := cokernel.map (a ≫ S.f) (a' ≫ T.f) b φ.τ₂ (by
    rw [Category.assoc, ← φ.comm₁₂, ← Category.assoc, ha, Category.assoc])
  τ₃ := φ.τ₃
  comm₁₂ := by
    apply (cancel_epi (cokernel.π a)).1
    simpa only [boundaryQuotientSequence, Category.assoc, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc, underCokernel_π_map,
      underCokernel_π_map_assoc] using
      congrArg (fun k => k ≫ cokernel.π (a' ≫ T.f)) φ.comm₁₂
  comm₂₃ :=
    cokernel.map_desc (a ≫ S.f) S.g
      (by rw [Category.assoc, S.zero, comp_zero])
      (a' ≫ T.f) T.g (by rw [Category.assoc, T.zero, comp_zero])
      b φ.τ₂ φ.τ₃
      (by rw [Category.assoc, ← φ.comm₁₂, ← Category.assoc, ha, Category.assoc])
      φ.comm₂₃.symm

@[reassoc]
theorem boundaryQuotientSequenceMap_π_τ₁ {S T : ShortComplex C} (φ : S ⟶ T)
    {B B' : C} (a : B ⟶ S.X₁) (a' : B' ⟶ T.X₁) (b : B ⟶ B')
    (ha : a ≫ φ.τ₁ = b ≫ a') :
    cokernel.π a ≫ (boundaryQuotientSequenceMap φ a a' b ha).τ₁ =
      φ.τ₁ ≫ cokernel.π a' :=
  cokernel.π_desc _ _ _

@[reassoc]
theorem boundaryQuotientSequenceMap_π_τ₂ {S T : ShortComplex C} (φ : S ⟶ T)
    {B B' : C} (a : B ⟶ S.X₁) (a' : B' ⟶ T.X₁) (b : B ⟶ B')
    (ha : a ≫ φ.τ₁ = b ≫ a') :
    cokernel.π (a ≫ S.f) ≫ (boundaryQuotientSequenceMap φ a a' b ha).τ₂ =
      φ.τ₂ ≫ cokernel.π (a' ≫ T.f) :=
  cokernel.π_desc _ _ _

@[simp]
theorem boundaryQuotientSequenceMap_id (S : ShortComplex C) {B : C}
    (a : B ⟶ S.X₁) :
    boundaryQuotientSequenceMap (𝟙 S) a a (𝟙 B) (by simp) =
      𝟙 (boundaryQuotientSequence S a) := by
  apply ShortComplex.hom_ext
  · apply (cancel_epi (cokernel.π a)).1
    simp [boundaryQuotientSequenceMap, cokernel.map]
  · apply (cancel_epi (cokernel.π (a ≫ S.f))).1
    simp [boundaryQuotientSequenceMap, cokernel.map]
  · rfl

@[reassoc]
theorem boundaryQuotientSequenceMap_comp {S T U : ShortComplex C}
    (φ : S ⟶ T) (ψ : T ⟶ U) {B B' B'' : C}
    (a : B ⟶ S.X₁) (a' : B' ⟶ T.X₁) (a'' : B'' ⟶ U.X₁)
    (b : B ⟶ B') (c : B' ⟶ B'')
    (ha : a ≫ φ.τ₁ = b ≫ a') (ha' : a' ≫ ψ.τ₁ = c ≫ a'') :
    boundaryQuotientSequenceMap (φ ≫ ψ) a a'' (b ≫ c)
        (by
          change a ≫ (φ.τ₁ ≫ ψ.τ₁) = (b ≫ c) ≫ a''
          rw [← Category.assoc, ha, Category.assoc, ha', ← Category.assoc]) =
      boundaryQuotientSequenceMap φ a a' b ha ≫
        boundaryQuotientSequenceMap ψ a' a'' c ha' := by
  apply ShortComplex.hom_ext
  · apply (cancel_epi (cokernel.π a)).1
    simp [boundaryQuotientSequenceMap, cokernel.map, Category.assoc]
  · apply (cancel_epi (cokernel.π (a ≫ S.f))).1
    simp [boundaryQuotientSequenceMap, cokernel.map, Category.assoc]
  · rfl

/-- The same sequences form a diagram over an arbitrary indexing category,
using the native first-term functor and the original boundary transformation. -/
def boundaryQuotientSequenceDiagram {J : Type uJ} [Category.{vJ} J]
    (D : J ⥤ ShortComplex C) (B : J ⥤ C) (a : B ⟶ D ⋙ ShortComplex.π₁) :
    J ⥤ ShortComplex C where
  obj j := boundaryQuotientSequence (D.obj j) (a.app j)
  map f := boundaryQuotientSequenceMap (D.map f) _ _ (B.map f)
    (a.naturality f).symm
  map_id j := by
    change boundaryQuotientSequenceMap (D.map (𝟙 j)) (a.app j) (a.app j)
      (B.map (𝟙 j)) _ = 𝟙 (boundaryQuotientSequence (D.obj j) (a.app j))
    rw [D.map_id, B.map_id]
    exact boundaryQuotientSequenceMap_id _ _
  map_comp f g := by
    change boundaryQuotientSequenceMap (D.map (f ≫ g)) (a.app _) (a.app _)
      (B.map (f ≫ g)) _ =
      boundaryQuotientSequenceMap (D.map f) (a.app _) (a.app _) (B.map f) _ ≫
        boundaryQuotientSequenceMap (D.map g) (a.app _) (a.app _) (B.map g) _
    simpa only [D.map_comp, B.map_comp] using
      boundaryQuotientSequenceMap_comp (D.map f) (D.map g)
        (a.app _) (a.app _) (a.app _) (B.map f) (B.map g)
        (a.naturality f).symm (a.naturality g).symm

theorem boundaryQuotientSequenceDiagram_obj_shortExact
    {J : Type uJ} [Category.{vJ} J] (D : J ⥤ ShortComplex C) (B : J ⥤ C)
    (a : B ⟶ D ⋙ ShortComplex.π₁) (hD : ∀ j, (D.obj j).ShortExact) (j : J) :
    ((boundaryQuotientSequenceDiagram D B a).obj j).ShortExact :=
  boundaryQuotientSequence_shortExact (D.obj j) (hD j) (a.app j)

end CategoryTheory.ShortComplex
