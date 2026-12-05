/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopDiagram
public import Mathlib.Order.SuccPred.Limit

/-!
# Continuity of the direct ordered diagram with the supplied top

Old strict predecessor diagrams use the same old transitions. At the new top,
the strict predecessor cocone is the supplied original cocone. These two
continuity witnesses are separate from the terminal colimit of the whole order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w
variable {O : Type w} [LinearOrder O]

/-- The strict predecessors of the added top are exactly the original vertices. -/
def topIndex (O : Type w) [LinearOrder O] : O ≃o Set.Iio (⊤ : WithTop O) where
  toFun i := ⟨(i : WithTop O), WithTop.coe_lt_top i⟩
  invFun a := a.1.untop (ne_of_lt a.2)
  left_inv i := by simp
  right_inv a := Subtype.ext (WithTop.coe_untop a.1 _)
  map_rel_iff' := WithTop.coe_le_coe

/-- The strict predecessors of an old vertex are its original strict predecessors. -/
def oldIndex (j : O) : Set.Iio j ≃o Set.Iio (j : WithTop O) where
  toFun i := ⟨(i.1 : WithTop O), WithTop.coe_lt_coe.mpr i.2⟩
  invFun a := by
    let h : a.1 ≠ ⊤ := ne_of_lt (a.2.trans (WithTop.coe_lt_top j))
    refine ⟨a.1.untop h, WithTop.coe_lt_coe.mp ?_⟩
    exact (WithTop.coe_untop a.1 h).symm ▸ a.2
  left_inv i := Subtype.ext (by simp)
  right_inv a := Subtype.ext (WithTop.coe_untop a.1 _)
  map_rel_iff' := WithTop.coe_le_coe

variable {C : Type u} [Category.{v} C] {F : O ⥤ C} (s : Cocone F)

/-- Read the extended top's strict predecessor diagram as the original diagram. -/
def topDiagramIso : (topIndex O).equivalence.functor ⋙
    (Set.principalSegIio (⊤ : WithTop O)).monotone.functor ⋙ diagram s ≅ F :=
  NatIso.ofComponents (fun i => Iso.refl (F.obj i)) (by
    intro i j f
    exact (Category.comp_id _).trans ((congrArg F.map (Subsingleton.elim _ _)).trans
      (Category.id_comp _).symm))

/-- The extended strict predecessor cocone at the new top is the original cocone. -/
def strictTopIsColimit (hs : IsColimit s) :
    IsColimit ((Set.principalSegIio (⊤ : WithTop O)).cocone (diagram s)) := by
  apply IsColimit.ofWhiskerEquivalence (topIndex O).equivalence
  exact IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv (topDiagramIso s) s).2 hs)
    (Cocone.ext (Iso.refl s.pt) (fun _ =>
      (Category.comp_id _).trans (Category.id_comp _)))

/-- Read the extended strict predecessors of an old vertex as the original prefix. -/
def oldDiagramIso (j : O) : (oldIndex j).equivalence.functor ⋙
    (Set.principalSegIio (j : WithTop O)).monotone.functor ⋙ diagram s ≅
      (Set.principalSegIio j).monotone.functor ⋙ F :=
  NatIso.ofComponents (fun i => Iso.refl (F.obj i.1)) (by
    intro i k f
    exact (Category.comp_id _).trans ((congrArg F.map (Subsingleton.elim _ _)).trans
      (Category.id_comp _).symm))

/-- The original strict predecessor witness still applies at each old limit. -/
def strictOldIsColimit (j : O) (h : IsColimit ((Set.principalSegIio j).cocone F)) :
    IsColimit ((Set.principalSegIio (j : WithTop O)).cocone (diagram s)) := by
  let c := (Set.principalSegIio j).cocone F
  apply IsColimit.ofWhiskerEquivalence (oldIndex j).equivalence
  exact IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv (oldDiagramIso s j) c).2 h)
    (Cocone.ext (Iso.refl (F.obj j)) (fun _ =>
      (Category.comp_id _).trans (Category.id_comp _)))

/-- Adjoining the supplied colimit preserves every original strict limit. -/
theorem diagramContinuous [SuccOrder O] [F.IsWellOrderContinuous] (hs : IsColimit s) :
    (diagram s).IsWellOrderContinuous where
  nonempty_isColimit j hj := by
    cases j with
    | top => exact ⟨strictTopIsColimit s hs⟩
    | coe j =>
      exact ⟨strictOldIsColimit s j
        (F.isColimitOfIsWellOrderContinuous j (WithTop.isSuccLimit_coe_iff.mp hj))⟩

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
