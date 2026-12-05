/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiber

/-!
# Limits of pointed tangent fibers

For a diagram of generalized points, the tangent fiber at a pointwise limit is a limit of the
tangent fibers. The parameter objects and target objects may both vary in the diagram. Only the
individual pullbacks used to form the fibers are needed.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory

universe w' w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)

/-- The map of tangent fibers attached to a commutative square of generalized points. -/
abbrev fiberSquareMap {X Y : Arrow C} (f : X ⟶ Y)
    [HasPullback ((projection zero).app X.right) X.hom]
    [HasPullback ((projection zero).app Y.right) Y.hom] : fiber zero X.hom ⟶ fiber zero Y.hom :=
  fiberMap zero f.left f.right (Arrow.w f).symm

/-- Taking tangent fibers of a composite square composes the two fiber maps. -/
theorem fiberSquareMap_comp {X Y Z : Arrow C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasPullback ((projection zero).app X.right) X.hom]
    [HasPullback ((projection zero).app Y.right) Y.hom]
    [HasPullback ((projection zero).app Z.right) Z.hom] :
    fiberSquareMap zero (f ≫ g) = fiberSquareMap zero f ≫ fiberSquareMap zero g :=
  (fiberMap_comp zero f.left g.left f.right g.right (Arrow.w f).symm (Arrow.w g).symm).symm

variable {J : Type w} [Category.{w'} J] (F : J ⥤ Arrow C)
  [∀ j : J, HasPullback ((projection zero).app (F.obj j).right) (F.obj j).hom]

/-- The diagram of chosen tangent fibers of `F : J ⥤ Arrow C`, with stage maps induced
by the squares of `F` on both paths and parameters. -/
@[simps]
abbrev fiberDiagram : J ⥤ C where
  obj j := fiber zero (F.obj j).hom
  map f := fiberMap zero (F.map f).left (F.map f).right (Arrow.w (F.map f)).symm
  map_id j := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp

/-- The stagewise path projection maps a diagram of fibers to the diagram of tangent paths. -/
def fiberDiagramPath : fiberDiagram zero F ⟶ (F ⋙ Arrow.rightFunc) ⋙ ihom D where
  app j := fiberPath zero (F.obj j).hom
  naturality _ _ f := fiberMap_path zero (F.map f).left (F.map f).right (Arrow.w (F.map f)).symm

/-- The stagewise base projection maps a diagram of fibers to its parameter-object diagram. -/
def fiberDiagramBase : fiberDiagram zero F ⟶ F ⋙ Arrow.leftFunc where
  app j := fiberBase zero (F.obj j).hom
  naturality _ _ f := fiberMap_base zero (F.map f).left (F.map f).right (Arrow.w (F.map f)).symm

variable (c : Cone F) [HasPullback ((projection zero).app c.pt.right) c.pt.hom]

/-- The fiber at the generalized point of the cone vertex maps to the fiber of every stage
by the corresponding cone leg square. -/
@[simps]
abbrev fiberLimitCone : Cone (fiberDiagram zero F) where
  pt := fiber zero c.pt.hom
  π :=
    { app := fun j ↦
        fiberMap zero (x := c.pt.hom) (y := (F.obj j).hom)
          (c.π.app j).left (c.π.app j).right (Arrow.w (c.π.app j)).symm
      naturality := fun j k f ↦ by
        change 𝟙 (fiber zero c.pt.hom) ≫ _ = _
        rw [Category.id_comp]
        have hl : (c.π.app j).left ≫ (F.map f).left = (c.π.app k).left :=
          congrArg CommaMorphism.left (c.w f)
        have hr : (c.π.app j).right ≫ (F.map f).right = (c.π.app k).right :=
          congrArg CommaMorphism.right (c.w f)
        rw [fiberDiagram_map, fiberMap_comp]
        simp only [hl, hr] }

/-- If both component cones of a cone of generalized points are limiting, then the cone of
its tangent fibers is limiting. The lift is obtained by assembling the path legs using
right-adjoint limit preservation, assembling the parameter legs using the base limit,
and pairing the two maps in the vertex pullback. -/
def fiberLimitConeIsLimit (hs : IsLimit (Arrow.leftFunc.mapCone c))
    (hm : IsLimit (Arrow.rightFunc.mapCone c)) : IsLimit (fiberLimitCone zero F c) := by
  let ht := isLimitOfPreserves (ihom D) hm
  let pathLift (s : Cone (fiberDiagram zero F)) :=
    ht.lift ((Cone.postcompose (fiberDiagramPath zero F)).obj s)
  let baseLift (s : Cone (fiberDiagram zero F)) :=
    hs.lift ((Cone.postcompose (fiberDiagramBase zero F)).obj s)
  have path_fac (s : Cone (fiberDiagram zero F)) (j : J) :
      pathLift s ≫ (ihom D).map (c.π.app j).right = s.π.app j ≫ fiberPath zero (F.obj j).hom :=
    ht.fac _ j
  have base_fac (s : Cone (fiberDiagram zero F)) (j : J) :
      baseLift s ≫ (c.π.app j).left = s.π.app j ≫ fiberBase zero (F.obj j).hom :=
    hs.fac _ j
  have compat (s : Cone (fiberDiagram zero F)) :
      pathLift s ≫ (projection zero).app c.pt.right = baseLift s ≫ c.pt.hom := by
    apply hm.hom_ext
    intro j
    change (pathLift s ≫ (projection zero).app c.pt.right) ≫ (c.π.app j).right =
      (baseLift s ≫ c.pt.hom) ≫ (c.π.app j).right
    have hn : (ihom D).map (c.π.app j).right ≫ (projection zero).app (F.obj j).right =
        (projection zero).app c.pt.right ≫ (c.π.app j).right :=
      (projection zero).naturality (c.π.app j).right
    have hw : (c.π.app j).left ≫ (F.obj j).hom = c.pt.hom ≫ (c.π.app j).right :=
      Arrow.w (c.π.app j)
    rw [Category.assoc, ← hn, ← Category.assoc, path_fac, Category.assoc,
      pullback.condition, Category.assoc, ← hw, ← Category.assoc, ← Category.assoc, ← base_fac]
  let lift (s : Cone (fiberDiagram zero F)) := pullback.lift (pathLift s) (baseLift s) (compat s)
  refine ⟨lift, ?_, ?_⟩
  · intro s j
    apply pullback.hom_ext
    · simpa only [lift, Category.assoc, fiberLimitCone_π_app, fiberMap_path,
        pullback.lift_fst_assoc] using path_fac s j
    · simpa only [lift, Category.assoc, fiberLimitCone_π_app, fiberMap_base,
        pullback.lift_snd_assoc] using base_fac s j
  · intro s m h
    apply pullback.hom_ext
    · rw [show lift s ≫ fiberPath zero c.pt.hom = pathLift s from pullback.lift_fst _ _ _]
      apply ht.hom_ext
      intro j
      change (m ≫ fiberPath zero c.pt.hom) ≫ (ihom D).map (c.π.app j).right =
        pathLift s ≫ (ihom D).map (c.π.app j).right
      rw [path_fac]
      simpa only [fiberLimitCone_π_app, Category.assoc, fiberMap_path] using
        congrArg (fun k ↦ k ≫ fiberPath zero (F.obj j).hom) (h j)
    · rw [show lift s ≫ fiberBase zero c.pt.hom = baseLift s from pullback.lift_snd _ _ _]
      apply hs.hom_ext
      intro j
      change (m ≫ fiberBase zero c.pt.hom) ≫ (c.π.app j).left =
        baseLift s ≫ (c.π.app j).left
      rw [base_fac]
      simpa only [fiberLimitCone_π_app, Category.assoc, fiberMap_base] using
        congrArg (fun k ↦ k ≫ fiberBase zero (F.obj j).hom) (h j)

/-- For a chosen limit of the diagram of fibers and a cone of generalized points limiting on
both components, the vertex fiber is canonically isomorphic to that chosen limit. -/
def fiberLimitIso (hs : IsLimit (Arrow.leftFunc.mapCone c))
    (hm : IsLimit (Arrow.rightFunc.mapCone c)) [HasLimit (fiberDiagram zero F)] :
    fiber zero c.pt.hom ≅ limit (fiberDiagram zero F) :=
  (fiberLimitConeIsLimit zero F c hs hm).conePointUniqueUpToIso (limit.isLimit _)

variable {F c}

/-- At each stage, the forward fiber limit comparison is the map of the corresponding square. -/
@[reassoc (attr := simp)]
theorem fiberLimitIso_hom_π (hs : IsLimit (Arrow.leftFunc.mapCone c))
    (hm : IsLimit (Arrow.rightFunc.mapCone c)) [HasLimit (fiberDiagram zero F)] (j : J) :
    (fiberLimitIso zero F c hs hm).hom ≫ limit.π _ j = (fiberLimitCone zero F c).π.app j :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- At each stage, the inverse fiber limit comparison recovers the chosen limit leg. -/
@[reassoc (attr := simp)]
theorem fiberLimitIso_inv_π (hs : IsLimit (Arrow.leftFunc.mapCone c))
    (hm : IsLimit (Arrow.rightFunc.mapCone c)) [HasLimit (fiberDiagram zero F)] (j : J) :
    (fiberLimitIso zero F c hs hm).inv ≫ (fiberLimitCone zero F c).π.app j = limit.π _ j :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ _

section Naturality

variable {G : J ⥤ Arrow C}
  [∀ j : J, HasPullback ((projection zero).app (G.obj j).right) (G.obj j).hom]

/-- A natural transformation between diagrams of generalized points induces a natural
transformation between their diagrams of chosen tangent fibers. -/
@[simps]
def fiberDiagramMap (τ : F ⟶ G) : fiberDiagram zero F ⟶ fiberDiagram zero G where
  app j := fiberSquareMap zero (τ.app j)
  naturality j k f := by
    change fiberSquareMap zero (F.map f) ≫ fiberSquareMap zero (τ.app k) =
      fiberSquareMap zero (τ.app j) ≫ fiberSquareMap zero (G.map f)
    rw [← fiberSquareMap_comp, ← fiberSquareMap_comp, τ.naturality]

variable {e : Cone G} [HasPullback ((projection zero).app e.pt.right) e.pt.hom]
  (hs : IsLimit (Arrow.leftFunc.mapCone c)) (hm : IsLimit (Arrow.rightFunc.mapCone c))
  (hs' : IsLimit (Arrow.leftFunc.mapCone e)) (hm' : IsLimit (Arrow.rightFunc.mapCone e))
  [HasLimit (fiberDiagram zero F)] [HasLimit (fiberDiagram zero G)]

/-- If the vertex square `a` intertwines the cone legs over a transformation `τ`, then its
fiber map intertwines the two forward comparisons with the map of chosen fiber limits. -/
theorem fiberLimitIso_natural (τ : F ⟶ G) (a : c.pt ⟶ e.pt)
    (h : ∀ j, a ≫ e.π.app j = c.π.app j ≫ τ.app j) :
    fiberSquareMap zero a ≫ (fiberLimitIso zero G e hs' hm').hom =
      (fiberLimitIso zero F c hs hm).hom ≫ limMap (fiberDiagramMap zero τ) := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, fiberLimitIso_hom_π, Category.assoc, limMap_π, fiberLimitIso_hom_π_assoc]
  change fiberSquareMap zero a ≫ fiberSquareMap zero (X := e.pt) (e.π.app j) =
    fiberSquareMap zero (X := c.pt) (c.π.app j) ≫ fiberSquareMap zero (τ.app j)
  rw [← fiberSquareMap_comp, ← fiberSquareMap_comp, h j]

/-- The inverse fiber limit comparisons intertwine the same vertex square and limit map. -/
theorem fiberLimitIso_inv_natural (τ : F ⟶ G) (a : c.pt ⟶ e.pt)
    (h : ∀ j, a ≫ e.π.app j = c.π.app j ≫ τ.app j) :
    limMap (fiberDiagramMap zero τ) ≫ (fiberLimitIso zero G e hs' hm').inv =
      (fiberLimitIso zero F c hs hm).inv ≫ fiberSquareMap zero a := by
  apply (cancel_mono (fiberLimitIso zero G e hs' hm').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    fiberLimitIso_natural zero hs hm hs' hm' τ a h, Iso.inv_hom_id_assoc]

end Naturality

end CategoryTheory.PointedTangent
