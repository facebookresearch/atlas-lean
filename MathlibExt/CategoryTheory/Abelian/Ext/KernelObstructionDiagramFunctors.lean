/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionDiagram

/-!
# Functorial original killed classes, obstruction ranges and quotients

For a fixed actual source retract, original paired coefficient maps give
three functors on actual kernel-obstruction diagrams. Their identity and
composition laws are proved on the original native coefficient maps. The
earned obstruction equivalence becomes a natural isomorphism between the
specific quotient and range functors, without an expected comparison input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.KernelObstructionDiagram

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y)

private abbrev killedAction {S T : KernelObstructionDiagram C} (a : S ⟶ T) (m : ℕ) :=
  SourceKernelObstruction.killedSequenceMap r S.i S.p S.j S.q T.i T.p T.j T.q
    S.ip S.jq T.ip T.jq a.val.1 a.val.2 a.property m

private abbrev rangeAction {S T : KernelObstructionDiagram C} (a : S ⟶ T)
    {n m : ℕ} (h : n + 1 = m) :=
  SourceKernelObstruction.obstructionSequenceMap r S.i S.p S.j S.q T.i T.p T.j T.q
    S.ip S.jq T.ip T.jq a.val.1 a.val.2 a.property S.secondExact T.secondExact h

private abbrev quotientAction {S T : KernelObstructionDiagram C} (a : S ⟶ T) (m : ℕ) :=
  SourceKernelObstruction.quotientSequenceMap r S.i S.p S.j S.q T.i T.p T.j T.q
    S.ip S.jq T.ip T.jq a.val.1 a.val.2 a.property S.firstExact T.firstExact m

/-- **The original killed coefficient groups are functorial in actual compatible sequence maps.**
For `r : Retract X Y` and degree `m`, the object at a diagram `S` is
\(T_S=\ker C_{S.j\circ S.p}\), and the map at `a` is the original \(C_{a_B}\).

Source: the actual killed-class map and native coefficient identity/composition.
-/
def killedFunctor (m : ℕ) : KernelObstructionDiagram C ⥤ AddCommGrpCat.{w} where
  obj S := AddCommGrpCat.of (SourceKernelObstruction.killedClasses r S.p S.j m)
  map a := AddCommGrpCat.ofHom (killedAction r a m)
  map_id S := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change sourceKernelCoefficient r m (𝟙 S.B) k.val = k.val
    simp only [sourceKernelCoefficient_id, AddMonoidHom.id_apply]
  map_comp a b := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change sourceKernelCoefficient r m (a.val.1.τ₂ ≫ b.val.1.τ₂) k.val =
      sourceKernelCoefficient r m b.val.1.τ₂ (sourceKernelCoefficient r m a.val.1.τ₂ k.val)
    exact congrArg (fun f => f k.val)
      (sourceKernelCoefficient_comp r m a.val.1.τ₂ b.val.1.τ₂)

/-- **The original image/boundary intersections form a functor on actual coefficient diagrams.**
For `r`, `n+1=m`, the object at `S` is
\(J_S=\operatorname{range}C_{S.p}\cap\operatorname{range}d_{S_2}\),
and its map at `a` is the actual image-component coefficient map \(C_{a_I}\).

Source: the actual range-membership map and native coefficient identity/composition.
-/
def rangeFunctor {n m : ℕ} (h : n + 1 = m) :
    KernelObstructionDiagram C ⥤ AddCommGrpCat.{w} where
  obj S := AddCommGrpCat.of
    (SourceKernelObstruction.obstructionClasses r S.p S.j S.q S.jq S.secondExact h)
  map a := AddCommGrpCat.ofHom (rangeAction r a h)
  map_id S := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change sourceKernelCoefficient r m (𝟙 S.I) k.val = k.val
    simp only [sourceKernelCoefficient_id, AddMonoidHom.id_apply]
  map_comp a b := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply Subtype.ext
    change sourceKernelCoefficient r m (a.val.1.τ₃ ≫ b.val.1.τ₃) k.val =
      sourceKernelCoefficient r m b.val.1.τ₃ (sourceKernelCoefficient r m a.val.1.τ₃ k.val)
    exact congrArg (fun f => f k.val)
      (sourceKernelCoefficient_comp r m a.val.1.τ₃ b.val.1.τ₃)

/-- **The earned original obstruction quotients form a functor on actual sequence maps.**
For `r` and degree `m`, the object at `S` is
\(Q_S=T_S/\operatorname{range}\widehat C_{S.i}\).
The map is the native quotient of the actual killed-class coefficient map.

Source: actual first-stage containment and the native quotient representative laws.
-/
def quotientFunctor (m : ℕ) : KernelObstructionDiagram C ⥤ AddCommGrpCat.{w} where
  obj S := AddCommGrpCat.of
    (SourceKernelObstruction.killedClasses r S.p S.j m ⧸
      SourceKernelObstruction.firstStageImage r S.i S.p S.j S.ip S.firstExact m)
  map a := AddCommGrpCat.ofHom (quotientAction r a m)
  map_id S := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro k
    rw [SourceKernelObstruction.quotientSequenceMap_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    change sourceKernelCoefficient r m (𝟙 S.B) k.val = k.val
    simp only [sourceKernelCoefficient_id, AddMonoidHom.id_apply]
  map_comp a b := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro k
    rw [SourceKernelObstruction.quotientSequenceMap_mk,
      SourceKernelObstruction.quotientSequenceMap_mk,
      SourceKernelObstruction.quotientSequenceMap_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    change sourceKernelCoefficient r m (a.val.1.τ₂ ≫ b.val.1.τ₂) k.val =
      sourceKernelCoefficient r m b.val.1.τ₂ (sourceKernelCoefficient r m a.val.1.τ₂ k.val)
    exact congrArg (fun f => f k.val)
      (sourceKernelCoefficient_comp r m a.val.1.τ₂ b.val.1.τ₂)

/-- **The earned obstruction equivalences are natural for the actual paired coefficient maps.**
For `r` and `n+1=m`,
\(\bar\omega:Q_r^m\xrightarrow{\sim}J_r^{n,m}\)
has the actual quotient comparison at each original diagram.
Naturality is the proved original sequence-map square.

Source: the actual quotient comparison and proved quotient naturality.
-/
def quotientRangeIso {n m : ℕ} (h : n + 1 = m) : quotientFunctor r m ≅ rangeFunctor r h :=
  NatIso.ofComponents (fun S =>
    { hom := AddCommGrpCat.ofHom
        (SourceKernelObstruction.quotientComparison r S.i S.p S.j S.q S.ip S.jq
          S.firstExact S.secondExact h).toAddMonoidHom
      inv := AddCommGrpCat.ofHom
        (SourceKernelObstruction.quotientComparison r S.i S.p S.j S.q S.ip S.jq
          S.firstExact S.secondExact h).symm.toAddMonoidHom
      hom_inv_id := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact AddEquiv.symm_apply_apply _ z
      inv_hom_id := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro z
        exact AddEquiv.apply_symm_apply _ z }) (by
    intro S T a
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact SourceKernelObstruction.quotientSequenceMap_naturality r S.i S.p S.j S.q
      T.i T.p T.j T.q S.ip S.jq T.ip T.jq a.val.1 a.val.2 a.property
      S.firstExact S.secondExact T.firstExact T.secondExact h z)

end CategoryTheory.Abelian.Ext.KernelObstructionDiagram
