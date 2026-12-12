/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferProductModels
import MathlibExt.AlgebraicGeometry.SmoothComponents
import MathlibExt.AlgebraicGeometry.VanishingIdeal
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# External products of finite correspondences

The product of two integral supports need not be integral. We take the reduced closed
subscheme on each component, but compute its multiplicity in the original product. To see
that each component dominates a component of the smooth source, take a generic point of
the product and map the product of two copies of its residue-field spectrum to the source.
This map is flat: both factors land at generic points of the smooth schemes.

Sources: Mazza, Voevodsky and Weibel, *Lecture Notes on Motivic Cohomology*, Construction 1.3
and Definition 1.9.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace Topology
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open MathlibExt.AlgebraicGeometry.FiniteTransferProductModels

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FiniteCorrespondenceExternalProduct

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

private theorem generic_iff_max {X : Scheme} (x : X) : x ∈ genericPoints X ↔ IsMax x := by
  constructor
  · intro hx y hxy
    exact specializes_iff_mem_closure.mpr
      (hx.2 isIrreducible_singleton.closure (Scheme.le_iff_specializes.mp hxy).closure_subset
        (subset_closure rfl))
  · intro hx
    refine ⟨isIrreducible_singleton.closure, fun T hT hsub ↦ ?_⟩
    have hη := hT.isGenericPoint_genericPoint_closure
    have h := hη.specializes (subset_closure (hsub (subset_closure rfl)))
    exact subset_closure.trans (hη.def ▸ (Scheme.le_iff_specializes.mp (hx h)).closure_subset)

private theorem max_through_flat {W X Y : Scheme} (a : W ⟶ X) (b : X ⟶ Y) [Flat (a ≫ b)]
    (w : W) (hw : IsMax (a w)) : IsMax (b (a w)) := by
  intro y hy
  obtain ⟨w', hle, he⟩ := (Flat.generalizingMap (a ≫ b)) (Scheme.le_iff_specializes.mp hy)
  rw [← he]
  exact (Scheme.le_iff_specializes.mp (hw (hle.map a.continuous))).map b.continuous

private theorem max_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f] {x : X} (hx : IsMax x) :
    IsMax (f x) := by
  intro y hy
  obtain ⟨x', hle, rfl⟩ := (Flat.generalizingMap f) (Scheme.le_iff_specializes.mp hy)
  exact (Scheme.le_iff_specializes.mp (hx hle)).map f.continuous

private theorem noetherian_of_finite {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] [IsNoetherian Y] :
    IsNoetherian X :=
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }

private theorem generic_length {X : Scheme} [IsLocallyNoetherian X] (z : irreducibleComponents X) :
    Module.length (X.presheaf.stalk z.2.1.genericPoint)
      (X.presheaf.stalk z.2.1.genericPoint) ≠ ⊤ := by
  have h := (generic_iff_max _).mp (genericPoints.ofComponent z).2
  have hdim : Ring.KrullDimLE 0 (X.presheaf.stalk z.2.1.genericPoint) :=
    krullDimLE_of_coheight_le (n := 0) (Order.coheight_eq_zero.mpr h).le
  have := isArtinianRing_iff_krullDimLE_zero.mpr hdim
  exact Module.length_ne_top

private theorem product_property {S : Scheme} (Q : MorphismProperty Scheme)
    [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition] {A B C D : Over S}
    (f : A ⟶ C) (g : B ⟶ D) (hf : Q f.left) (hg : Q g.left) : Q (f ⊗ₘ g).left :=
  Q.pullbackMap hf hg f.w.symm g.w.symm

private abbrev supportObj {k : Type} [Field k] {U X : SmoothScheme k}
    (g : Generator U X) := Over.mk (generatorBase g)

private def inclusion {k : Type} [Field k] {U X : SmoothScheme k}
    (g : Generator U X) : supportObj g ⟶ U.scheme ⊗ X.scheme :=
  Over.homMk g.presentation.inclusion rfl

private abbrev sourceMap {k : Type} [Field k] {U X : SmoothScheme k}
    (g : Generator U X) := inclusion g ≫ fst U.scheme X.scheme

private def productIso {k : Type} [Field k]
    (P : SmoothProductSystem k) (U V : SmoothScheme k) :
    (P.obj U V).scheme ≅ U.scheme ⊗ V.scheme :=
  Over.isoMk (P.geometry U V).iso (P.geometry U V).base_eq

private def placement {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y) :
    supportObj g ⊗ supportObj h ⟶ (P.obj U V).scheme ⊗ (P.obj X Y).scheme :=
  (inclusion g ⊗ₘ inclusion h) ≫ tensorμ U.scheme X.scheme V.scheme Y.scheme ≫
    ((productIso P U V).inv ⊗ₘ (productIso P X Y).inv)

private def projection {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y) :
    ExternalProjection P g h where
  map := (placement P g h).left
  firstSource := by
    change (placement P g h ≫ fst _ _ ≫ (productIso P U V).hom ≫ fst _ _).left = _
    simp [placement, inclusion]
  secondSource := by
    change (placement P g h ≫ fst _ _ ≫ (productIso P U V).hom ≫ snd _ _).left = _
    simp [placement, inclusion]
  firstTarget := by
    change (placement P g h ≫ snd _ _ ≫ (productIso P X Y).hom ≫ fst _ _).left = _
    simp [placement, inclusion]
  secondTarget := by
    change (placement P g h ≫ snd _ _ ≫ (productIso P X Y).hom ≫ snd _ _).left = _
    simp [placement, inclusion]
  closed := by
    let m := tensorμ U.scheme X.scheme V.scheme Y.scheme ≫
      ((productIso P U V).inv ⊗ₘ (productIso P X Y).inv)
    have hm : IsIso m := by
      dsimp only [m, tensorμ]
      infer_instance
    have : IsIso m.left := (Over.forget _).map_isIso m
    have : IsClosedImmersion (inclusion g ⊗ₘ inclusion h).left :=
      product_property @IsClosedImmersion (inclusion g) (inclusion h)
        g.presentation.closed h.presentation.closed
    exact inferInstanceAs (IsClosedImmersion ((inclusion g ⊗ₘ inclusion h).left ≫ m.left))

private abbrev toSource {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y) :=
  (sourceMap g ⊗ₘ sourceMap h) ≫ (productIso P U V).inv

private theorem projection_source {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X)
    (h : Generator V Y) : (projection P g h).map ≫ pullback.fst _ _ = (toSource P g h).left := by
  change (placement P g h ≫ fst _ _).left = _
  congr 1
  simp [placement, toSource, sourceMap]

private theorem source_finite {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y) :
    IsFinite (toSource P g h).left := by
  have : IsFinite (sourceMap g ⊗ₘ sourceMap h).left :=
    product_property @IsFinite (sourceMap g) (sourceMap h)
      g.presentation.finite h.presentation.finite
  have : IsIso (productIso P U V).inv.left := (Over.forget _).map_isIso (productIso P U V).inv
  exact inferInstanceAs (IsFinite ((sourceMap g ⊗ₘ sourceMap h).left ≫ (productIso P U V).inv.left))

private theorem component_of_max {k : Type} [Field k]
    (U : SmoothScheme k) {x : U.scheme.left} (hx : IsMax x) :
    closure {x} = connectedComponent x := by
  rw [connectedComponent_eq_irreducibleComponent_of_smooth U.scheme.hom]
  have hc : closure {x} ∈ irreducibleComponents U.scheme.left := (generic_iff_max x).mpr hx
  exact hc.eq_of_subset isIrreducible_irreducibleComponent
    (isClosed_irreducibleComponent.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr mem_irreducibleComponent))

private theorem generic_source {k : Type} [Field k] {U X : SmoothScheme k}
    (g : Generator U X) {x : g.presentation.scheme} (hx : IsMax x) :
    (sourceMap g).left x ∈ genericPoints U.scheme.left := by
  have hg : x ∈ genericPoints g.presentation.scheme := (generic_iff_max x).mpr hx
  rw [genericPoints_eq_singleton] at hg
  subst x
  obtain ⟨u, hu⟩ := g.presentation.component
  have e := (genericPoint_spec g.presentation.scheme).image (sourceMap g).left.continuous
  rw [Set.image_univ, show Set.range (sourceMap g).left = connectedComponent u from hu,
    isClosed_connectedComponent.closure_eq] at e
  change closure {_} ∈ irreducibleComponents _
  rw [e.def, connectedComponent_eq_irreducibleComponent_of_smooth U.scheme.hom]
  exact irreducibleComponent_mem_irreducibleComponents _

private theorem flat_at_source_generic {k : Type} [Field k]
    {T : Scheme} (U : SmoothScheme k) (f : T ⟶ U.scheme.left)
    (hf : ∀ t, f t ∈ genericPoints U.scheme.left) : Flat f := by
  have := isDomain_stalk_of_smooth U.scheme.hom
  have : IsReduced U.scheme.left := isReduced_of_isReduced_stalk _
  exact Flat.of_stalkMap f fun t ↦ .of_isField
    (isField_stalk_of_closure_mem_irreducibleComponents _ _ (hf t)) _

-- A generic point z factors through the square of Spec κ(z). Its two maps to the smooth
-- factors land at generic points, so the square maps flatly to the product of the sources.
private theorem max_source {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y)
    (z : externalScheme g h) (hz : IsMax z) : IsMax ((toSource P g h).left z) := by
  let E := supportObj g ⊗ supportObj h
  let r := E.left.fromSpecResidueField z
  let T := Over.mk (r ≫ E.hom)
  let t : T ⟶ E := Over.homMk r rfl
  let a := t ≫ fst (supportObj g) (supportObj h)
  let b := t ≫ snd (supportObj g) (supportObj h)
  have ha : Flat (a ≫ sourceMap g).left := by
    apply flat_at_source_generic U
    intro p
    change (sourceMap g).left (pullback.fst (generatorBase g) (generatorBase h) (r p)) ∈ _
    rw [show r p = z from E.left.fromSpecResidueField_apply _ _]
    exact generic_source g (max_flat (pullback.fst (generatorBase g) (generatorBase h)) hz)
  have hb : Flat (b ≫ sourceMap h).left := by
    apply flat_at_source_generic V
    intro p
    change (sourceMap h).left (pullback.snd (generatorBase g) (generatorBase h) (r p)) ∈ _
    rw [show r p = z from E.left.fromSpecResidueField_apply _ _]
    exact generic_source h (max_flat (pullback.snd (generatorBase g) (generatorBase h)) hz)
  have : Flat ((a ⊗ₘ b) ≫ toSource P g h).left := by
    rw [show (a ⊗ₘ b) ≫ toSource P g h = ((a ≫ sourceMap g) ⊗ₘ (b ≫ sourceMap h)) ≫
      (productIso P U V).inv by simp [toSource]]
    have := product_property @Flat (a ≫ sourceMap g) (b ≫ sourceMap h) ha hb
    have : IsIso (productIso P U V).inv.left := (Over.forget _).map_isIso (productIso P U V).inv
    exact inferInstanceAs (Flat (((a ≫ sourceMap g) ⊗ₘ (b ≫ sourceMap h)).left ≫ _))
  let d := lift (𝟙 T) (𝟙 T)
  have hd : d ≫ (a ⊗ₘ b) = t := by ext <;> simp [a, b, d]
  let p := IsLocalRing.closedPoint (E.left.residueField z)
  have he : (a ⊗ₘ b).left (d.left p) = z := by
    change (d ≫ (a ⊗ₘ b)).left p = z
    rw [hd]
    exact E.left.fromSpecResidueField_apply _ _
  exact he ▸ max_through_flat (a ⊗ₘ b).left (toSource P g h).left (d.left p) (he.symm ▸ hz)

private def imageGenerator {k : Type} [Field k] {U X V Y : SmoothScheme k}
    (P : SmoothProductSystem k) (g : Generator U X) (h : Generator V Y)
    (z : irreducibleComponents (externalScheme g h)) : Generator (P.obj U V) (P.obj X Y) := by
  let E := externalScheme g h
  let i := (projection P g h).map
  let s : Closeds E := ⟨z.val, isClosed_of_mem_irreducibleComponents _ z.property⟩
  let I := Scheme.IdealSheafData.vanishingIdeal s
  have hr : Set.range I.subschemeι = z.val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal s
  have : IrreducibleSpace I.subscheme := by
    have := Subtype.irreducibleSpace (hr ▸ z.property.1 : IsIrreducible (Set.range I.subschemeι))
    exact I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.symm.irreducibleSpace_iff.1 this
  have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal s
  have := isIntegral_of_irreducibleSpace_of_isReduced I.subscheme
  have hf := source_finite P g h
  have : IsNoetherian E := noetherian_of_finite (toSource P g h).left
  have hη := (genericPoints.isGenericPoint_ofComponent z).def
  have range_map (B : Scheme) (m : E ⟶ B) (hm : IsClosedMap m) :
      Set.range (I.subschemeι ≫ m) = closure {m z.2.1.genericPoint} := by
    change Set.range (m ∘ I.subschemeι) = _
    rw [Set.range_comp, hr]
    calc
      m '' z.val = m '' closure {(genericPoints.ofComponent z).val} := congrArg _ hη.symm
      _ = closure (m '' {(genericPoints.ofComponent z).val}) :=
        (hm.closure_image_eq_of_continuous m.continuous _).symm
      _ = _ := by rw [Set.image_singleton]; rfl
  refine ⟨⟨closure {i z.2.1.genericPoint}, isClosed_closure⟩, ⟨{
    scheme := I.subscheme
    noetherian := noetherian_of_finite I.subschemeι
    inclusion := I.subschemeι ≫ i
    finite := ?_
    support_eq := range_map _ i i.isClosedEmbedding.isClosedMap
    component := ?_ }⟩⟩
  · rw [Category.assoc, show i ≫ pullback.fst _ _ = _ from projection_source P g h]
    infer_instance
  · rw [Category.assoc, show i ≫ pullback.fst _ _ = _ from projection_source P g h,
      range_map _ _ (toSource P g h).left.isClosedMap]
    exact ⟨_, component_of_max _ (max_source P g h _ ((generic_iff_max _).mp
      (genericPoints.ofComponent z).property))⟩

end FiniteCorrespondenceExternalProduct

open FiniteCorrespondenceExternalProduct

/-- External products include every generic nilpotent length of the actual scheme product. -/
public def finite_correspondence_external_product (k : Type) [Field k] (P : SmoothProductSystem k)
    (U X V Y : SmoothScheme k) (g : Generator U X) (h : Generator V Y) :
    ExternalGeometry P g h := by
  have : IsNoetherian (externalScheme g h) :=
    @noetherian_of_finite _ _ (toSource P g h).left (source_finite P g h) (P.obj U V).noetherian
  exact { projection := projection P g h
          noetherian := inferInstance
          finiteLength := generic_length
          image := imageGenerator P g h
          image_eq := fun _ ↦ rfl }
