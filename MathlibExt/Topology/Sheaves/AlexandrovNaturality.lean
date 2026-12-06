/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

public import MathlibExt.Topology.Sheaves.AlexandrovRightKan
public import Mathlib.Topology.Sheaves.Functors

/-!
# Sheaf and diagram functors along monotone maps

A monotone map of upper Alexandrov spaces gives direct image corresponding to right
Kan extension of covariant diagrams. At `q`, the indexing category consists of points
`p` with `q ≤ f p`. The resulting native adjunction identifies inverse image with
diagram precomposition. No preservation of injectives by inverse image is required.
-/

@[expose] public noncomputable section

universe v u w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace Alexandrov

variable {P Q : Type v} [Preorder P] [Preorder Q]
variable [TopologicalSpace P] [TopologicalSpace Q]
variable [Topology.IsUpperSet P] [Topology.IsUpperSet Q]
variable {C : Type u} [Category.{w} C] [HasLimitsOfSize.{v, v} C]

/-- A monotone map is continuous for the upper Alexandrov topologies. -/
def continuousMap (f : P →o Q) : TopCat.of P ⟶ TopCat.of Q :=
  TopCat.ofHom ⟨f, Topology.IsUpperSet.monotone_iff_continuous.1 f.monotone⟩

/-- The right-Kan indexing category at `q` is the principal-basis indexing category
of the inverse image of the principal upper open at `q`. -/
def preimagePrincipalArrowEquivalence (f : P →o Q) (q : Q) :
    StructuredArrow q f.toFunctor ≌
      StructuredArrow (op ((Opens.map (continuousMap f)).obj (principalOpen q)))
        (principals P) where
  functor := {
    obj := fun a => StructuredArrow.mk (Y := a.right)
      (homOfLE (show principalOpen a.right ≤
          (Opens.map (continuousMap f)).obj (principalOpen q) from
        fun y hy => le_trans a.hom.le (f.monotone hy))).op
    map := fun h => StructuredArrow.homMk h.right (Subsingleton.elim _ _)
    map_id := by intro a; apply StructuredArrow.ext; rfl
    map_comp := by intro a b c h k; apply StructuredArrow.ext; rfl
  }
  inverse := {
    obj := fun a => StructuredArrow.mk (Y := a.right)
      (homOfLE (show q ≤ f a.right from
        a.hom.unop.le (self_mem_principalOpen a.right)))
    map := fun h => StructuredArrow.homMk h.right (Subsingleton.elim _ _)
    map_id := by intro a; apply StructuredArrow.ext; rfl
    map_comp := by intro a b c h k; apply StructuredArrow.ext; rfl
  }
  unitIso := NatIso.ofComponents
    (fun a => StructuredArrow.isoMk (Iso.refl _) (Subsingleton.elim _ _))
    (by intro a b h; apply StructuredArrow.ext; exact Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun a => StructuredArrow.isoMk (Iso.refl _) (Subsingleton.elim _ _))
    (by intro a b h; apply StructuredArrow.ext; exact Subsingleton.elim _ _)
  functor_unitIso_comp := by
    intro a
    apply StructuredArrow.ext
    exact Subsingleton.elim _ _

/-- The counit comparing direct image with the source principal-open diagram. -/
def directImageCounit (f : P →o Q) (F : TopCat.Sheaf C (TopCat.of P)) :
    f.toFunctor ⋙ (sheafDiagramEquivalence Q C).functor.obj
      ((TopCat.Sheaf.pushforward C (continuousMap f)).obj F) ⟶
    (sheafDiagramEquivalence P C).functor.obj F where
  app p := F.obj.map (homOfLE (show principalOpen p ≤
      (Opens.map (continuousMap f)).obj (principalOpen (f p)) from
    fun y hy => f.monotone hy)).op
  naturality := by
    intro p p' h
    let a := ((Opens.map (continuousMap f)).map
      ((principals Q).map (f.toFunctor.map h)).unop).op
    let b := (homOfLE (show principalOpen p' ≤
        (Opens.map (continuousMap f)).obj (principalOpen (f p')) from
      fun y hy => f.monotone hy)).op
    let c := (homOfLE (show principalOpen p ≤
        (Opens.map (continuousMap f)).obj (principalOpen (f p)) from
      fun y hy => f.monotone hy)).op
    let d := (principals P).map h
    have hthin : a ≫ b = c ≫ d := Subsingleton.elim _ _
    change F.obj.map a ≫ F.obj.map b = F.obj.map c ≫ F.obj.map d
    exact (F.obj.map_comp a b).symm.trans
      ((congrArg F.obj.map hthin).trans (F.obj.map_comp c d))

/-- The direct-image counit is natural in the source sheaf. -/
lemma directImageCounit_naturality (f : P →o Q)
    {F G : TopCat.Sheaf C (TopCat.of P)} (α : F ⟶ G) :
    Functor.whiskerLeft f.toFunctor
      (((TopCat.Sheaf.pushforward C (continuousMap f)) ⋙
        (sheafDiagramEquivalence Q C).functor).map α) ≫ directImageCounit f G =
    directImageCounit f F ≫ (sheafDiagramEquivalence P C).functor.map α := by
  ext p
  exact (α.hom.naturality (homOfLE (show principalOpen p ≤
      (Opens.map (continuousMap f)).obj (principalOpen (f p)) from
    fun y hy => f.monotone hy)).op).symm

/-- The actual direct-image principal diagram is pointwise right Kan extension
along the monotone map. -/
def isLimit_directImageKanCone (f : P →o Q) (F : TopCat.Sheaf C (TopCat.of P)) (q : Q) :
    IsLimit ((Functor.RightExtension.mk
      ((sheafDiagramEquivalence Q C).functor.obj
        ((TopCat.Sheaf.pushforward C (continuousMap f)).obj F))
      (directImageCounit f F)).coneAt q) := by
  let U := (Opens.map (continuousMap f)).obj (principalOpen q)
  let e := preimagePrincipalArrowEquivalence f q
  let ep := ((TopCat.Sheaf.pushforwardForgetIso C (continuousMap f)).app F).app
    (op (principalOpen q))
  apply IsLimit.ofIsoLimit ((isLimit_sheafPrincipalKanCone F U).whiskerEquivalence e)
  refine Cone.ext ep.symm ?_
  intro a
  dsimp [directImageCounit, preimagePrincipalArrowEquivalence, ep,
    TopCat.Sheaf.pushforwardForgetIso]
  simp only [Category.id_comp, Category.comp_id, ← F.obj.map_comp]
  congr 1
  exact Subsingleton.elim _ _

instance directImage_isRightKanExtension (f : P →o Q)
    (F : TopCat.Sheaf C (TopCat.of P)) :
    ((sheafDiagramEquivalence Q C).functor.obj
      ((TopCat.Sheaf.pushforward C (continuousMap f)).obj F)).IsRightKanExtension
      (directImageCounit f F) :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension
    (fun q => isLimit_directImageKanCone f F q)

/-- Direct image corresponds to the actual right Kan extension along the monotone map. -/
def directImageIsoRightKan (f : P →o Q) (F : TopCat.Sheaf C (TopCat.of P)) :
    (sheafDiagramEquivalence Q C).functor.obj
      ((TopCat.Sheaf.pushforward C (continuousMap f)).obj F) ≅
    f.toFunctor.ran.obj ((sheafDiagramEquivalence P C).functor.obj F) :=
  Functor.rightKanExtensionUnique _ (directImageCounit f F) _
    (f.toFunctor.ranCounit.app ((sheafDiagramEquivalence P C).functor.obj F))

@[reassoc (attr := simp)]
lemma directImageIsoRightKan_hom_fac (f : P →o Q) (F : TopCat.Sheaf C (TopCat.of P)) :
    Functor.whiskerLeft f.toFunctor (directImageIsoRightKan f F).hom ≫
      f.toFunctor.ranCounit.app ((sheafDiagramEquivalence P C).functor.obj F) =
    directImageCounit f F := by
  simp [directImageIsoRightKan, Functor.rightKanExtensionUnique,
    Functor.rightKanExtensionUniqueOfIso]

variable (C) in
/-- Naturality of direct image and right Kan extension in the source diagram. -/
def pushforwardDiagramNatIsoRan (f : P →o Q) :
    TopCat.Sheaf.pushforward C (continuousMap f) ⋙
      (sheafDiagramEquivalence Q C).functor ≅
    (sheafDiagramEquivalence P C).functor ⋙ f.toFunctor.ran :=
  NatIso.ofComponents (fun F => directImageIsoRightKan f F) (by
    intro F G α
    apply Functor.hom_ext_of_isRightKanExtension
      (F' := f.toFunctor.ran.obj ((sheafDiagramEquivalence P C).functor.obj G))
      (α := f.toFunctor.ranCounit.app ((sheafDiagramEquivalence P C).functor.obj G))
    simp only [Functor.whiskerLeft_comp, Category.assoc, directImageIsoRightKan_hom_fac]
    have h := f.toFunctor.ranCounit.naturality ((sheafDiagramEquivalence P C).functor.map α)
    change Functor.whiskerLeft f.toFunctor
        (f.toFunctor.ran.map ((sheafDiagramEquivalence P C).functor.map α)) ≫
      f.toFunctor.ranCounit.app ((sheafDiagramEquivalence P C).functor.obj G) =
      f.toFunctor.ranCounit.app ((sheafDiagramEquivalence P C).functor.obj F) ≫
        (sheafDiagramEquivalence P C).functor.map α at h
    rw [h, ← Category.assoc, directImageIsoRightKan_hom_fac]
    exact directImageCounit_naturality f α)

/-- At `q`, direct image is the limit over source points `p` satisfying `q ≤ f p`. -/
def directImagePrincipalIsoLimit (f : P →o Q)
    (F : TopCat.Sheaf C (TopCat.of P)) (q : Q) :
    ((TopCat.Sheaf.pushforward C (continuousMap f)).obj F).obj.obj (op (principalOpen q)) ≅
      limit (StructuredArrow.proj q f.toFunctor ⋙
        (sheafDiagramEquivalence P C).functor.obj F) :=
  (isLimit_directImageKanCone f F q).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
lemma directImagePrincipalIsoLimit_hom_π (f : P →o Q)
    (F : TopCat.Sheaf C (TopCat.of P)) (q : Q) (a : StructuredArrow q f.toFunctor) :
    (directImagePrincipalIsoLimit f F q).hom ≫
      limit.π (StructuredArrow.proj q f.toFunctor ⋙
        (sheafDiagramEquivalence P C).functor.obj F) a =
      (((TopCat.Sheaf.pushforwardForgetIso C (continuousMap f)).app F).hom.app
        (op (principalOpen q))) ≫
      F.obj.map ((preimagePrincipalArrowEquivalence f q).functor.obj a).hom := by
  have h := limit.conePointUniqueUpToIso_hom_comp (isLimit_directImageKanCone f F q) a
  dsimp [directImageCounit, TopCat.Sheaf.pushforwardForgetIso] at h ⊢
  simp only [Category.id_comp] at h ⊢
  rw [← F.obj.map_comp] at h
  convert h using 1
  congr 1
  exact Subsingleton.elim _ _

variable (C) in
/-- The right Kan comparison expresses sheaf direct image as the right adjoint
transported from the diagram categories. -/
def pushforwardConjugateIso (f : P →o Q) :
    TopCat.Sheaf.pushforward C (continuousMap f) ≅
      (sheafDiagramEquivalence P C).functor ⋙ f.toFunctor.ran ⋙
        (sheafDiagramEquivalence Q C).inverse :=
  (TopCat.Sheaf.pushforward C (continuousMap f)).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft _ (sheafDiagramEquivalence Q C).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardDiagramNatIsoRan C f) _ ≪≫
    Functor.associator _ _ _

variable (C) in
/-- The diagram adjunction earns an inverse-image/direct-image adjunction on sheaves.
Only the stated coefficient limits are used. -/
def diagramPullbackPushforwardAdjunction (f : P →o Q) :
    ((sheafDiagramEquivalence Q C).functor ⋙
      (Functor.whiskeringLeft P Q C).obj f.toFunctor) ⋙
        (sheafDiagramEquivalence P C).inverse ⊣
    TopCat.Sheaf.pushforward C (continuousMap f) :=
  (((sheafDiagramEquivalence Q C).toAdjunction.comp (f.toFunctor.ranAdjunction C)).comp
    (sheafDiagramEquivalence P C).symm.toAdjunction).ofNatIsoRight
      (pushforwardConjugateIso C f).symm

instance pushforward_isRightAdjoint (f : P →o Q) :
    (TopCat.Sheaf.pushforward C (continuousMap f)).IsRightAdjoint :=
  (diagramPullbackPushforwardAdjunction C f).isRightAdjoint

variable (C) in
/-- Native sheaf inverse image corresponds to diagram precomposition. The native
chosen left adjoint is available because its adjunction was earned above. -/
def pullbackDiagramNatIsoPrecomp (f : P →o Q) :
    (Opens.map (continuousMap f)).sheafPullback C
        (Opens.grothendieckTopology (TopCat.of Q))
          (Opens.grothendieckTopology (TopCat.of P)) ⋙
      (sheafDiagramEquivalence P C).functor ≅
    (sheafDiagramEquivalence Q C).functor ⋙ (Functor.whiskeringLeft P Q C).obj f.toFunctor :=
  Functor.isoWhiskerRight
      (((Opens.map (continuousMap f)).sheafAdjunctionContinuous C
        (Opens.grothendieckTopology (TopCat.of Q))
          (Opens.grothendieckTopology (TopCat.of P))).leftAdjointUniq
        (diagramPullbackPushforwardAdjunction C f)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (sheafDiagramEquivalence P C).counitIso ≪≫
    Functor.rightUnitor _

end Alexandrov
