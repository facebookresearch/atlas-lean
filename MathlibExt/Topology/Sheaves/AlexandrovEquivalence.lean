/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

public import Mathlib.Topology.Sheaves.Alexandrov
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# Sheaves on upper Alexandrov spaces and preorder diagrams

The principal upper opens form a dense basis. A covering sieve on a principal open
contains its identity, so the induced topology on the opposite preorder is trivial.
The native dense-subsite comparison lemma therefore identifies sheaves with covariant
preorder diagrams. Its inverse is the native right Kan extension from the basis.

The global-sections comparison uses the actual value on the whole space. Restrictions
from this value to the principal opens form a limit cone.
-/

@[expose] public noncomputable section

universe v u w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace Alexandrov

variable {X : Type v} [TopologicalSpace X] [Preorder X] [Topology.IsUpperSet X]
variable {C : Type u} [Category.{w} C]

/-- Principal upper opens form a basis, without requiring antisymmetry of the preorder. -/
lemma isBasis_principalOpens : Opens.IsBasis (Set.range (principalOpen : X → Opens X)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  exact ⟨principalOpen x, ⟨x, rfl⟩, self_mem_principalOpen x,
    (principalOpen_le_iff U).2 hx⟩

instance principals_full : (principals X).Full where
  map_surjective {x y} f :=
    ⟨homOfLE ((principalOpen_le_iff (principalOpen x)).1 f.unop.le),
      Subsingleton.elim _ _⟩

instance principals_coverDense :
    (principals X).leftOp.IsCoverDense (Opens.grothendieckTopology X) := by
  apply (TopCat.Opens.coverDense_iff_isBasis
    (X := TopCat.of X) ((principals X).leftOp)).2
  have h : Set.range (principals X).leftOp.obj =
      Set.range (principalOpen : X → Opens X) := by
    ext U
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.unop, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨op x, rfl⟩
  rw [h]
  exact isBasis_principalOpens

variable (X) in
/-- The basis site of principal upper opens has the trivial Grothendieck topology. -/
lemma principals_inducedTopology_eq_bot :
    (principals X).leftOp.inducedTopology (Opens.grothendieckTopology X) = ⊥ := by
  ext x S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.bot_covering]
  constructor
  · intro hS
    obtain ⟨U, f, ⟨y, g, k, hg, _⟩, hx⟩ :=
      hS x.unop (self_mem_principalOpen x.unop)
    let h : x ⟶ y :=
      (homOfLE (show y.unop ≤ x.unop from k.le hx)).op
    apply Sieve.id_mem_iff_eq_top.mp
    have hh : h ≫ g = 𝟙 x := Subsingleton.elim _ _
    rw [← hh]
    exact S.downward_closed hg h
  · rintro rfl
    simpa only [Sieve.functorPushforward_top] using
      (Opens.grothendieckTopology X).top_mem ((principals X).leftOp.obj x)

instance principals_denseSubsite :
    (principals X).leftOp.IsDenseSubsite (⊥ : GrothendieckTopology Xᵒᵖ)
      (Opens.grothendieckTopology X) := by
  rw [← principals_inducedTopology_eq_bot X]
  infer_instance

variable (X C) in
/-- Sheaves on an upper Alexandrov space are covariant diagrams on its preorder.
The coefficient category has independent object and morphism universes; the limits
required here have the size of the preorder. -/
def sheafDiagramEquivalence [HasLimitsOfSize.{v, v} C] :
    TopCat.Sheaf C (TopCat.of X) ≌ (X ⥤ C) :=
  (((principals X).leftOp.sheafAdjunctionCocontinuous C
      (⊥ : GrothendieckTopology Xᵒᵖ) (Opens.grothendieckTopology X)).toEquivalence.trans
    (sheafBotEquivalence C)).trans (opOpEquivalence X).congrLeft

@[simp]
lemma sheafDiagramEquivalence_functor_obj [HasLimitsOfSize.{v, v} C]
    (F : TopCat.Sheaf C (TopCat.of X)) :
    (sheafDiagramEquivalence X C).functor.obj F = principals X ⋙ F.obj := rfl

@[simp]
lemma sheafDiagramEquivalence_functor_map_app [HasLimitsOfSize.{v, v} C]
    {F G : TopCat.Sheaf C (TopCat.of X)} (f : F ⟶ G) (x : X) :
    ((sheafDiagramEquivalence X C).functor.map f).app x =
      f.hom.app (op (principalOpen x)) := rfl

/-- The restrictions of a global section to principal upper opens. -/
def globalSectionsCone (F : TopCat.Sheaf C (TopCat.of X)) :
    Cone (principals X ⋙ F.obj) where
  pt := F.obj.obj (op ⊤)
  π := {
    app := fun x =>
      F.obj.map (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op
    naturality := by
      intro x y f
      let ρx : op (⊤ : Opens X) ⟶ (principals X).obj x :=
        (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op
      let ρy : op (⊤ : Opens X) ⟶ (principals X).obj y :=
        (homOfLE (show principalOpen y ≤ (⊤ : Opens X) from le_top)).op
      have hρ : ρx ≫ (principals X).map f = ρy := Subsingleton.elim _ _
      exact (Category.id_comp (F.obj.map ρy)).trans
        ((congrArg (fun a : op (⊤ : Opens X) ⟶ (principals X).obj y ↦ F.obj.map a)
          hρ).symm.trans (F.obj.map_comp ρx ((principals X).map f)))
  }

/-- Global sections are the limit of the principal-open diagram of any sheaf.
This limit cone requires no completeness assumption on the coefficient category. -/
def isLimit_globalSectionsCone (F : TopCat.Sheaf C (TopCat.of X)) :
    IsLimit (globalSectionsCone F) := by
  let B := (principals X).leftOp
  let restrictCone (s : Cone (principals X ⋙ F.obj)) :
      B.op ⋙ (Functor.const ((Opens X)ᵒᵖ)).obj s.pt ⟶ B.op ⋙ F.obj :=
    Functor.whiskerLeft (unopUnop X) s.π
  let extend (s : Cone (principals X ⋙ F.obj)) :
      (Functor.const ((Opens X)ᵒᵖ)).obj s.pt ⟶ F.obj :=
    Functor.IsCoverDense.restrictHomEquivHom (G := B) (ℱ' := F) (restrictCone s)
  let fromTop (A : C) (m : A ⟶ F.obj.obj (op ⊤)) :
      (Functor.const ((Opens X)ᵒᵖ)).obj A ⟶ F.obj := {
    app := fun U =>
      m ≫ F.obj.map (homOfLE (show U.unop ≤ (⊤ : Opens X) from le_top)).op
    naturality := by
      intro U V f
      dsimp
      rw [Category.id_comp, Category.assoc, ← F.obj.map_comp]
      exact congrArg (fun a => m ≫ F.obj.map a) (Subsingleton.elim _ _)
  }
  refine {
    lift := fun s => (extend s).app (op ⊤)
    fac := ?_
    uniq := ?_
  }
  · intro s x
    have he : Functor.whiskerLeft B.op (extend s) = restrictCone s :=
      Functor.IsCoverDense.sheafHom_restrict_eq (G := B) (restrictCone s)
    change (extend s).app (op ⊤) ≫
      F.obj.map (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op = _
    have hn : (extend s).app (op ⊤) ≫
        F.obj.map (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op =
        (extend s).app (op (principalOpen x)) :=
      ((extend s).naturality
        (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op).symm.trans
          (Category.id_comp ((extend s).app (op (principalOpen x))))
    have hc : (extend s).app (op (principalOpen x)) = s.π.app x :=
      NatTrans.congr_app he (op (op x))
    exact hn.trans hc
  · intro s m hm
    let φ := fromTop s.pt m
    have hφ : Functor.whiskerLeft B.op φ = restrictCone s := by
      ext x
      exact hm x.unop.unop
    have he : φ = extend s := by
      apply (Functor.IsCoverDense.restrictHomEquivHom (G := B) (ℱ' := F)).symm.injective
      change Functor.whiskerLeft B.op φ = Functor.whiskerLeft B.op (extend s)
      exact hφ.trans
        (Functor.IsCoverDense.sheafHom_restrict_eq (G := B) (restrictCone s)).symm
    have ht := congr_app he (op ⊤)
    have htop : (fromTop s.pt m).app (op ⊤) = m := by
      change m ≫ F.obj.map (homOfLE (show (⊤ : Opens X) ≤ ⊤ from le_top)).op = m
      have hid : (homOfLE (show (⊤ : Opens X) ≤ ⊤ from le_top)).op =
          𝟙 (op (⊤ : Opens X)) := Subsingleton.elim _ _
      exact (congrArg (fun a ↦ m ≫ F.obj.map a) hid).trans
        ((congrArg (fun a ↦ m ≫ a) (F.obj.map_id (op (⊤ : Opens X)))).trans
          (Category.comp_id m))
    exact htop.symm.trans ht

/-- The value of a sheaf on the whole space is the limit of its preorder diagram. -/
def globalSectionsIsoLimit [HasLimitsOfShape X C] (F : TopCat.Sheaf C (TopCat.of X)) :
    F.obj.obj (op ⊤) ≅ limit (principals X ⋙ F.obj) :=
  (isLimit_globalSectionsCone F).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
lemma globalSectionsIsoLimit_hom_π [HasLimitsOfShape X C]
    (F : TopCat.Sheaf C (TopCat.of X)) (x : X) :
    (globalSectionsIsoLimit F).hom ≫ limit.π (principals X ⋙ F.obj) x =
      F.obj.map (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op :=
  limit.conePointUniqueUpToIso_hom_comp (isLimit_globalSectionsCone F) x

variable (X C) in
/-- Global sections, defined by forgetting the sheaf and evaluating on the whole
space, are naturally the limit of the corresponding preorder diagram. -/
def globalSectionsNatIsoLimit [HasLimitsOfSize.{v, v} C] :
    TopCat.Sheaf.forget C (TopCat.of X) ⋙
      (evaluation ((Opens X)ᵒᵖ) C).obj (op ⊤) ≅
    (sheafDiagramEquivalence X C).functor ⋙ lim :=
  NatIso.ofComponents (fun F => globalSectionsIsoLimit F) (by
    intro F G f
    let τ := Functor.whiskerLeft (principals X) f.hom
    let ρx (x : X) : op (⊤ : Opens X) ⟶ (principals X).obj x :=
      (homOfLE (show principalOpen x ≤ (⊤ : Opens X) from le_top)).op
    change f.hom.app (op ⊤) ≫ (globalSectionsIsoLimit G).hom =
      (globalSectionsIsoLimit F).hom ≫ limMap τ
    apply limit.hom_ext
    intro x
    calc
      (f.hom.app (op ⊤) ≫ (globalSectionsIsoLimit G).hom) ≫
          limit.π (principals X ⋙ G.obj) x =
          f.hom.app (op ⊤) ≫ G.obj.map (ρx x) :=
        (Category.assoc _ _ _).trans
          (congrArg (fun a ↦ f.hom.app (op ⊤) ≫ a) (globalSectionsIsoLimit_hom_π G x))
      _ = F.obj.map (ρx x) ≫ f.hom.app ((principals X).obj x) :=
        (f.hom.naturality (ρx x)).symm
      _ = ((globalSectionsIsoLimit F).hom ≫ limMap τ) ≫
          limit.π (principals X ⋙ G.obj) x := by
        symm
        calc
          ((globalSectionsIsoLimit F).hom ≫ limMap τ) ≫
              limit.π (principals X ⋙ G.obj) x =
              (globalSectionsIsoLimit F).hom ≫
                (limit.π (principals X ⋙ F.obj) x ≫ τ.app x) :=
            (Category.assoc _ _ _).trans
              (congrArg (fun a ↦ (globalSectionsIsoLimit F).hom ≫ a) (limMap_π τ x))
          _ = ((globalSectionsIsoLimit F).hom ≫
              limit.π (principals X ⋙ F.obj) x) ≫ τ.app x :=
            (Category.assoc _ _ _).symm
          _ = F.obj.map (ρx x) ≫ τ.app x :=
            congrArg (fun a ↦ a ≫ τ.app x) (globalSectionsIsoLimit_hom_π F x)
          _ = F.obj.map (ρx x) ≫ f.hom.app ((principals X).obj x) :=
            congrArg (fun a ↦ F.obj.map (ρx x) ≫ a)
              (show τ.app x = f.hom.app ((principals X).obj x) from rfl))

variable (X C) in
/-- The sheaf associated to a diagram has global sections naturally isomorphic
to the limit of that diagram, using the earned equivalence and its counit. -/
def diagramGlobalSectionsNatIsoLimit [HasLimitsOfSize.{v, v} C] :
    (sheafDiagramEquivalence X C).inverse ⋙
      (TopCat.Sheaf.forget C (TopCat.of X) ⋙
        (evaluation ((Opens X)ᵒᵖ) C).obj (op ⊤)) ≅ lim :=
  Functor.isoWhiskerLeft _ (globalSectionsNatIsoLimit X C) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sheafDiagramEquivalence X C).counitIso lim ≪≫ lim.leftUnitor

variable (P : Type v) [Preorder P] (C)

/-- The canonical upper Alexandrov topology on any small preorder gives the
same diagram equivalence, with no choice of topology at the call site. -/
def upperSetSheafDiagramEquivalence [HasLimitsOfSize.{v, v} C] :
    TopCat.Sheaf C (TopCat.of (WithUpperSet P)) ≌ (P ⥤ C) :=
  (sheafDiagramEquivalence (WithUpperSet P) C).trans
    (WithUpperSet.ofUpperSetOrderIso.equivalence).congrLeft

end Alexandrov
