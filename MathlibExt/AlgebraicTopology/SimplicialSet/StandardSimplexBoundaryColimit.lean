/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplexCategory.Reedy
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# The standard-simplex boundary as its full Reedy face colimit

The mediator evaluates every boundary simplex through its actual epi-image-mono
factor. The proof retains every proper face leg and every simplex operator.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory Limits MorphismProperty Opposite Simplicial
namespace SSet.StandardSimplexBoundaryColimit

/-- An original smaller simplex cannot surject onto the larger original simplex. -/
theorem not_surjective_of_lt {K j : SimplexCategory} (i : K ⟶ j) (hi : K.len < j.len) :
    ¬ Function.Surjective i.toOrderHom := by
  intro hs
  let _ : Epi i := SimplexCategory.epi_iff_surjective.mpr hs
  exact not_le_of_gt hi (SimplexCategory.len_le_of_epi i)

/-- Every actual original latching arrow is an original simplex mono. -/
instance latchingArrow_mono {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    Mono (SimplexCategory.reedy.latchingArrow a) :=
  (SimplexCategory.reedy_direct _).mp a.obj.hom.property

/-- Every original proper latching face has its actual strictly smaller simplex degree. -/
theorem latchingSource_lt {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    (SimplexCategory.reedy.latchingSource a).len < j.len := a.property

/-- The original proper mono is an actual object of the same original latching category. -/
@[implicit_reducible]
def faceObject {K j : SimplexCategory} (i : K ⟶ j) [Mono i] (hi : K.len < j.len) :
    SimplexCategory.reedy.Latching j :=
  ⟨Over.mk ⟨i, (SimplexCategory.reedy_direct i).mpr inferInstance⟩, hi⟩

/-- The original proper mono leg factors through the actual standard boundary. -/
def faceMap {K j : SimplexCategory} (i : K ⟶ j) (hi : K.len < j.len) :
    stdSimplex.{u}.obj K ⟶ (boundary j.len : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.map i) (by
    intro m x hx
    obtain ⟨y, rfl⟩ := hx
    change ¬ Function.Surjective (i.toOrderHom.comp (stdSimplex.objEquiv y).toOrderHom)
    intro hs
    exact not_surjective_of_lt i hi (Function.Surjective.of_comp hs))

/-- Every original proper mono leg retains the same complete represented simplex map. -/
@[reassoc]
theorem faceMap_ι {K j : SimplexCategory} (i : K ⟶ j) (hi : K.len < j.len) :
    faceMap.{u} i hi ≫ (boundary j.len).ι = stdSimplex.map i := rfl

/-- Every original incoming face supplies its unchanged mono map to the actual boundary. -/
@[implicit_reducible]
def boundaryCocone (j : SimplexCategory) :
    Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j) where
  pt := boundary j.len
  ι.app a := faceMap (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a)
  ι.naturality a b f := by
    change stdSimplex.map (SimplexCategory.reedy.latchingComparison f) ≫
      faceMap (SimplexCategory.reedy.latchingArrow b) (latchingSource_lt b) =
        faceMap (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a) ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono (boundary j.len).ι).mp
    rw [Category.assoc, faceMap_ι, faceMap_ι]
    change stdSimplex.map (SimplexCategory.reedy.latchingComparison f) ≫
      stdSimplex.map (SimplexCategory.reedy.latchingArrow b) =
        stdSimplex.map (SimplexCategory.reedy.latchingArrow a)
    rw [← stdSimplex.map_comp, SimplexCategory.reedy.latchingComparison_arrow]

/-- Each actual caller face keeps its full original inclusion into the standard simplex. -/
@[reassoc]
theorem boundaryCocone_ι {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    (boundaryCocone.{u} j).ι.app a ≫ (boundary j.len).ι =
      stdSimplex.map (SimplexCategory.reedy.latchingArrow a) :=
  faceMap_ι (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a)

/-- The original Reedy image factor has the actual original mono as its direct map. -/
instance factor_directMap_mono {M j : SimplexCategory} (g : M ⟶ j) :
    Mono (SimplexCategory.reedy.factor g).directMap :=
  (SimplexCategory.reedy_direct _).mp (SimplexCategory.reedy.factor g).direct_mem

/-- The original Reedy image factor has the actual original epi as its inverse map. -/
instance factor_inverseMap_epi {M j : SimplexCategory} (g : M ⟶ j) :
    Epi (SimplexCategory.reedy.factor g).inverseMap :=
  (SimplexCategory.reedy_inverse _).mp (SimplexCategory.reedy.factor g).inverse_mem

/-- Every original non-surjective simplex has a genuinely proper original Reedy image mono. -/
theorem factor_middle_lt {M j : SimplexCategory} (g : M ⟶ j)
    (hg : ¬ Function.Surjective g.toOrderHom) :
    (SimplexCategory.reedy.factor g).middle.len < j.len := by
  have hl := SimplexCategory.len_le_of_mono (SimplexCategory.reedy.factor g).directMap
  apply lt_of_le_of_ne hl
  intro he
  let _ : IsIso (SimplexCategory.reedy.factor g).directMap :=
    (SimplexCategory.isIso_iff_of_mono _).mpr he
  have hi : Epi g := by
    rw [← (SimplexCategory.reedy.factor g).fac]
    infer_instance
  exact hg (SimplexCategory.epi_iff_surjective.mp hi)

/-- Evaluate the original epi factor as a simplex in the caller's original proper-mono face leg. -/
def evaluateFactor {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M : SimplexCategory}
    (g : M ⟶ j)
    (f : ReedyFactorization (monomorphisms SimplexCategory) (epimorphisms SimplexCategory) g)
    (hf : f.middle.len < j.len) : s.pt.obj (op M) := by
  let _ : Mono f.directMap := f.direct_mem
  exact (s.ι.app (faceObject f.directMap hf)).app (op M)
    (stdSimplex.objEquiv.symm f.inverseMap)

/-- Original unique epi/mono factorization makes the whole evaluated caller value independent of
the factor. -/
theorem evaluateFactor_unique {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M : SimplexCategory}
    (g : M ⟶ j)
    (f f' : ReedyFactorization (monomorphisms SimplexCategory) (epimorphisms SimplexCategory) g)
    (hf : f.middle.len < j.len) (hf' : f'.middle.len < j.len) :
    evaluateFactor s g f hf = evaluateFactor s g f' hf' := by
  have h : f = f' := SimplexCategory.reedy.factor_unique g f f'
  subst f'
  rfl

/-- The actual boundary-simplex value uses its original Reedy epi and proper image mono. -/
def value {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M : SimplexCategory}
    (g : M ⟶ j) (hg : ¬ Function.Surjective g.toOrderHom) : s.pt.obj (op M) :=
  evaluateFactor s g (SimplexCategory.reedy.factor g) (factor_middle_lt g hg)

/-- Any actual original proper epi/mono factor gives the same whole boundary-simplex value. -/
theorem value_eq_evaluateFactor {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M : SimplexCategory}
    (g : M ⟶ j) (hg : ¬ Function.Surjective g.toOrderHom)
    (f : ReedyFactorization (monomorphisms SimplexCategory) (epimorphisms SimplexCategory) g)
    (hf : f.middle.len < j.len) : value s g hg = evaluateFactor s g f hf :=
  evaluateFactor_unique s g _ f _ hf



/-- Composing the actual epi/image/mono factor of an incoming simplex with its original face. -/
@[implicit_reducible]
def compositeFactor {M K j : SimplexCategory} (g : M ⟶ j) (x : M ⟶ K)
    (i : K ⟶ j) [Mono i] (hx : x ≫ i = g) :
    ReedyFactorization (monomorphisms SimplexCategory) (epimorphisms SimplexCategory) g where
  Z := (SimplexCategory.reedy.factor x).middle
  i := (SimplexCategory.reedy.factor x).inverseMap
  p := (SimplexCategory.reedy.factor x).directMap ≫ i
  hi := (SimplexCategory.reedy.factor x).inverse_mem
  hp := by
    apply (SimplexCategory.reedy_direct _).mpr
    infer_instance
  fac := by rw [← Category.assoc, (SimplexCategory.reedy.factor x).fac, hx]

/-- The composed factor retains its original actual mono direct map. -/
instance compositeFactor_directMap_mono {M K j : SimplexCategory} (g : M ⟶ j) (x : M ⟶ K)
    (i : K ⟶ j) [Mono i] (hx : x ≫ i = g) : Mono (compositeFactor g x i hx).directMap :=
  (compositeFactor g x i hx).direct_mem

/-- The actual incoming image remains below the original proper face target degree. -/
theorem compositeFactor_middle_lt {M K j : SimplexCategory} (g : M ⟶ j) (x : M ⟶ K)
    (i : K ⟶ j) [Mono i] (hi : K.len < j.len) (hx : x ≫ i = g) :
    (compositeFactor g x i hx).middle.len < j.len :=
  (SimplexCategory.len_le_of_mono (SimplexCategory.reedy.factor x).directMap).trans_lt hi

/-- The actual original image mono gives the unchanged original proper-face comparison triangle. -/
def compositeFaceComparison {M K j : SimplexCategory} (g : M ⟶ j) (x : M ⟶ K)
    (i : K ⟶ j) [Mono i] (hi : K.len < j.len) (hx : x ≫ i = g) :
    faceObject (compositeFactor g x i hx).directMap (compositeFactor_middle_lt g x i hi hx) ⟶
      faceObject i hi :=
  ⟨Over.homMk ⟨(SimplexCategory.reedy.factor x).directMap,
    (SimplexCategory.reedy_direct _).mpr (factor_directMap_mono x)⟩ (by
      apply WideSubcategory.hom_ext
      rfl)⟩

/-- Evaluating the original composed image factor recovers the whole original incoming face value.
-/
theorem evaluateFactor_composite {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M K : SimplexCategory}
    (g : M ⟶ j) (x : M ⟶ K) (i : K ⟶ j) [Mono i]
    (hi : K.len < j.len) (hx : x ≫ i = g) :
    evaluateFactor s g (compositeFactor g x i hx) (compositeFactor_middle_lt g x i hi hx) =
      (s.ι.app (faceObject i hi)).app (op M) (stdSimplex.objEquiv.symm x) := by
  let f := SimplexCategory.reedy.factor x
  have H := s.w (compositeFaceComparison g x i hi hx)
  have hv := ConcreteCategory.congr_hom (congrArg (fun z ↦ z.app (op M)) H)
    (stdSimplex.objEquiv.symm f.inverseMap)
  change (s.ι.app (faceObject i hi)).app (op M)
      ((stdSimplex.map f.directMap).app (op M) (stdSimplex.objEquiv.symm f.inverseMap)) =
    (s.ι.app (faceObject (f.directMap ≫ i) (compositeFactor_middle_lt g x i hi hx))).app (op M)
      (stdSimplex.objEquiv.symm f.inverseMap) at hv
  rw [← stdSimplex.objEquiv_symm_comp, f.fac] at hv
  exact hv.symm

/-- Original unique Reedy factorization recovers every incoming simplex on its original proper
face. -/
theorem value_eq_face {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M K : SimplexCategory}
    (g : M ⟶ j) (hg : ¬ Function.Surjective g.toOrderHom) (x : M ⟶ K)
    (i : K ⟶ j) [Mono i] (hi : K.len < j.len) (hx : x ≫ i = g) :
    value s g hg = (s.ι.app (faceObject i hi)).app (op M) (stdSimplex.objEquiv.symm x) := by
  rw [value_eq_evaluateFactor s g hg (compositeFactor g x i hx)
    (compositeFactor_middle_lt g x i hi hx)]
  exact evaluateFactor_composite s g x i hi hx

/-- The original identity source comparison retains any original latching face object. -/
def faceToOriginal {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    faceObject (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a) ⟶ a :=
  ⟨Over.homMk ⟨𝟙 _, (SimplexCategory.reedy_direct _).mpr inferInstance⟩ (by
    apply WideSubcategory.hom_ext
    exact Category.id_comp _)⟩

/-- The original source identity comparison recovers the same complete caller face leg. -/
theorem faceToOriginal_leg {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j))
    (a : SimplexCategory.reedy.Latching j) :
    s.ι.app (faceObject (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a)) =
      s.ι.app a := by
  have H := s.w (faceToOriginal a)
  change stdSimplex.map (𝟙 (SimplexCategory.reedy.latchingSource a)) ≫ s.ι.app a =
    s.ι.app (faceObject (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a)) at H
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at H
  exact H.symm

/-- Every original caller leg is retained, for every simplex of that original face. -/
theorem value_eq_original_leg {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M : SimplexCategory}
    (g : M ⟶ j) (hg : ¬ Function.Surjective g.toOrderHom)
    (a : SimplexCategory.reedy.Latching j) (x : M ⟶ SimplexCategory.reedy.latchingSource a)
    (hx : x ≫ SimplexCategory.reedy.latchingArrow a = g) :
    value s g hg = (s.ι.app a).app (op M) (stdSimplex.objEquiv.symm x) := by
  have H := value_eq_face s g hg x (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a) hx
  have he := faceToOriginal_leg s a
  exact H.trans (ConcreteCategory.congr_hom (congrArg (fun z ↦ z.app (op M)) he)
    (stdSimplex.objEquiv.symm x))

/-- Every original simplex operator retains the full original image-factor value. -/
theorem value_operator {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) {M M' : SimplexCategory}
    (g : M ⟶ j) (hg : ¬ Function.Surjective g.toOrderHom) (θ : M' ⟶ M)
    (hg' : ¬ Function.Surjective (θ ≫ g).toOrderHom) :
    s.pt.map θ.op (value s g hg) = value s (θ ≫ g) hg' := by
  let f := SimplexCategory.reedy.factor g
  let a := faceObject f.directMap (factor_middle_lt g hg)
  have hv := value_eq_face s (θ ≫ g) hg' (θ ≫ f.inverseMap) f.directMap (factor_middle_lt g hg)
    (by rw [Category.assoc, f.fac])
  have H := (s.ι.app a).naturality θ.op
  have ht := ConcreteCategory.congr_hom H (stdSimplex.objEquiv.symm f.inverseMap)
  change (s.ι.app a).app (op M')
      ((stdSimplex.obj f.middle).map θ.op (stdSimplex.objEquiv.symm f.inverseMap)) =
    s.pt.map θ.op ((s.ι.app a).app (op M) (stdSimplex.objEquiv.symm f.inverseMap)) at ht
  rw [stdSimplex.map_objEquiv_symm] at ht
  exact ht.symm.trans hv.symm



/-- The actual mediator evaluates each boundary simplex through its original proper image face. -/
def desc {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) :
    (boundary j.len : SSet.{u}) ⟶ s.pt where
  app m := ↾fun x ↦ value s (stdSimplex.objEquiv x.val) x.property
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    have hg : ¬ Function.Surjective (stdSimplex.objEquiv x.val).toOrderHom := x.property
    have hg' : ¬ Function.Surjective (θ.unop ≫ stdSimplex.objEquiv x.val).toOrderHom := by
      intro hs
      exact hg (Function.Surjective.of_comp hs)
    change value s (θ.unop ≫ stdSimplex.objEquiv x.val) hg' =
      s.pt.map θ (value s (stdSimplex.objEquiv x.val) hg)
    exact (value_operator s (stdSimplex.objEquiv x.val) hg θ.unop hg').symm

/-- The actual mediator retains every simplex on every original proper mono face. -/
@[reassoc]
theorem desc_fac {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j))
    (a : SimplexCategory.reedy.Latching j) :
    (boundaryCocone.{u} j).ι.app a ≫ desc s = s.ι.app a := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  let g := stdSimplex.objEquiv x ≫ SimplexCategory.reedy.latchingArrow a
  have hg : ¬ Function.Surjective g.toOrderHom := by
    intro hs
    exact not_surjective_of_lt (SimplexCategory.reedy.latchingArrow a) (latchingSource_lt a)
      (Function.Surjective.of_comp hs)
  change value s g hg = (s.ι.app a).app m x
  have H := value_eq_original_leg s g hg a (stdSimplex.objEquiv x) rfl
  simpa only [Equiv.symm_apply_apply] using H

/-- The original image epi and proper mono represent every boundary simplex on its original face. -/
theorem image_face_simplex {j : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (x : (boundary.{u} j.len).obj m) :
    let g := stdSimplex.objEquiv x.val
    let a := faceObject (SimplexCategory.reedy.factor g).directMap (factor_middle_lt g x.property)
    ((boundaryCocone.{u} j).ι.app a).app m
      (stdSimplex.objEquiv.symm (SimplexCategory.reedy.factor g).inverseMap) = x := by
  dsimp only
  apply Subtype.ext
  change stdSimplex.objEquiv.symm
    ((SimplexCategory.reedy.factor (stdSimplex.objEquiv x.val)).inverseMap ≫
      (SimplexCategory.reedy.factor (stdSimplex.objEquiv x.val)).directMap) = x.val
  rw [(SimplexCategory.reedy.factor (stdSimplex.objEquiv x.val)).fac, Equiv.symm_apply_apply]

/-- Every mediator is uniquely determined by all original proper mono face legs. -/
theorem desc_unique {j : SimplexCategory}
    (s : Cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j))
    (k : (boundary j.len : SSet.{u}) ⟶ s.pt)
    (hk : ∀ a, (boundaryCocone.{u} j).ι.app a ≫ k = s.ι.app a) : k = desc s := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  let g := stdSimplex.objEquiv x.val
  let f := SimplexCategory.reedy.factor g
  let a := faceObject f.directMap (factor_middle_lt g x.property)
  have H := ConcreteCategory.congr_hom (congrArg (fun z ↦ z.app m) (hk a))
    (stdSimplex.objEquiv.symm f.inverseMap)
  change k.app m (((boundaryCocone.{u} j).ι.app a).app m (stdSimplex.objEquiv.symm f.inverseMap)) =
    (s.ι.app a).app m (stdSimplex.objEquiv.symm f.inverseMap) at H
  have hx := image_face_simplex x
  change ((boundaryCocone.{u} j).ι.app a).app m (stdSimplex.objEquiv.symm f.inverseMap) = x at hx
  rw [hx] at H
  exact H

/-- The original standard-simplex Reedy face cocone is genuinely colimiting in every universe and
degree. -/
def isColimit (j : SimplexCategory) : IsColimit (boundaryCocone.{u} j) where
  desc := desc
  fac := desc_fac
  uniq := desc_unique

/-- The actual original latching colimit is the complete original standard boundary. -/
def colimitIso (j : SimplexCategory) :
    colimit (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j) ≅
      (boundary j.len : SSet.{u}) :=
  colimit.isoColimitCocone ⟨boundaryCocone.{u} j, isColimit.{u} j⟩

/-- Every original colimit injection retains its whole original proper mono boundary leg. -/
@[reassoc]
theorem colimitIso_ι_hom {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    colimit.ι (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j) a ≫ (colimitIso.{u} j).hom =
      (boundaryCocone.{u} j).ι.app a :=
  colimit.isoColimitCocone_ι_hom ⟨boundaryCocone.{u} j, isColimit.{u} j⟩ a

/-- Every original boundary face recovers the same original latching colimit injection under the
inverse. -/
@[reassoc]
theorem colimitIso_leg_inv {j : SimplexCategory} (a : SimplexCategory.reedy.Latching j) :
    (boundaryCocone.{u} j).ι.app a ≫ (colimitIso.{u} j).inv =
      colimit.ι (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j) a := by
  rw [← colimitIso_ι_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original whole latching map is exactly the original boundary inclusion after the colimit
iso. -/
theorem latchingMap_eq (j : SimplexCategory) :
    ReedyStructure.latchingMap SimplexCategory.reedy stdSimplex.{u} j =
      (colimitIso.{u} j).hom ≫ (boundary j.len).ι := by
  apply colimit.hom_ext
  intro a
  rw [ReedyStructure.latchingMap_ι, ← Category.assoc, colimitIso_ι_hom, boundaryCocone_ι]

/-- The complete inverse colimit map is the same original image-factor mediator. -/
theorem colimitIso_inv_eq (j : SimplexCategory) :
    (colimitIso.{u} j).inv =
      desc (colimit.cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j)) :=
  rfl

/-- The inverse retains every original boundary simplex's original epi and proper image face. -/
theorem colimitIso_inv_app {j : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (x : (boundary.{u} j.len).obj m) :
    (colimitIso.{u} j).inv.app m x =
      value (colimit.cocone (SimplexCategory.reedy.latchingDiagram stdSimplex.{u} j))
        (stdSimplex.objEquiv x.val) x.property := rfl

end SSet.StandardSimplexBoundaryColimit
