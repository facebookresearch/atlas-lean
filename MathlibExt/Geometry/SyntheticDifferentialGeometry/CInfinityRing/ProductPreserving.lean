/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Basic

/-!
# Product-preserving models of the smooth Lawvere theory

A C∞-ring acts on every finite power of its carrier, and on a smooth map by
interpreting each output coordinate. Conversely, a finite-product-preserving functor
from smooth Cartesian spaces to types has a C∞-ring structure on its value at the
one-dimensional space. The canonical product comparisons use all finite powers,
including the empty power, rather than additional chosen coordinates on the carrier.

## References

* I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis* (1991), §I.1.
* A. Kock, *Synthetic Differential Geometry*, second edition (2006), §III.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.CInfinityRing

open Smooth

universe u

/-- The functor of a C∞-ring on smooth Cartesian spaces. Its value on dimension `n`
is `Fin n → R`; a smooth map acts by interpretation of each output coordinate. -/
abbrev toFunctor (R : CInfinityRing.{u}) : CartesianSpace ⥤ Type u where
  obj X := Fin X.dimension → R
  map h := ↾fun a i ↦ R.eval (SmoothOperation.coordinate h i) a
  map_id X := by
    ext a i
    exact R.eval_proj i a
  map_comp h k := by
    ext a i
    change R.eval (SmoothOperation.coordinate (h ≫ k) i) a =
      R.eval (SmoothOperation.coordinate k i) (fun j ↦ R.eval (SmoothOperation.coordinate h j) a)
    rw [SmoothOperation.coordinate_comp]
    exact R.eval_subst _ _ _

/-- The natural transformation associated to a C∞-homomorphism acts on every
finite power by applying the homomorphism coordinatewise. -/
def toNatTrans {R S : CInfinityRing.{u}} (h : Hom R S) : toFunctor R ⟶ toFunctor S where
  app _ := ↾fun a i ↦ h (a i)
  naturality X Y f := by
    ext a i
    exact h.map_eval (SmoothOperation.coordinate f i) a

private lemma map_prodFst_apply (R : CInfinityRing.{u}) (X Y : CartesianSpace)
    (a : Fin (X.dimension + Y.dimension) → R) (i : Fin X.dimension) :
    (toFunctor R).map (CartesianSpace.prodFst X Y) a i = a (i.castAdd Y.dimension) := by
  have h : SmoothOperation.coordinate (CartesianSpace.prodFst X Y) i =
      SmoothOperation.proj (X.dimension + Y.dimension) (i.castAdd Y.dimension) := by
    ext x
    rfl
  change R.eval _ a = _
  rw [h, R.eval_proj]

private lemma map_prodSnd_apply (R : CInfinityRing.{u}) (X Y : CartesianSpace)
    (a : Fin (X.dimension + Y.dimension) → R) (i : Fin Y.dimension) :
    (toFunctor R).map (CartesianSpace.prodSnd X Y) a i = a (Fin.natAdd X.dimension i) := by
  have h : SmoothOperation.coordinate (CartesianSpace.prodSnd X Y) i =
      SmoothOperation.proj (X.dimension + Y.dimension) (Fin.natAdd X.dimension i) := by
    ext x
    rfl
  change R.eval _ a = _
  rw [h, R.eval_proj]

private def mappedProductIsLimit (R : CInfinityRing.{u}) (X Y : CartesianSpace) :
    IsLimit (BinaryFan.mk ((toFunctor R).map (CartesianSpace.prodFst X Y))
      ((toFunctor R).map (CartesianSpace.prodSnd X Y))) :=
  BinaryFan.isLimitMk
    (fun s ↦ ↾fun x ↦ Fin.addCases (s.fst x) (s.snd x))
    (fun s ↦ by
      ext x i
      change (toFunctor R).map (CartesianSpace.prodFst X Y)
        (Fin.addCases (s.fst x) (s.snd x)) i = s.fst x i
      calc
        (toFunctor R).map (CartesianSpace.prodFst X Y)
            (Fin.addCases (s.fst x) (s.snd x)) i =
            Fin.addCases (s.fst x) (s.snd x) (i.castAdd Y.dimension) :=
          map_prodFst_apply R X Y _ i
        _ = s.fst x i := by simp)
    (fun s ↦ by
      ext x i
      change (toFunctor R).map (CartesianSpace.prodSnd X Y)
        (Fin.addCases (s.fst x) (s.snd x)) i = s.snd x i
      calc
        (toFunctor R).map (CartesianSpace.prodSnd X Y)
            (Fin.addCases (s.fst x) (s.snd x)) i =
            Fin.addCases (s.fst x) (s.snd x) (Fin.natAdd X.dimension i) :=
          map_prodSnd_apply R X Y _ i
        _ = s.snd x i := by simp)
    (fun s m hf hg ↦ by
      ext x i
      refine Fin.addCases ?_ ?_ i
      · intro j
        have hh := congrArg (fun f ↦ f x j) hf
        change (toFunctor R).map (CartesianSpace.prodFst X Y) (m x) j = s.fst x j at hh
        change (m x) (j.castAdd Y.dimension) =
          Fin.addCases (s.fst x) (s.snd x) (j.castAdd Y.dimension)
        exact ((map_prodFst_apply R X Y (m x) j).symm.trans hh).trans
          (show s.fst x j = Fin.addCases (s.fst x) (s.snd x) (j.castAdd Y.dimension) by simp)
      · intro j
        have hh := congrArg (fun f ↦ f x j) hg
        change (toFunctor R).map (CartesianSpace.prodSnd X Y) (m x) j = s.snd x j at hh
        change (m x) (Fin.natAdd X.dimension j) =
          Fin.addCases (s.fst x) (s.snd x) (Fin.natAdd X.dimension j)
        exact ((map_prodSnd_apply R X Y (m x) j).symm.trans hh).trans
          (show s.snd x j = Fin.addCases (s.fst x) (s.snd x) (Fin.natAdd X.dimension j) by simp))

instance toFunctor_preservesPair (R : CInfinityRing.{u}) (X Y : CartesianSpace) :
    PreservesLimit (pair X Y) (toFunctor R) := by
  apply preservesLimit_of_preserves_limit_cone (CartesianSpace.productIsLimit X Y)
  exact (isLimitMapConeBinaryFanEquiv (toFunctor R)
    (CartesianSpace.prodFst X Y) (CartesianSpace.prodSnd X Y)).symm
      (mappedProductIsLimit R X Y)

instance toFunctor_preservesBinaryProducts (R : CInfinityRing.{u}) :
    PreservesLimitsOfShape (Discrete WalkingPair) (toFunctor R) where
  preservesLimit {K} := preservesLimit_of_iso_diagram (toFunctor R) (diagramIsoPair K).symm

instance toFunctor_preservesTerminal (R : CInfinityRing.{u}) :
    PreservesLimit (Functor.empty.{0} CartesianSpace) (toFunctor R) := by
  apply preservesLimit_of_preserves_limit_cone CartesianSpace.zeroIsTerminal
  exact (isLimitMapConeEmptyConeEquiv (toFunctor R) (0 : CartesianSpace)).symm
    ((Types.isTerminalEquivUnique (Fin 0 → R)).symm inferInstance)

instance toFunctor_preservesEmptyProducts (R : CInfinityRing.{u}) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (toFunctor R) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal (toFunctor R)

/-- The smooth-theory functor of every C∞-ring preserves all finite products,
including the terminal object. -/
instance toFunctor_preservesFiniteProducts (R : CInfinityRing.{u}) :
    PreservesFiniteProducts (toFunctor R) :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal (toFunctor R)

/-- The fan expressing dimension `n` as the `n`-fold product of the real line,
with the smooth coordinate projections as legs. -/
abbrev powerFan (n : ℕ) : Fan (fun _ : Fin n ↦ CartesianSpace.mk 1) :=
  Fan.mk (CartesianSpace.mk n) (fun i ↦ (SmoothOperation.proj n i).toArrow)

/-- The coordinate fan of every Cartesian space is limiting. Its lift forms the
tuple of scalar components of the given one-dimensional maps, also for `n = 0`. -/
def powerIsLimit (n : ℕ) : IsLimit (powerFan n) :=
  Fan.IsLimit.mk _
    (fun s ↦ SmoothOperation.tuple (fun i ↦ SmoothOperation.ofArrow (s.proj i)))
    (fun s i ↦ by
      calc
        SmoothOperation.tuple (fun j ↦ SmoothOperation.ofArrow (s.proj j)) ≫
            (SmoothOperation.proj n i).toArrow = (SmoothOperation.ofArrow (s.proj i)).toArrow := by
          apply ContMDiffMap.ext
          intro x
          rfl
        _ = s.proj i := SmoothOperation.toArrow_ofArrow _)
    (fun s m h ↦ by
      apply ContMDiffMap.ext
      intro x
      apply (WithLp.equiv 2 (Fin n → ℝ)).injective
      funext i
      exact congrArg (fun y : (CartesianSpace.mk 1).Carrier ↦ y 0)
        (ConcreteCategory.congr_hom (h i) x))

/-- For a finite-product-preserving smooth-theory functor `F`, the canonical
comparison `F(ℝⁿ) ≃ F(ℝ)ⁿ`. Its forward coordinates are `F(πᵢ)`, and its inverse
is the unique lift into the image of the coordinate product fan. -/
def powerEquiv (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F] (n : ℕ) :
    F.obj (CartesianSpace.mk n) ≃ (Fin n → F.obj (CartesianSpace.mk 1)) :=
  (IsLimit.conePointUniqueUpToIso
    (isLimitFanMkObjOfIsLimit F (fun _ : Fin n ↦ CartesianSpace.mk 1)
      (fun i ↦ (SmoothOperation.proj n i).toArrow) (powerIsLimit n))
    (Types.productLimitCone (fun _ : Fin n ↦ F.obj (CartesianSpace.mk 1))).isLimit).toEquiv

/-- Each coordinate of the canonical product comparison is the functor's image
of the corresponding smooth coordinate projection. -/
@[simp]
lemma powerEquiv_apply (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F]
    (n : ℕ) (x : F.obj (CartesianSpace.mk n)) (i : Fin n) :
    powerEquiv F n x i = F.map (SmoothOperation.proj n i).toArrow x := rfl

private lemma comp_projection {X Y : CartesianSpace} (h : X ⟶ Y) (i : Fin Y.dimension) :
    h ≫ (SmoothOperation.proj Y.dimension i).toArrow =
      (SmoothOperation.coordinate h i).toArrow := by
  apply ContMDiffMap.ext
  intro x
  rfl

/-- Product coordinates of the image of a smooth map `h : X → Y` are given by
`F` applied to the scalar-valued coordinate maps of `h`. -/
lemma powerEquiv_map (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F]
    {X Y : CartesianSpace} (h : X ⟶ Y) (x : F.obj X) (i : Fin Y.dimension) :
    powerEquiv F Y.dimension (F.map h x) i =
      F.map (SmoothOperation.coordinate h i).toArrow x := by
  change F.map (SmoothOperation.proj Y.dimension i).toArrow (F.map h x) = _
  have hh := congrArg (fun k ↦ k x) (F.map_comp h (SmoothOperation.proj Y.dimension i).toArrow)
  rw [comp_projection] at hh
  exact hh.symm

private lemma map_tuple_power (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F]
    {n m : ℕ} (g : Fin n → SmoothOperation m) (x : F.obj (CartesianSpace.mk m)) :
    powerEquiv F n (F.map (SmoothOperation.tuple g) x) = fun i ↦ F.map (g i).toArrow x := by
  funext i
  exact powerEquiv_map F (SmoothOperation.tuple g) x i

private lemma subst_toArrow {n m : ℕ} (f : SmoothOperation n)
    (g : Fin n → SmoothOperation m) :
    (f.subst g).toArrow = SmoothOperation.tuple g ≫ f.toArrow := by
  apply ContMDiffMap.ext
  intro x
  rfl

/-- The C∞-ring associated to a finite-product-preserving functor `F` on smooth
Cartesian spaces. Its carrier is `F(ℝ)`, and interpretation is
`F(f) (powerEquiv F n).symm a`, for the one-output arrow associated to `f`. -/
abbrev ofFunctor (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F] :
    CInfinityRing.{u} where
  Carrier := F.obj (CartesianSpace.mk 1)
  eval f a := F.map f.toArrow ((powerEquiv F _).symm a)
  eval_proj i a := congrFun ((powerEquiv F _).apply_symm_apply a) i
  eval_subst f g a := by
    have hh : F.map (SmoothOperation.tuple g) ((powerEquiv F _).symm a) =
        (powerEquiv F _).symm (fun i ↦ F.map (g i).toArrow ((powerEquiv F _).symm a)) := by
      apply (powerEquiv F _).injective
      rw [map_tuple_power, Equiv.apply_symm_apply]
    change F.map (f.subst g).toArrow ((powerEquiv F _).symm a) = _
    rw [subst_toArrow, F.map_comp]
    exact congrArg (fun x ↦ F.map f.toArrow x) hh

/-- The canonical product comparisons commute with natural transformations:
`powerEquiv G n (αₙ x) = fun i ↦ α₁ (powerEquiv F n x i)`. -/
lemma powerEquiv_naturality {F G : CartesianSpace ⥤ Type u}
    [PreservesFiniteProducts F] [PreservesFiniteProducts G] (α : F ⟶ G) (n : ℕ)
    (x : F.obj (CartesianSpace.mk n)) :
    powerEquiv G n (α.app (CartesianSpace.mk n) x) =
      fun i ↦ α.app (CartesianSpace.mk 1) (powerEquiv F n x i) := by
  funext i
  exact (congrArg (fun f ↦ f x) (α.naturality (SmoothOperation.proj n i).toArrow)).symm

private lemma powerEquiv_symm_naturality {F G : CartesianSpace ⥤ Type u}
    [PreservesFiniteProducts F] [PreservesFiniteProducts G] (α : F ⟶ G) (n : ℕ)
    (a : Fin n → F.obj (CartesianSpace.mk 1)) :
    α.app (CartesianSpace.mk n) ((powerEquiv F n).symm a) =
      (powerEquiv G n).symm (fun i ↦ α.app (CartesianSpace.mk 1) (a i)) := by
  apply (powerEquiv G n).injective
  rw [powerEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The C∞-homomorphism induced by a natural transformation of product-preserving
smooth-theory functors is its component at the real line. -/
def fromNatTrans {F G : CartesianSpace ⥤ Type u}
    [PreservesFiniteProducts F] [PreservesFiniteProducts G] (α : F ⟶ G) :
    Hom (ofFunctor F) (ofFunctor G) where
  toFun := α.app (CartesianSpace.mk 1)
  map_eval f a := by
    change α.app (CartesianSpace.mk 1) (F.map f.toArrow ((powerEquiv F _).symm a)) =
      G.map f.toArrow ((powerEquiv G _).symm (fun i ↦ α.app (CartesianSpace.mk 1) (a i)))
    calc
      α.app (CartesianSpace.mk 1) (F.map f.toArrow ((powerEquiv F _).symm a)) =
          G.map f.toArrow (α.app _ ((powerEquiv F _).symm a)) :=
        congrArg (fun h ↦ h ((powerEquiv F _).symm a)) (α.naturality f.toArrow)
      _ = G.map f.toArrow ((powerEquiv G _).symm (fun i ↦ α.app _ (a i))) :=
        congrArg (fun x ↦ G.map f.toArrow x) (powerEquiv_symm_naturality α _ a)

private lemma powerEquiv_toFunctor (R : CInfinityRing.{u}) (n : ℕ)
    (a : Fin n → R) (i : Fin n) :
    powerEquiv (toFunctor R) n a i = fun _ : Fin 1 ↦ a i := by
  funext j
  exact R.eval_proj i a

private lemma powerEquiv_toFunctor_symm (R : CInfinityRing.{u}) (n : ℕ)
    (a : Fin n → Fin 1 → R) (i : Fin n) :
    (powerEquiv (toFunctor R) n).symm a i = a i 0 := by
  have hh := congrArg (fun b : Fin n → Fin 1 → R ↦ b i 0)
    ((powerEquiv (toFunctor R) n).apply_symm_apply a)
  exact (congrFun (powerEquiv_toFunctor R n ((powerEquiv (toFunctor R) n).symm a) i)
    0).symm.trans hh

/-- Recovering the C∞-ring from its power functor interprets a smooth operation
coordinatewise: the component at any `j : Fin 1` is `R.eval f (fun i ↦ a i 0)`. -/
lemma ofFunctor_toFunctor_eval (R : CInfinityRing.{u}) {n : ℕ} (f : SmoothOperation n)
    (a : Fin n → Fin 1 → R) (j : Fin 1) :
    (ofFunctor (toFunctor R)).eval f a j = R.eval f (fun i ↦ a i 0) := by
  have hf : SmoothOperation.coordinate f.toArrow j = f := by ext x; rfl
  change R.eval (SmoothOperation.coordinate f.toArrow j)
    ((powerEquiv (toFunctor R) n).symm a) = _
  rw [hf]
  congr 1
  funext i
  exact powerEquiv_toFunctor_symm R n a i

/-- The comparison from a C∞-ring to the ring recovered from its power functor.
The forward homomorphism forms a one-entry tuple; the inverse selects its zeroth entry. -/
def modelUnitIso (R : CInfinityRing.{u}) : R ≅ ofFunctor (toFunctor R) where
  hom :=
    { toFun := fun x ↦ fun _ : Fin 1 ↦ x
      map_eval f a := by
        funext j
        exact (ofFunctor_toFunctor_eval R f (fun i ↦ fun _ : Fin 1 ↦ a i) j).symm }
  inv :=
    { toFun := fun a ↦ a 0
      map_eval f a := ofFunctor_toFunctor_eval R f a 0 }
  hom_inv_id := by apply Hom.ext; intro x; rfl
  inv_hom_id := by
    apply Hom.ext
    intro a
    funext i
    exact congrArg a (Subsingleton.elim 0 i)

/-- Recovering a product-preserving functor from its C∞-ring gives a naturally
isomorphic functor. The component at dimension `n` is the inverse canonical
product comparison `(powerEquiv F n).symm`. -/
def modelCounitIso (F : CartesianSpace ⥤ Type u) [PreservesFiniteProducts F] :
    toFunctor (ofFunctor F) ≅ F :=
  NatIso.ofComponents (fun X ↦ (powerEquiv F X.dimension).toIso.symm) (fun {X Y} h ↦ by
    ext a
    apply (powerEquiv F Y.dimension).injective
    change powerEquiv F Y.dimension ((powerEquiv F Y.dimension).symm
      ((toFunctor (ofFunctor F)).map h a)) =
        powerEquiv F Y.dimension (F.map h ((powerEquiv F X.dimension).symm a))
    rw [Equiv.apply_symm_apply]
    funext i
    exact (powerEquiv_map F h ((powerEquiv F X.dimension).symm a) i).symm)

/-- The full subcategory of smooth-theory functors to `Type u` that preserve all
finite products. Its morphisms are natural transformations. -/
abbrev ProductModel :=
  ObjectProperty.FullSubcategory
    (fun F : CartesianSpace ⥤ Type u ↦ PreservesFiniteProducts F)

instance (F : ProductModel.{u}) : PreservesFiniteProducts F.obj := F.property

/-- The functor from C∞-rings to product-preserving smooth-theory models, acting
on homomorphisms by their coordinatewise natural transformations. -/
def ringToModel : CInfinityRing.{u} ⥤ ProductModel.{u} where
  obj R := ⟨toFunctor R, inferInstance⟩
  map h := ObjectProperty.homMk (toNatTrans h)
  map_id _ := by
    apply ObjectProperty.hom_ext
    ext X a i
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    ext X a i
    rfl

/-- The functor from product-preserving smooth-theory models to C∞-rings,
using the real-line value as carrier and the real-line component of each natural
transformation as its homomorphism. -/
def modelToRing : ProductModel.{u} ⥤ CInfinityRing.{u} where
  obj F := ofFunctor F.obj
  map α := fromNatTrans α.hom
  map_id _ := by apply Hom.ext; intro x; rfl
  map_comp _ _ := by apply Hom.ext; intro x; rfl

/-- C∞-rings in carrier universe `u` are equivalent to finite-product-preserving
functors from smooth Cartesian spaces to `Type u`. The unit forms one-entry
tuples and evaluates them at zero; the counit uses the canonical finite-power
comparisons, and the forward triangle identity is satisfied. -/
def equivalence : CInfinityRing.{u} ≌ ProductModel.{u} where
  functor := ringToModel
  inverse := modelToRing
  unitIso := NatIso.ofComponents modelUnitIso (fun h ↦ by
    apply Hom.ext
    intro x
    funext i
    rfl)
  counitIso := NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (modelCounitIso F.obj)) (fun α ↦ by
      apply ObjectProperty.hom_ext
      ext X a
      exact (powerEquiv_symm_naturality α.hom X.dimension a).symm)
  functor_unitIso_comp R := by
    apply ObjectProperty.hom_ext
    change toNatTrans (modelUnitIso R).hom ≫ (modelCounitIso (toFunctor R)).hom =
      𝟙 (toFunctor R)
    ext X a i
    exact powerEquiv_toFunctor_symm R X.dimension (fun j ↦ fun _ : Fin 1 ↦ a j) i

end SyntheticDifferentialGeometry.CInfinityRing
