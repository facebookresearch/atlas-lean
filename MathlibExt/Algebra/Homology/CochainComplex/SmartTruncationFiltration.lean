/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationHomotopy

/-!
# The smart upper-truncation filtration of an unbounded cochain complex

The canonical smart upper truncations of a cochain complex form a filtration
over every integer cut. Its arrows are actual chain maps. They factor the
native inclusions into the ambient complex and are monic in each degree.

The inverse used to construct the arrow from cut `a` to cut `b` is earned:
the complex already truncated at `a` is strictly supported at most `b` when
`a ≤ b`. Thus its second truncation at `b` maps isomorphically to itself.
There is no bound on the ambient complex and no supplied outcome isomorphism.

Ambient maps act naturally on this filtration, and ambient homotopies preserve
its transition arrows degree by degree. These are smart truncations of a
general integer-indexed cochain complex, not partial totals of a bicomplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C]
  (K : CochainComplex C ℤ)

/-- An upper-truncated complex is strictly supported at every larger cut.
The support bound concerns this actual truncated complex, not the ambient one. -/
theorem smartTruncLE_isStrictlyLE_of_le {a b : ℤ} (hab : a ≤ b) :
    (K.truncLE a).IsStrictlyLE b := by
  exact isStrictlyLE_of_le (K.truncLE a) a b hab

/-- Retruncating the actual cut-`a` complex at a larger cut `b` yields a
canonical isomorphism through its native inclusion. -/
def smartTruncLE_retruncationIso {a b : ℤ} (hab : a ≤ b) :
    (K.truncLE a).truncLE b ≅ K.truncLE a := by
  letI := K.smartTruncLE_isStrictlyLE_of_le hab
  exact asIso ((K.truncLE a).ιTruncLE b)

/-- The actual chain map between two smart upper truncations. The source
retruncation isomorphism is earned from its native support. -/
def smartTruncLETransition {a b : ℤ} (hab : a ≤ b) :
    K.truncLE a ⟶ K.truncLE b :=
  (K.smartTruncLE_retruncationIso hab).inv ≫ truncLEMap (K.ιTruncLE a) b

/-- The transition is a factorization of the native inclusion into the
ambient complex. This identity determines every transition uniquely. -/
@[reassoc]
theorem smartTruncLETransition_iota {a b : ℤ} (hab : a ≤ b) :
    K.smartTruncLETransition hab ≫ K.ιTruncLE b = K.ιTruncLE a := by
  unfold smartTruncLETransition
  rw [Category.assoc, ιTruncLE_naturality]
  change (K.smartTruncLE_retruncationIso hab).inv ≫
    (K.smartTruncLE_retruncationIso hab).hom ≫ K.ιTruncLE a = K.ιTruncLE a
  rw [Iso.inv_hom_id_assoc]

/-- Componentwise factorization of the canonical upper-truncation transition. -/
@[reassoc]
theorem smartTruncLETransition_f_iota {a b : ℤ} (hab : a ≤ b) (n : ℤ) :
    (K.smartTruncLETransition hab).f n ≫ (K.ιTruncLE b).f n =
      (K.ιTruncLE a).f n :=
  congr_hom (K.smartTruncLETransition_iota hab) n

/-- Each transition is a monomorphism of cochain complexes. -/
instance smartTruncLETransition_mono {a b : ℤ} (hab : a ≤ b) :
    Mono (K.smartTruncLETransition hab) := by
  letI : Mono (K.ιTruncLE a) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  exact mono_of_mono_fac (K.smartTruncLETransition_iota hab)

/-- Each transition is monic in every cochain degree. -/
instance smartTruncLETransition_f_mono {a b : ℤ} (hab : a ≤ b) (n : ℤ) :
    Mono ((K.smartTruncLETransition hab).f n) := by
  letI : Mono ((K.ιTruncLE a).f n) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  exact mono_of_mono_fac (K.smartTruncLETransition_f_iota hab n)

/-- The same-cut transition is the identity, earned by its ambient factorization. -/
@[simp]
theorem smartTruncLETransition_refl (a : ℤ) :
    K.smartTruncLETransition (le_refl a) = 𝟙 (K.truncLE a) := by
  letI : Mono (K.ιTruncLE a) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  apply (cancel_mono (K.ιTruncLE a)).1
  rw [K.smartTruncLETransition_iota, Category.id_comp]

/-- Successive smart upper-truncation transitions compose strictly. -/
@[reassoc]
theorem smartTruncLETransition_comp {a b d : ℤ} (hab : a ≤ b) (hbd : b ≤ d) :
    K.smartTruncLETransition hab ≫ K.smartTruncLETransition hbd =
      K.smartTruncLETransition (le_trans hab hbd) := by
  letI : Mono (K.ιTruncLE d) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  apply (cancel_mono (K.ιTruncLE d)).1
  rw [Category.assoc, K.smartTruncLETransition_iota,
    K.smartTruncLETransition_iota, K.smartTruncLETransition_iota]

/-- The native smart upper truncations form an actual filtration over all
integers, including arbitrarily negative cuts of an unbounded source. -/
def smartTruncLEFiltration : ℤ ⥤ CochainComplex C ℤ where
  obj a := K.truncLE a
  map f := K.smartTruncLETransition (leOfHom f)
  map_id a := K.smartTruncLETransition_refl a
  map_comp f g := (K.smartTruncLETransition_comp (leOfHom f) (leOfHom g)).symm

/-- The object at every cut is literally the native smart upper truncation. -/
@[simp]
theorem smartTruncLEFiltration_obj (a : ℤ) :
    K.smartTruncLEFiltration.obj a = K.truncLE a := rfl

/-- A filtration arrow is the chain map earned from native retruncation. -/
@[simp]
theorem smartTruncLEFiltration_map {a b : ℤ} (hab : a ≤ b) :
    K.smartTruncLEFiltration.map (homOfLE hab) = K.smartTruncLETransition hab := rfl

/-- The filtration's actual inclusions into the constant ambient complex. -/
def smartTruncLEFiltrationIota :
    K.smartTruncLEFiltration ⟶ (Functor.const ℤ).obj K where
  app a := K.ιTruncLE a
  naturality a b f := by
    change K.smartTruncLETransition (leOfHom f) ≫ K.ιTruncLE b = K.ιTruncLE a ≫ 𝟙 K
    rw [K.smartTruncLETransition_iota, Category.comp_id]

variable {K} {L M : CochainComplex C ℤ}

/-- Every ambient cochain map intertwines the actual smart-truncation arrows. -/
@[reassoc]
theorem smartTruncLETransition_naturality
    (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    truncLEMap f a ≫ L.smartTruncLETransition hab =
      K.smartTruncLETransition hab ≫ truncLEMap f b := by
  letI : Mono (L.ιTruncLE b) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  apply (cancel_mono (L.ιTruncLE b)).1
  rw [Category.assoc, L.smartTruncLETransition_iota, ιTruncLE_naturality,
    Category.assoc, ιTruncLE_naturality, K.smartTruncLETransition_iota_assoc]

/-- The natural transformation induced on the entire smart-truncation filtration. -/
def smartTruncLEFiltrationMap (f : K ⟶ L) :
    K.smartTruncLEFiltration ⟶ L.smartTruncLEFiltration where
  app a := truncLEMap f a
  naturality a b g := (smartTruncLETransition_naturality f (leOfHom g)).symm

/-- The induced filtration map commutes with its ambient inclusion. -/
theorem smartTruncLEFiltrationMap_iota (f : K ⟶ L) (a : ℤ) :
    (smartTruncLEFiltrationMap f).app a ≫ L.ιTruncLE a = K.ιTruncLE a ≫ f :=
  ιTruncLE_naturality f a

/-- The filtration construction acts functorially on identity maps. -/
@[simp]
theorem smartTruncLEFiltrationMap_id (K : CochainComplex C ℤ) :
    smartTruncLEFiltrationMap (𝟙 K) = 𝟙 K.smartTruncLEFiltration := by
  apply NatTrans.ext
  funext a
  exact HomologicalComplex.truncLEMap_id K (ComplexShape.embeddingUpIntLE a)

/-- The filtration construction acts functorially on composite ambient maps. -/
@[reassoc]
theorem smartTruncLEFiltrationMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    smartTruncLEFiltrationMap (f ≫ g) =
      smartTruncLEFiltrationMap f ≫ smartTruncLEFiltrationMap g := by
  apply NatTrans.ext
  funext a
  exact HomologicalComplex.truncLEMap_comp f g (ComplexShape.embeddingUpIntLE a)

/-- The smart-truncation filtration is a functor on all unbounded integer
cochain complexes. No finite first-quadrant totalization is involved. -/
def smartTruncLEFiltrationFunctor : CochainComplex C ℤ ⥤ (ℤ ⥤ CochainComplex C ℤ) where
  obj K := K.smartTruncLEFiltration
  map f := smartTruncLEFiltrationMap f
  map_id K := smartTruncLEFiltrationMap_id K
  map_comp f g := smartTruncLEFiltrationMap_comp f g

variable {f g : K ⟶ L}

/-- The canonical stage homotopies of an ambient homotopy commute strictly
with every integer-cut transition, including the boundary degrees. -/
@[reassoc]
theorem smartTruncLETransition_homotopy_naturality
    (h : _root_.Homotopy f g) {a b : ℤ} (hab : a ≤ b) (n m : ℤ) :
    (K.smartTruncLETransition hab).f n ≫ (h.smartTruncLE b).hom n m =
      (h.smartTruncLE a).hom n m ≫ (L.smartTruncLETransition hab).f m := by
  letI : Mono ((L.ιTruncLE b).f m) := by
    dsimp only [CochainComplex.ιTruncLE]
    infer_instance
  apply (cancel_mono ((L.ιTruncLE b).f m)).1
  rw [Category.assoc, Homotopy.smartTruncLE_hom_iota,
    ← Category.assoc, K.smartTruncLETransition_f_iota,
    Category.assoc, L.smartTruncLETransition_f_iota,
    Homotopy.smartTruncLE_hom_iota]

/-- The ambient inclusion and an arbitrary postcomposition intertwine the
same stage homotopy. This form is useful inside interval-cone coordinates. -/
@[reassoc]
theorem smartTruncLE_hom_iota_comp
    (h : _root_.Homotopy f g) (a n m : ℤ) {X : C} (t : L.X m ⟶ X) :
    (h.smartTruncLE a).hom n m ≫ (L.ιTruncLE a).f m ≫ t =
      (K.ιTruncLE a).f n ≫ h.hom n m ≫ t :=
  Homotopy.smartTruncLE_hom_iota_assoc h a n m t

/-- Changing the cut does not change a stage homotopy after its ambient
factorization. The degreewise statement retains both actual transition maps. -/
theorem smartTruncLE_transition_hom_iota
    (h : _root_.Homotopy f g) {a b : ℤ} (hab : a ≤ b) (n m : ℤ) :
    (K.smartTruncLETransition hab).f n ≫ (h.smartTruncLE b).hom n m ≫
        (L.ιTruncLE b).f m =
      (K.ιTruncLE a).f n ≫ h.hom n m := by
  rw [Homotopy.smartTruncLE_hom_iota, ← Category.assoc,
    K.smartTruncLETransition_f_iota]

/-- An ambient homotopy gives pointwise equality of the induced filtration
maps in the native homotopy category. -/
theorem smartTruncLEFiltrationMap_quotient_eq
    (h : _root_.Homotopy f g) :
    Functor.whiskerRight (smartTruncLEFiltrationMap f)
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)) =
      Functor.whiskerRight (smartTruncLEFiltrationMap g)
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)) := by
  apply NatTrans.ext
  funext a
  exact quotient_map_smartTruncLE_eq h a

/-- An ambient homotopy gives pointwise equality of the induced filtration
maps after fixed-degree homology. -/
theorem smartTruncLEFiltrationMap_homology_eq
    (h : _root_.Homotopy f g) (n : ℤ) :
    Functor.whiskerRight (smartTruncLEFiltrationMap f)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) =
      Functor.whiskerRight (smartTruncLEFiltrationMap g)
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) := by
  apply NatTrans.ext
  funext a
  exact homologyMap_smartTruncLE_eq h a n

end CochainComplex
