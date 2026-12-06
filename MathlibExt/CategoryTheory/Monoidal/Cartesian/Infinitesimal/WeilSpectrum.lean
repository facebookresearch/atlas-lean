/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.DualNumber
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PolynomialLocus
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero

/-!
# Relative spectra of algebras in cartesian categories

A unital map `k →+* (𝟙_ C ⟶ R)` to the global elements of a commutative ring object extends
by restriction to a `k`-algebra structure on the generalized elements `T ⟶ R`. For an external
commutative `k`-algebra `W`, the spectrum presheaf takes `T` to the unital algebra maps
`W →ₐ[k] (T ⟶ R)`. Restriction acts on the target of these maps; an algebra morphism acts
contravariantly on their source. Whenever the relevant presheaves have representations, the
induced morphisms of representing objects are determined by their effect on generalized points.

The spectrum presheaf of `k` is represented by the terminal object. The spectrum presheaf of
`DualNumber k` is represented by the object `D` of square-zero elements, with its augmentation
point corresponding to `0_D`. No closedness, field or characteristic hypothesis is needed.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.12, §I.16 and Appendix A.1.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped AddMonObj MonObj RingObj CommRingObj

universe u v uₖ w w' w''

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R))

/-- A point of the relative spectrum of `W` at `T` is a unital `k`-algebra map from `W` to the
ring `T ⟶ R`, with the target scalar structure induced from the given global scalar map. -/
abbrev PointHom (W : Type w) [CommRing W] [Algebra k W] (T : C) :=
  @AlgHom k W (T ⟶ R) _ _ _ _ (PolynomialLocus.scalarAlgebra R scalars T)

/-- The spectrum presheaf of the external commutative `k`-algebra `W` relative to `R` with
scalar map `scalars` has value `PointHom scalars W T` at `T`, and restricts along
`f : S ⟶ T` by postcomposition with `PolynomialLocus.scalarRestriction R scalars f`. -/
@[reducible]
def presheaf (W : Type w) [CommRing W] [Algebra k W] : Cᵒᵖ ⥤ Type (max v w) where
  obj T := PointHom scalars W T.unop
  map {S T} f := by
    letI := PolynomialLocus.scalarAlgebra R scalars S.unop
    letI := PolynomialLocus.scalarAlgebra R scalars T.unop
    exact TypeCat.ofHom (fun g ↦ (PolynomialLocus.scalarRestriction R scalars f.unop).comp g)
  map_id T := by
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    apply ConcreteCategory.hom_ext
    intro g
    exact AlgHom.ext (fun _ ↦ Category.id_comp _)
  map_comp {S T U} _ _ := by
    let := PolynomialLocus.scalarAlgebra R scalars S.unop
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    let := PolynomialLocus.scalarAlgebra R scalars U.unop
    apply ConcreteCategory.hom_ext
    intro g
    exact AlgHom.ext (fun _ ↦ Category.assoc _ _ _)

/-- The spectrum presheaf sends an algebra point `g` at `T` to the point with values
`f ≫ g a` at `S`, along `f : S ⟶ T`. -/
@[simp]
theorem presheaf_map_apply {W : Type w} [CommRing W] [Algebra k W] {S T : C}
    (f : S ⟶ T) (g : PointHom scalars W T) (a : W) :
    ((presheaf scalars W).map f.op g : PointHom scalars W S) a = f ≫ g a := rfl

/-- The contravariant spectrum functor on external commutative `k`-algebras in a fixed carrier
universe. It sends `W` to `presheaf scalars W`, and an algebra map `A →ₐ[k] B` to the natural
transformation from the presheaf of `B` to that of `A` by precomposition at every parameter. -/
def presheafFunctor : (CommAlgCat.{w} k)ᵒᵖ ⥤ Cᵒᵖ ⥤ Type (max v w) where
  obj W := presheaf scalars W.unop
  map f :=
    { app T := by
        letI := PolynomialLocus.scalarAlgebra R scalars T.unop
        exact TypeCat.ofHom (fun g ↦ g.comp f.unop.hom)
      naturality S T _ := by
        let := PolynomialLocus.scalarAlgebra R scalars S.unop
        let := PolynomialLocus.scalarAlgebra R scalars T.unop
        apply ConcreteCategory.hom_ext
        intro g
        exact AlgHom.ext (fun _ ↦ rfl) }
  map_id _ := by
    apply NatTrans.ext
    funext T
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    apply ConcreteCategory.hom_ext
    intro g
    exact AlgHom.ext (fun _ ↦ rfl)
  map_comp {A B E} f g := by
    apply NatTrans.ext
    funext T
    let := PolynomialLocus.scalarAlgebra R scalars T.unop
    apply ConcreteCategory.hom_ext
    intro a
    exact AlgHom.ext (fun _ ↦ rfl)

/-- The transformation of spectrum presheaves induced by `f : A ⟶ B` sends the point `g` to
`g.comp f.hom` at every parameter `T`. In particular, `Functor.mapIso` gives both directions of
an equivalence of these presheaves when `f` is invertible. -/
@[simp]
theorem presheafFunctor_map_app {A B : CommAlgCat.{w} k} (f : A ⟶ B) (T : C)
    (g : PointHom scalars (B : Type w) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    (((presheafFunctor scalars).map f.op).app (op T) g : PointHom scalars (A : Type w) T) =
      g.comp f.hom := rfl

variable {scalars}
  {A : Type w} [CommRing A] [Algebra k A] {B : Type w'} [CommRing B] [Algebra k B]
  {E : Type w''} [CommRing E] [Algebra k E] {X Y Z : C}

/-- For representations of the spectrum presheaves of `B` and `A` by `X` and `Y`, respectively,
`map eB eA f : X ⟶ Y` is induced by the algebra map `f : A →ₐ[k] B`. It classifies the
composite of `f` with the universal `B`-point on `X`. The carrier universes may differ. -/
def map (eB : (presheaf scalars B).RepresentableBy X) (eA : (presheaf scalars A).RepresentableBy Y)
    (f : A →ₐ[k] B) : X ⟶ Y := by
  letI := PolynomialLocus.scalarAlgebra R scalars X
  exact eA.homEquiv.symm ((eB.homEquiv (𝟙 X)).comp f)

/-- Under the representing bijections for the presheaves of `B` and `A`, postcomposition with
`map eB eA f` sends a generalized `B`-point to its composite with `f : A →ₐ[k] B`. -/
@[simp]
theorem homEquiv_comp_map (eB : (presheaf scalars B).RepresentableBy X)
    (eA : (presheaf scalars A).RepresentableBy Y) (f : A →ₐ[k] B) {T : C} (x : T ⟶ X) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    eA.homEquiv (x ≫ map eB eA f) = (eB.homEquiv x).comp f := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  let := PolynomialLocus.scalarAlgebra R scalars X
  rw [eA.homEquiv_comp, eB.homEquiv_eq x]
  change (PolynomialLocus.scalarRestriction R scalars x).comp (eA.homEquiv (map eB eA f)) =
    ((PolynomialLocus.scalarRestriction R scalars x).comp (eB.homEquiv (𝟙 X))).comp f
  rw [map, Equiv.apply_symm_apply, AlgHom.comp_assoc]

/-- A morphism from the representation of the spectrum of `B` to that of `A` equals the map
induced by `f : A →ₐ[k] B` exactly when it classifies `f` followed by the universal `B`-point. -/
theorem eq_map_iff (eB : (presheaf scalars B).RepresentableBy X)
    (eA : (presheaf scalars A).RepresentableBy Y) (f : A →ₐ[k] B) (g : X ⟶ Y) :
    letI := PolynomialLocus.scalarAlgebra R scalars X
    g = map eB eA f ↔ eA.homEquiv g = (eB.homEquiv (𝟙 X)).comp f := by
  rw [map, Equiv.eq_symm_apply]

/-- The identity algebra map induces the identity on the same representation. -/
@[simp]
theorem map_id (eA : (presheaf scalars A).RepresentableBy X) :
    map eA eA (AlgHom.id k A) = 𝟙 X := by
  simp [map]

/-- The spectrum map of a composite `E →ₐ[k] A →ₐ[k] B` is the composite of the induced maps
in the opposite order, using the same representation of the intermediate presheaf. -/
@[reassoc, simp]
theorem map_comp (eB : (presheaf scalars B).RepresentableBy X)
    (eA : (presheaf scalars A).RepresentableBy Y) (eE : (presheaf scalars E).RepresentableBy Z)
    (f : A →ₐ[k] B) (g : E →ₐ[k] A) :
    map eB eA f ≫ map eA eE g = map eB eE (f.comp g) := by
  let := PolynomialLocus.scalarAlgebra R scalars X
  apply (eq_map_iff eB eE _ _).2
  rw [homEquiv_comp_map, map, Equiv.apply_symm_apply, AlgHom.comp_assoc]

/-- The canonical isomorphism of two representations of the same spectrum presheaf preserves
all generalized algebra points in the forward direction. -/
@[simp]
theorem homEquiv_comp_uniqueUpToIso (e₁ : (presheaf scalars A).RepresentableBy X)
    (e₂ : (presheaf scalars A).RepresentableBy Y) {T : C} (x : T ⟶ X) :
    e₂.homEquiv (x ≫ (e₁.uniqueUpToIso e₂).hom) = e₁.homEquiv x := by
  change e₂.homEquiv (x ≫ e₂.homEquiv.symm (e₁.homEquiv (𝟙 X))) = e₁.homEquiv x
  rw [e₂.comp_homEquiv_symm, Equiv.apply_symm_apply, ← e₁.homEquiv_eq]

/-- The canonical isomorphism of two representations of the same spectrum presheaf preserves
all generalized algebra points in the inverse direction. -/
@[simp]
theorem homEquiv_comp_uniqueUpToIso_inv (e₁ : (presheaf scalars A).RepresentableBy X)
    (e₂ : (presheaf scalars A).RepresentableBy Y) {T : C} (x : T ⟶ Y) :
    e₁.homEquiv (x ≫ (e₁.uniqueUpToIso e₂).inv) = e₂.homEquiv x := by
  rw [← homEquiv_comp_uniqueUpToIso e₁ e₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The canonical comparison of two representations of the spectrum of `A` is the morphism
induced by the identity on `A`, hence is the unique morphism preserving the universal point. -/
theorem uniqueUpToIso_hom_eq_map (e₁ : (presheaf scalars A).RepresentableBy X)
    (e₂ : (presheaf scalars A).RepresentableBy Y) :
    (e₁.uniqueUpToIso e₂).hom = map e₁ e₂ (AlgHom.id k A) := by
  apply (eq_map_iff e₁ e₂ _ _).2
  simpa only [Category.id_comp, AlgHom.comp_id] using
    homEquiv_comp_uniqueUpToIso e₁ e₂ (𝟙 X)

variable (scalars)

/-- The monoidal unit, which is terminal in a cartesian monoidal category, represents the
spectrum presheaf of `k`: the unique arrow `T ⟶ 𝟙_ C` corresponds to the scalar algebra
map `k →ₐ[k] (T ⟶ R)`. -/
def unitRepresentableBy : (presheaf scalars k).RepresentableBy (𝟙_ C) where
  homEquiv {T} := by
    letI := PolynomialLocus.scalarAlgebra R scalars T
    exact
      { toFun _ := Algebra.ofId k (T ⟶ R)
        invFun _ := toUnit T
        left_inv _ := toUnit_unique _ _
        right_inv _ := Subsingleton.elim (α := PointHom scalars k T) _ _ }
  homEquiv_comp {S _} _ _ := by
    exact Subsingleton.elim (α := PointHom scalars k S) _ _

variable {scalars}

/-- Any representing object of the spectrum presheaf of `k` is canonically isomorphic to the
terminal object, by the comparison with `unitRepresentableBy scalars`. -/
def isoUnit (e : (presheaf scalars k).RepresentableBy X) : X ≅ 𝟙_ C :=
  e.uniqueUpToIso (unitRepresentableBy scalars)

/-- For a representation of the spectrum of `A`, an augmentation `a : A →ₐ[k] k` induces the
point `𝟙_ C ⟶ X` given by the spectrum map of `a`. -/
def basepoint (e : (presheaf scalars A).RepresentableBy X) (a : A →ₐ[k] k) : 𝟙_ C ⟶ X :=
  map (unitRepresentableBy scalars) e a

/-- At any parameter `T`, the augmentation point classifies the map `a : A →ₐ[k] k` followed
by the scalar map into `T ⟶ R`. -/
@[simp]
theorem homEquiv_basepoint (e : (presheaf scalars A).RepresentableBy X) (a : A →ₐ[k] k) (T : C) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    e.homEquiv (toUnit T ≫ basepoint e a) = (Algebra.ofId k (T ⟶ R)).comp a :=
  homEquiv_comp_map (unitRepresentableBy scalars) e a (toUnit T)

/-- An augmentation-preserving algebra map `f : A →ₐ[k] B`, with `b.comp f = a`, induces a
map of representing objects taking the point of `b` to the point of `a`. -/
@[reassoc]
theorem basepoint_comp_map (eB : (presheaf scalars B).RepresentableBy X)
    (eA : (presheaf scalars A).RepresentableBy Y) (f : A →ₐ[k] B)
    (a : A →ₐ[k] k) (b : B →ₐ[k] k) (h : b.comp f = a) :
    basepoint eB b ≫ map eB eA f = basepoint eA a := by
  rw [basepoint, map_comp, h, basepoint]

/-- The canonical comparison of any two representations of the spectrum of `A` takes the point
of an augmentation on the first representation to the point of that same augmentation on the
second representation. -/
@[reassoc]
theorem basepoint_comp_uniqueUpToIso (e₁ : (presheaf scalars A).RepresentableBy X)
    (e₂ : (presheaf scalars A).RepresentableBy Y) (a : A →ₐ[k] k) :
    basepoint e₁ a ≫ (e₁.uniqueUpToIso e₂).hom = basepoint e₂ a := by
  rw [uniqueUpToIso_hom_eq_map]
  exact basepoint_comp_map e₁ e₂ _ a a (AlgHom.comp_id a)

section DualNumber

variable (scalars) [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- The canonical first-order infinitesimal object `D` represents the spectrum presheaf of
`DualNumber k` in a braided cartesian monoidal category with the equalizer of squaring and zero
on `R`. The representing equivalence sends `x : T ⟶ D` to the unital `k`-algebra map sending
`ε` to `x ≫ ι`; its inverse factors the image of `ε` through `ι`. -/
def dualNumberRepresentableBy :
    (presheaf scalars (DualNumber k)).RepresentableBy (firstOrderInfinitesimals R) where
  homEquiv {T} := by
    letI := PolynomialLocus.scalarAlgebra R scalars T
    refine (firstOrderInfinitesimals.homEquiv R T).trans
      { toFun d := DualNumber.lift ⟨(Algebra.ofId k (T ⟶ R), d.1), d.2, fun _ ↦ Commute.all ..⟩
        invFun f := ⟨f DualNumber.eps, by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
        left_inv d := Subtype.ext (DualNumber.lift_apply_eps _)
        right_inv _ := DualNumber.algHom_ext (DualNumber.lift_apply_eps _) }
  homEquiv_comp {S T} q x := by
    let := PolynomialLocus.scalarAlgebra R scalars S
    let := PolynomialLocus.scalarAlgebra R scalars T
    apply DualNumber.algHom_ext
    change DualNumber.lift _ DualNumber.eps = q ≫ DualNumber.lift _ DualNumber.eps
    simp only [DualNumber.lift_apply_eps, firstOrderInfinitesimals.homEquiv_apply_coe,
      Category.assoc]

/-- The algebra map corresponding to a generalized point of `D` sends `ε` to its coordinate. -/
@[simp]
theorem dualNumber_homEquiv_eps {T : C} (x : T ⟶ firstOrderInfinitesimals R) :
    ((dualNumberRepresentableBy scalars).homEquiv x : PointHom scalars (DualNumber k) T)
      DualNumber.eps = x ≫ firstOrderInfinitesimals.ι R := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact DualNumber.lift_apply_eps _

/-- Inverting the dual-number representation gives the generalized point of `D` whose
coordinate is the image of `ε` under the given unital algebra map. -/
@[reassoc (attr := simp)]
theorem dualNumber_homEquiv_symm_ι {T : C} (f : PointHom scalars (DualNumber k) T) :
    (dualNumberRepresentableBy scalars).homEquiv.symm f ≫ firstOrderInfinitesimals.ι R =
      f DualNumber.eps := by
  rw [← dualNumber_homEquiv_eps scalars, Equiv.apply_symm_apply]

variable {scalars}

/-- Any object representing the relative spectrum presheaf of `DualNumber k` is canonically
isomorphic to `D`, by the comparison with `dualNumberRepresentableBy scalars`. -/
def isoDualNumber (e : (presheaf scalars (DualNumber k)).RepresentableBy X) :
    X ≅ firstOrderInfinitesimals R :=
  e.uniqueUpToIso (dualNumberRepresentableBy scalars)

/-- Under the canonical comparison `Spec_R(k[ε]) ≅ D`, the point of the constant-coefficient
augmentation `k[ε] →ₐ[k] k` maps to the zero point `0_D`. -/
@[reassoc]
theorem basepoint_comp_isoDualNumber (e : (presheaf scalars (DualNumber k)).RepresentableBy X) :
    basepoint e (TrivSqZeroExt.fstHom k k k) ≫ (isoDualNumber e).hom =
      firstOrderInfinitesimals.zero R := by
  rw [isoDualNumber, basepoint_comp_uniqueUpToIso]
  apply firstOrderInfinitesimals.hom_ext
  rw [firstOrderInfinitesimals.zero_ι, ← dualNumber_homEquiv_eps scalars]
  have h := homEquiv_basepoint (dualNumberRepresentableBy scalars)
    (TrivSqZeroExt.fstHom k k k) (𝟙_ C)
  rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp] at h
  rw [h]
  let := PolynomialLocus.scalarAlgebra R scalars (𝟙_ C)
  exact (Algebra.ofId k (𝟙_ C ⟶ R)).map_zero

end DualNumber

end CategoryTheory.WeilSpectrum
