/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.KockLawvere

/-!
# Dual numbers and the Kock–Lawvere axiom

For a commutative ring object `R` in a cartesian monoidal category, `dualNumberObj R` is the
object `R ⊗ R` with the ring structure of the dual numbers `R[ε]`: coordinatewise addition, unit
`(1, 0)` and multiplication `(a, b) * (c, e) = (a * c, a * e + b * c)`. Its generalized elements
`T ⟶ dualNumberObj R` are Mathlib's dual numbers `DualNumber (T ⟶ R)`, by
`x ↦ (x ≫ fstHom R, x ≫ sndHom R)` (`homRingEquiv`). It is a commutative `R`-algebra by the
scalar inclusion `inl R`, `r ↦ (r, 0)`, and its element `eps R = (0, 1)` satisfies
`eps R * eps R = 0`. The object is a separate name for `R ⊗ R`, since `R ⊗ R` itself carries
Mathlib's componentwise product monoid structure.

For the object of first-order infinitesimals `D` with a closed structure, the map
`kockLawvereHom R : dualNumberObj R ⟶ (ihom D).obj R`, `(a, b) ↦ (d ↦ a + d * b)`, is the
canonical map `α` of the Kock–Lawvere axiom. It is always a morphism of commutative `R`-algebras,
for the pointwise ring `(ihom D).obj R` with its constant functions (`kockLawvereAlgHom`), and it
is an isomorphism of `R`-algebras exactly when `R` satisfies the Kock–Lawvere axiom
(`isIso_kockLawvereAlgHom_iff`). No invertibility of `2`, or of any other integer, is used: the
term `b * e * d * d` of the pointwise product of `d ↦ a + d * b` and `d ↦ c + d * e` vanishes
because `d * d = 0`. Under the axiom, the slope of a product of function families satisfies the
product rule over their constant parts, and the slope of a constant function is zero.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.1, Proposition 1.1, (1.2) and Corollary 1.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed Opposite
open scoped AddMonObj MonObj RingObj CommRingObj CategoryTheory.MonoidalClosed.Pointwise

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The object underlying the ring object of dual numbers over `R`: the product `R ⊗ R`, whose
first factor carries the constant coefficient and whose second carries the coefficient of `ε`. -/
def dualNumberObj (R : C) : C := R ⊗ R

namespace dualNumberObj

section Coefficients

variable {R : C}

/-- The generalized dual number `a + b ε : T ⟶ dualNumberObj R` with coefficients
`a b : T ⟶ R`, the morphism `lift a b`. -/
def mk {T : C} (a b : T ⟶ R) : T ⟶ dualNumberObj R :=
  lift a b

variable (R) in
/-- The constant coefficient `dualNumberObj R ⟶ R`, `(a, b) ↦ a`: the first projection. -/
def fstHom : dualNumberObj R ⟶ R :=
  fst R R

variable (R) in
/-- The coefficient of `ε`, `dualNumberObj R ⟶ R`, `(a, b) ↦ b`: the second projection. -/
def sndHom : dualNumberObj R ⟶ R :=
  snd R R

/-- The constant coefficient of `a + b ε` is `a`. -/
@[reassoc (attr := simp)]
theorem mk_fstHom {T : C} (a b : T ⟶ R) : mk a b ≫ fstHom R = a :=
  lift_fst a b

/-- The coefficient of `ε` in `a + b ε` is `b`. -/
@[reassoc (attr := simp)]
theorem mk_sndHom {T : C} (a b : T ⟶ R) : mk a b ≫ sndHom R = b :=
  lift_snd a b

/-- Every generalized dual number is `mk` of its two coefficients. -/
@[simp]
theorem mk_fstHom_sndHom {T : C} (x : T ⟶ dualNumberObj R) :
    mk (x ≫ fstHom R) (x ≫ sndHom R) = x :=
  lift_comp_fst_snd (x : T ⟶ R ⊗ R)

/-- Two generalized dual numbers with the same coefficients are equal. -/
@[ext]
theorem hom_ext {T : C} {x y : T ⟶ dualNumberObj R} (h₁ : x ≫ fstHom R = y ≫ fstHom R)
    (h₂ : x ≫ sndHom R = y ≫ sndHom R) : x = y := by
  rw [← mk_fstHom_sndHom x, ← mk_fstHom_sndHom y, h₁, h₂]

/-- Restricting `a + b ε` along `q : T' ⟶ T` restricts both coefficients. -/
theorem comp_mk {T T' : C} (q : T' ⟶ T) (a b : T ⟶ R) : q ≫ mk a b = mk (q ≫ a) (q ≫ b) :=
  comp_lift _ _ _

end Coefficients

section Ring

variable [BraidedCategory C] (R : C) [CommRingObj R]

/-- The presheaf of commutative rings `T ↦ DualNumber (T ⟶ R)` of Mathlib's dual numbers over
the rings of generalized elements `T ⟶ R`; a morphism `q : T' ⟶ T` acts on both coefficients by
precomposition. -/
@[simps]
def presheaf : Cᵒᵖ ⥤ CommRingCat.{v} where
  obj T := CommRingCat.of (DualNumber (T.unop ⟶ R))
  map q := CommRingCat.ofHom
    { toFun x := (q.unop ≫ x.fst, q.unop ≫ x.snd)
      map_one' := TrivSqZeroExt.ext (MonObj.comp_one _) (AddMonObj.comp_zero _)
      map_mul' x y := TrivSqZeroExt.ext (MonObj.comp_mul _ _ _) (by
        change q.unop ≫ (x * y).snd =
          (q.unop ≫ x.fst) * (q.unop ≫ y.snd) + (q.unop ≫ x.snd) * (q.unop ≫ y.fst)
        rw [DualNumber.snd_mul, AddMonObj.comp_add, MonObj.comp_mul, MonObj.comp_mul])
      map_zero' := TrivSqZeroExt.ext (AddMonObj.comp_zero _) (AddMonObj.comp_zero _)
      map_add' x y := TrivSqZeroExt.ext (AddMonObj.comp_add _ _ _) (AddMonObj.comp_add _ _ _) }
  map_id T := CommRingCat.hom_ext (RingHom.ext fun x ↦
    TrivSqZeroExt.ext (Category.id_comp _) (Category.id_comp _))
  map_comp q q' := CommRingCat.hom_ext (RingHom.ext fun x ↦
    TrivSqZeroExt.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

/-- The object `dualNumberObj R` represents `presheaf R`: a generalized element `x` corresponds
to the dual number `(x ≫ fstHom R, x ≫ sndHom R)`, and a dual number `z` to `mk z.fst z.snd`. -/
def representableBy : (presheaf R ⋙ forget _).RepresentableBy (dualNumberObj R) where
  homEquiv :=
    { toFun x := (x ≫ fstHom R, x ≫ sndHom R)
      invFun z := mk z.fst z.snd
      left_inv x := mk_fstHom_sndHom x
      right_inv _ := TrivSqZeroExt.ext (mk_fstHom _ _) (mk_sndHom _ _) }
  homEquiv_comp _ _ := TrivSqZeroExt.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The multiplicative monoid of the dual numbers: the unit is `(1, 0)` and the product is
`(a, b) * (c, e) = (a * c, a * e + b * c)`, the operations of `DualNumber (T ⟶ R)` transported
along `representableBy R`. -/
instance monObj : MonObj (dualNumberObj R) :=
  MonObj.ofRepresentableBy _
    (presheaf R ⋙ forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat)
    (representableBy R)

/-- The additive group of the dual numbers: coordinatewise zero, addition and negation, the
operations of `DualNumber (T ⟶ R)` transported along `representableBy R`. -/
instance addGrpObj : AddGrpObj (dualNumberObj R) :=
  AddGrpObj.ofRepresentableBy _
    (presheaf R ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
      forget₂ AddCommGrpCat AddGrpCat)
    (representableBy R)

/-- The ring isomorphism `(T ⟶ dualNumberObj R) ≃+* DualNumber (T ⟶ R)` between generalized
elements of the dual numbers and Mathlib's dual numbers over `T ⟶ R`:
`x ↦ (x ≫ fstHom R, x ≫ sndHom R)`, with inverse `z ↦ mk z.fst z.snd`. -/
@[simps]
def homRingEquiv (T : C) : (T ⟶ dualNumberObj R) ≃+* DualNumber (T ⟶ R) where
  toFun x := (x ≫ fstHom R, x ≫ sndHom R)
  invFun z := mk z.fst z.snd
  left_inv := (representableBy R).homEquiv.left_inv
  right_inv := (representableBy R).homEquiv.right_inv
  map_mul' :=
    ((yonedaMonObjIsoOfRepresentableBy _
      (presheaf R ⋙ forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat)
      (representableBy R)).hom.app (op T)).hom.map_mul
  map_add' :=
    ((yonedaAddGrpObjIsoOfRepresentableBy _
      (presheaf R ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
        forget₂ AddCommGrpCat AddGrpCat)
      (representableBy R)).hom.app (op T)).hom.map_add

variable {R}

/-- The identification `homRingEquiv` is natural in the parameter object: restriction along
`q : T' ⟶ T` acts on both coefficients by precomposition. -/
theorem homRingEquiv_comp {T T' : C} (q : T' ⟶ T) (x : T ⟶ dualNumberObj R) :
    homRingEquiv R T' (q ≫ x) = ((presheaf R).map q.op).hom (homRingEquiv R T x) :=
  (representableBy R).homEquiv_comp q x

/-- The generalized dual number `mk a b` is Mathlib's dual number `(a, b)`. -/
theorem homRingEquiv_mk {T : C} (a b : T ⟶ R) : homRingEquiv R T (mk a b) = (a, b) :=
  TrivSqZeroExt.ext (mk_fstHom _ _) (mk_sndHom _ _)

/-- Addition of dual numbers is coordinatewise: `(a + b ε) + (c + e ε) = (a + c) + (b + e) ε`. -/
theorem mk_add_mk {T : C} (a b c e : T ⟶ R) : mk a b + mk c e = mk (a + c) (b + e) :=
  (homRingEquiv R T).injective (by
    rw [map_add, homRingEquiv_mk, homRingEquiv_mk, homRingEquiv_mk]
    rfl)

/-- The product of dual numbers: `(a + b ε) * (c + e ε) = a * c + (a * e + b * c) ε`. -/
theorem mk_mul_mk {T : C} (a b c e : T ⟶ R) : mk a b * mk c e = mk (a * c) (a * e + b * c) :=
  (homRingEquiv R T).injective (by
    rw [map_mul, homRingEquiv_mk, homRingEquiv_mk, homRingEquiv_mk]
    exact TrivSqZeroExt.ext rfl (DualNumber.snd_mul _ _))

/-- The unit of the dual numbers is `(1, 0)`. -/
theorem one_eq_mk (T : C) : (1 : T ⟶ dualNumberObj R) = mk 1 0 :=
  (homRingEquiv R T).injective (by
    rw [map_one, homRingEquiv_mk]
    rfl)

/-- The zero of the dual numbers is `(0, 0)`. -/
theorem zero_eq_mk (T : C) : (0 : T ⟶ dualNumberObj R) = mk 0 0 :=
  (homRingEquiv R T).injective (by
    rw [map_zero, homRingEquiv_mk]
    rfl)

variable (R)

/-- Addition of dual numbers is commutative. -/
instance isCommAddMonObj : IsCommAddMonObj (dualNumberObj R) :=
  (isCommAddMonObj_iff_isAddCommutative _).2 fun T ↦ ⟨⟨fun x y ↦ (homRingEquiv R T).injective (by
    rw [map_add, map_add, add_comm])⟩⟩

/-- Multiplication of dual numbers over a commutative ring object is commutative. -/
instance isCommMonObj : IsCommMonObj (dualNumberObj R) :=
  (isCommMonObj_iff_isMulCommutative _).2 fun T ↦ ⟨⟨fun x y ↦ (homRingEquiv R T).injective (by
    rw [map_mul, map_mul, mul_comm])⟩⟩

/-- The ring object of dual numbers over `R`: coordinatewise addition and the product
`(a, b) * (c, e) = (a * c, a * e + b * c)` with unit `(1, 0)`. -/
instance ringObj : RingObj (dualNumberObj R) where
  mul_add := (mul_add_iff _).2 fun T a b c ↦ (homRingEquiv R T).injective (by
    simp only [map_mul, map_add, mul_add])
  add_mul := (add_mul_iff _).2 fun T a b c ↦ (homRingEquiv R T).injective (by
    simp only [map_mul, map_add, add_mul])

/-- The commutative ring object structure on the dual numbers over a commutative ring object:
the ring object `ringObj R`, whose multiplication is commutative by `isCommMonObj R`. -/
instance commRingObj : CommRingObj (dualNumberObj R) where

/-- The scalar inclusion `inl R : R ⟶ dualNumberObj R`, `r ↦ (r, 0)`, which makes the dual
numbers an `R`-algebra. -/
def inl : R ⟶ dualNumberObj R :=
  mk (𝟙 R) 0

variable {R} in
/-- The scalar inclusion sends `r` to `r + 0 ε`. -/
theorem comp_inl {T : C} (r : T ⟶ R) : r ≫ inl R = mk r 0 := by
  rw [inl, comp_mk, Category.comp_id, AddMonObj.comp_zero]

/-- The scalar inclusion `r ↦ (r, 0)` is a ring morphism. -/
instance : IsRingHom (inl R) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ by rw [comp_inl, one_eq_mk])
    (fun a b ↦ by rw [comp_inl, comp_inl, comp_inl, mk_mul_mk, mul_zero, zero_mul, add_zero])
    (fun a b ↦ by rw [comp_inl, comp_inl, comp_inl, mk_add_mk, add_zero])

/-- The constant coefficient `(a, b) ↦ a` is a ring morphism `dualNumberObj R ⟶ R`. -/
instance : IsRingHom (fstHom R) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ by rw [one_eq_mk, mk_fstHom])
    (fun x y ↦ by
      rw [← mk_fstHom_sndHom x, ← mk_fstHom_sndHom y, mk_mul_mk, mk_fstHom, mk_fstHom, mk_fstHom])
    (fun x y ↦ by
      rw [← mk_fstHom_sndHom x, ← mk_fstHom_sndHom y, mk_add_mk, mk_fstHom, mk_fstHom, mk_fstHom])

/-- The dual number `ε = (0, 1) : 𝟙_ C ⟶ dualNumberObj R`. -/
def eps : 𝟙_ C ⟶ dualNumberObj R :=
  mk 0 1

/-- The dual number `ε` squares to zero. -/
theorem eps_mul_eps : eps R * eps R = 0 := by
  rw [eps, mk_mul_mk, zero_mul, zero_mul, mul_zero, add_zero, zero_eq_mk]

end Ring

section KockLawvere

variable [BraidedCategory C] (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)]

/-- The canonical map `α` of the Kock–Lawvere axiom on the dual numbers,
`kockLawvereHom R : dualNumberObj R ⟶ (ihom D).obj R`, which sends `a + b ε` to the function
`d ↦ a + d * b`: the affine map `affineMap ι` of the coordinate `ι` of `D`. -/
def kockLawvereHom : dualNumberObj R ⟶ (ihom (firstOrderInfinitesimals R)).obj R :=
  affineMap (firstOrderInfinitesimals.ι R)

variable {R} in
/-- The map `α` sends the generalized dual number `a + b ε` to the function
`(d, t) ↦ a t + d * b t`. -/
@[simp]
theorem uncurry_mk_comp_kockLawvereHom {T : C} (a b : T ⟶ R) :
    uncurry (mk a b ≫ kockLawvereHom R) =
      snd _ T ≫ a + (fst _ T ≫ firstOrderInfinitesimals.ι R) * (snd _ T ≫ b) :=
  uncurry_lift_comp_affineMap a b

/-- The map `α` is a ring morphism from the dual numbers to the pointwise ring of functions on
`D`, with no further hypothesis: the term `b * e * d * d` of the pointwise product of
`d ↦ a + d * b` and `d ↦ c + d * e` vanishes because `d * d = 0`. -/
instance : IsRingHom (kockLawvereHom R) := by
  refine IsRingHom.ofPointLaws _ (fun T ↦ ?_) (@fun T x y ↦ ?_) (@fun T x y ↦ ?_)
  · apply uncurry_injective
    rw [one_eq_mk, uncurry_mk_comp_kockLawvereHom, uncurry_one, MonObj.comp_one,
      AddMonObj.comp_zero, mul_zero, add_zero]
  · obtain ⟨a, b, rfl⟩ : ∃ a b, mk a b = x := ⟨_, _, mk_fstHom_sndHom x⟩
    obtain ⟨c, e, rfl⟩ : ∃ c e, mk c e = y := ⟨_, _, mk_fstHom_sndHom y⟩
    apply uncurry_injective
    rw [mk_mul_mk, uncurry_mul, uncurry_mk_comp_kockLawvereHom, uncurry_mk_comp_kockLawvereHom,
      uncurry_mk_comp_kockLawvereHom]
    have hd := firstOrderInfinitesimals.comp_ι_mul_comp_ι R (fst (firstOrderInfinitesimals R) T)
    simp only [MonObj.comp_mul, AddMonObj.comp_add]
    linear_combination (-((snd _ T ≫ b) * (snd _ T ≫ e))) * hd
  · obtain ⟨a, b, rfl⟩ : ∃ a b, mk a b = x := ⟨_, _, mk_fstHom_sndHom x⟩
    obtain ⟨c, e, rfl⟩ : ∃ c e, mk c e = y := ⟨_, _, mk_fstHom_sndHom y⟩
    apply uncurry_injective
    rw [mk_add_mk, uncurry_add, uncurry_mk_comp_kockLawvereHom, uncurry_mk_comp_kockLawvereHom,
      uncurry_mk_comp_kockLawvereHom]
    simp only [AddMonObj.comp_add]
    ring

/-- The map `α` sends the scalar `r` to the constant function `r`: `inl R ≫ α = const D R`. -/
@[reassoc (attr := simp)]
theorem inl_comp_kockLawvereHom : inl R ≫ kockLawvereHom R = const _ R := by
  apply uncurry_injective
  rw [inl, uncurry_mk_comp_kockLawvereHom, AddMonObj.comp_zero, mul_zero, add_zero,
    Category.comp_id, const, uncurry_curry]

/-- The map `α` sends `ε` to the coordinate function `d ↦ d`, the global element `curry' ι`. -/
theorem eps_comp_kockLawvereHom :
    eps R ≫ kockLawvereHom R = curry' (firstOrderInfinitesimals.ι R) := by
  apply uncurry_injective
  rw [eps, uncurry_mk_comp_kockLawvereHom, AddMonObj.comp_zero, MonObj.comp_one, mul_one,
    zero_add, curry', uncurry_curry, rightUnitor_hom]

/-- The canonical map `α` as a morphism of commutative `R`-algebras: from the dual numbers, an
`R`-algebra by `inl R`, to the pointwise ring `(ihom D).obj R`, an `R`-algebra by the constant
functions `const D R`, in the category of commutative ring objects under `R`. -/
def kockLawvereAlgHom :
    Under.mk (X := CommRingObjCat.mk R) (Y := CommRingObjCat.mk (dualNumberObj R)) ⟨inl R⟩ ⟶
      Under.mk (X := CommRingObjCat.mk R)
        (Y := CommRingObjCat.mk ((ihom (firstOrderInfinitesimals R)).obj R)) ⟨const _ R⟩ :=
  Under.homMk ⟨kockLawvereHom R⟩ (CommRingObjCat.hom_ext (inl_comp_kockLawvereHom R))

/-- The underlying morphism of `kockLawvereAlgHom R` is `α`. -/
@[simp]
theorem kockLawvereAlgHom_right_hom : (kockLawvereAlgHom R).right.hom = kockLawvereHom R :=
  rfl

/-- For a commutative ring object `R` in a cartesian monoidal category, with a chosen object of
first-order infinitesimals `D` carrying a closed structure, the dual numbers are the algebra of
functions on `D` exactly under the Kock–Lawvere axiom. Here the dual-number `R`-algebra `R[ε]` is
`R ⊗ R` with coordinatewise addition, unit `(1, 0)`, multiplication
`(a, b) * (c, e) = (a * c, a * e + b * c)` and scalar inclusion `r ↦ (r, 0)`, and `(ihom D).obj R`
is the pointwise commutative ring object, an `R`-algebra by the constant functions. The map
`α : R[ε] ⟶ (ihom D).obj R`, `(a, b) ↦ (d ↦ a + d * b)`, is a morphism of commutative
`R`-algebras with no further hypothesis, and it is an isomorphism of `R`-algebras if and only if
`R` satisfies the Kock–Lawvere axiom. No integer needs to be invertible. -/
theorem isIso_kockLawvereAlgHom_iff : IsIso (kockLawvereAlgHom R) ↔ KockLawvere R := by
  constructor
  · intro _
    exact ⟨(inferInstance : IsIso ((CommRingObjCat.forget C).map
      ((Under.forget _).map (kockLawvereAlgHom R))))⟩
  · intro h
    have : IsIso (kockLawvereHom R) := h.isIso_affineMap
    have h₁ : IsMonHom (asIso (kockLawvereHom R)).inv := inferInstance
    have h₂ : IsAddMonHom (asIso (kockLawvereHom R)).inv := inferInstance
    rw [asIso_inv] at h₁ h₂
    have : IsRingHom (inv (kockLawvereHom R)) := {}
    have : IsIso ((Under.forget _).map (kockLawvereAlgHom R)) :=
      ⟨⟨{ hom := inv (kockLawvereHom R) },
        CommRingObjCat.hom_ext (IsIso.hom_inv_id (kockLawvereHom R)),
        CommRingObjCat.hom_ext (IsIso.inv_hom_id (kockLawvereHom R))⟩⟩
    exact isIso_of_reflects_iso _ (Under.forget _)

end KockLawvere

section Slope

variable [BraidedCategory C] {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

/-- Under the Kock–Lawvere axiom, `α : R[ε] ⟶ (ihom D).obj R` is an isomorphism. -/
instance : IsIso (kockLawvereHom R) :=
  KockLawvere.isIso_affineMap

/-- Under the Kock–Lawvere axiom, the inverse `(ihom D).obj R ⟶ dualNumberObj R` of `α` is a ring
morphism. -/
instance : IsRingHom (inv (kockLawvereHom R)) := by
  have h₁ : IsMonHom (asIso (kockLawvereHom R)).inv := inferInstance
  have h₂ : IsAddMonHom (asIso (kockLawvereHom R)).inv := inferInstance
  rw [asIso_inv] at h₁ h₂
  exact {}

/-- Under the Kock–Lawvere axiom, the constant coefficient of `α⁻¹` is the constant part. -/
@[reassoc (attr := simp)]
theorem inv_kockLawvereHom_comp_fstHom :
    inv (kockLawvereHom R) ≫ fstHom R = KockLawvere.constantPart R :=
  rfl

/-- Under the Kock–Lawvere axiom, the coefficient of `ε` of `α⁻¹` is the slope. -/
@[reassoc (attr := simp)]
theorem inv_kockLawvereHom_comp_sndHom :
    inv (kockLawvereHom R) ≫ sndHom R = KockLawvere.slope R :=
  rfl

/-- Under the Kock–Lawvere axiom, `α⁻¹` sends a function family `f : T ⟶ (ihom D).obj R` to the
dual number of its constant part and its slope. -/
theorem comp_inv_kockLawvereHom {T : C} (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    f ≫ inv (kockLawvereHom R) =
      mk (f ≫ KockLawvere.constantPart R) (f ≫ KockLawvere.slope R) := by
  rw [← mk_fstHom_sndHom (f ≫ inv (kockLawvereHom R)), Category.assoc, Category.assoc,
    inv_kockLawvereHom_comp_fstHom, inv_kockLawvereHom_comp_sndHom]

/-- Under the Kock–Lawvere axiom, `α⁻¹` sends the constant functions to the scalars:
`const D R ≫ α⁻¹ = inl R`. -/
@[reassoc (attr := simp)]
theorem const_comp_inv_kockLawvereHom : const _ R ≫ inv (kockLawvereHom R) = inl R := by
  rw [← inl_comp_kockLawvereHom, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Slope

end dualNumberObj

namespace KockLawvere

open dualNumberObj

variable [BraidedCategory C] {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

/-- Under the Kock–Lawvere axiom, the constant part of the constant function `r` is `r`. -/
@[simp]
theorem const_comp_constantPart : const _ R ≫ constantPart R = 𝟙 R := by
  rw [← inv_kockLawvereHom_comp_fstHom, const_comp_inv_kockLawvereHom_assoc, inl, mk_fstHom]

/-- Under the Kock–Lawvere axiom, the slope of a constant function is zero. -/
@[simp]
theorem const_comp_slope : const _ R ≫ slope R = 0 := by
  rw [← inv_kockLawvereHom_comp_sndHom, const_comp_inv_kockLawvereHom_assoc, inl, mk_sndHom]

/-- Under the Kock–Lawvere axiom, the constant part of a product of function families is the
product of their constant parts. -/
theorem mul_comp_constantPart {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f * g) ≫ constantPart R = (f ≫ constantPart R) * (g ≫ constantPart R) := by
  conv_lhs => rw [← inv_kockLawvereHom_comp_fstHom, ← Category.assoc]
  rw [MonObj.mul_comp, comp_inv_kockLawvereHom, comp_inv_kockLawvereHom, mk_mul_mk, mk_fstHom]

/-- Under the Kock–Lawvere axiom, slopes satisfy the product rule: the slope of `f * g` is
`f₀ * g₁ + f₁ * g₀`, where `f₀` and `g₀` are the constant parts and `f₁` and `g₁` the slopes. -/
theorem mul_comp_slope {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f * g) ≫ slope R =
      (f ≫ constantPart R) * (g ≫ slope R) + (f ≫ slope R) * (g ≫ constantPart R) := by
  conv_lhs => rw [← inv_kockLawvereHom_comp_sndHom, ← Category.assoc]
  rw [MonObj.mul_comp, comp_inv_kockLawvereHom, comp_inv_kockLawvereHom, mk_mul_mk, mk_sndHom]

/-- Under the Kock–Lawvere axiom, the slope is additive. -/
theorem add_comp_slope {T : C} (f g : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    (f + g) ≫ slope R = f ≫ slope R + g ≫ slope R := by
  conv_lhs => rw [← inv_kockLawvereHom_comp_sndHom, ← Category.assoc]
  rw [AddMonObj.add_comp, comp_inv_kockLawvereHom, comp_inv_kockLawvereHom, mk_add_mk, mk_sndHom]

/-- Under the Kock–Lawvere axiom, the slope is linear over the constant functions: the slope of
`(x ↦ r) * f` is `r` times the slope of `f`. -/
theorem const_mul_comp_slope {T : C} (r : T ⟶ R)
    (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    ((r ≫ const _ R) * f) ≫ slope R = r * (f ≫ slope R) := by
  rw [mul_comp_slope, Category.assoc, Category.assoc, const_comp_constantPart, const_comp_slope,
    Category.comp_id, AddMonObj.comp_zero, zero_mul, add_zero]

end KockLawvere

end CategoryTheory
