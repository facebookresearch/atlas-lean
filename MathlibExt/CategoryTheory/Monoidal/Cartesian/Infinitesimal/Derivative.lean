/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.KockLawvere
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The derivative of a map of the line

Let `R` be a commutative ring object in a cartesian monoidal category satisfying the Kock–Lawvere
axiom, for its object of first-order infinitesimals `D` (coordinate `ι`) with a closed structure.

For a family `F : T ⊗ D ⟶ R`, its slope `KockLawvere.slopeOf F : T ⟶ R` is the coefficient `b`
of its unique affine expansion `F (t, d) = F (t, 0_D) + d * b t` (`fst_comp_add_slopeOf`,
`slopeOf_eq`). Slopes of sums, products, constants and of `d` itself are computed by
`slopeOf_add`, `slopeOf_mul`, `slopeOf_fst_comp` and `slopeOf_snd_comp_ι`.

A morphism `u : U ⟶ R` is invariant under addition of `D` (`IsInvariantUnderInfinitesimals u`)
when `(x, d) ↦ u x + d` factors through `u`; `translate u : U ⊗ D ⟶ U` is a chosen factorization,
unique when `u` is a monomorphism, that is, for a subobject `U` of `R`. The derivative
`KockLawvere.derivative u f : U ⟶ R` of `f : U ⟶ R` is the slope of `(x, d) ↦ f (x + d)` along
that translation. For a monomorphism it is the unique morphism with `f (x + d) = f x + d * f' x`,
an equality of morphisms `U ⊗ D ⟶ R` (`translate_comp_eq`, `derivative_eq`). It is the slope of
`f^D` along the transpose `τ_U : U ⟶ U^D` of the translation:
`f' = τ_U ≫ (ihom D).map f ≫ slope R` (`derivative_eq_transposeTranslate`). For `u = 𝟙 R` this is
the derivative of every morphism `R ⟶ R`, and `f'` may be differentiated again.

The derivative of a family `F : T ⊗ U ⟶ R` in its variable `x : U`, with parameters `t : T`, is
`KockLawvere.familyDerivative u F` (`F (t, x + d) = F (t, x) + d * ∂F (t, x)`); it is natural in
the parameters, and on families that do not depend on the parameters it is the derivative.

No invertibility of `2` is used.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.2, Theorem 2.1, the invariance condition (2.3) and the
  paragraphs following it; §II.5, (5.5)–(5.7).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Invariant

variable {R : C} [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] {U : C}

/-- A morphism `u : U ⟶ R`, usually a monomorphism, is invariant under addition of first-order
infinitesimals when `(x, d) ↦ u x + d`, the morphism `fst U D ≫ u + snd U D ≫ ι : U ⊗ D ⟶ R` for
the object of first-order infinitesimals `D` with coordinate `ι`, factors through `u`. -/
class IsInvariantUnderInfinitesimals (u : U ⟶ R) : Prop where
  exists_translate : ∃ t : U ⊗ firstOrderInfinitesimals R ⟶ U,
    t ≫ u = fst U _ ≫ u + snd U _ ≫ firstOrderInfinitesimals.ι R

variable (u : U ⟶ R) [IsInvariantUnderInfinitesimals u]

/-- The translation `U ⊗ D ⟶ U`, `(x, d) ↦ x + d`, of a morphism `u : U ⟶ R` invariant under
addition of first-order infinitesimals: a chosen factorization of `fst ≫ u + snd ≫ ι` through
`u`. -/
def translate : U ⊗ firstOrderInfinitesimals R ⟶ U :=
  (IsInvariantUnderInfinitesimals.exists_translate (u := u)).choose

/-- The translation lifts `(x, d) ↦ u x + d`. -/
@[reassoc (attr := simp)]
theorem translate_comp :
    translate u ≫ u = fst U _ ≫ u + snd U _ ≫ firstOrderInfinitesimals.ι R :=
  (IsInvariantUnderInfinitesimals.exists_translate (u := u)).choose_spec

variable {u} in
/-- At generalized elements `x : T ⟶ U` and `d : T ⟶ D`, the translate of `x` by `d` has
coordinate `u x + d`. -/
theorem lift_comp_translate_comp {T : C} (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R) :
    lift x d ≫ translate u ≫ u = x ≫ u + d ≫ firstOrderInfinitesimals.ι R := by
  rw [translate_comp, AddMonObj.comp_add, lift_fst_assoc, lift_snd_assoc]

/-- For a monomorphism `u`, any factorization of `fst ≫ u + snd ≫ ι` through `u` is the
translation. -/
theorem eq_translate [Mono u] {t : U ⊗ firstOrderInfinitesimals R ⟶ U}
    (ht : t ≫ u = fst U _ ≫ u + snd U _ ≫ firstOrderInfinitesimals.ι R) : t = translate u :=
  (cancel_mono u).1 (ht.trans (translate_comp u).symm)

/-- For a monomorphism `u`, translation by `0_D` is the identity. -/
@[reassoc (attr := simp)]
theorem lift_zero_comp_translate [Mono u] :
    lift (𝟙 U) (toUnit U ≫ firstOrderInfinitesimals.zero R) ≫ translate u = 𝟙 U :=
  (cancel_mono u).1 (by
    rw [Category.assoc, lift_comp_translate_comp, Category.id_comp,
      firstOrderInfinitesimals.toUnit_zero_ι, add_zero])

/-- The identity of `R` is invariant under addition of first-order infinitesimals, with
translation `(x, d) ↦ x + d`. -/
instance : IsInvariantUnderInfinitesimals (𝟙 R) :=
  ⟨⟨fst R _ + snd R _ ≫ firstOrderInfinitesimals.ι R, by simp⟩⟩

/-- The translation of `R` itself is `(x, d) ↦ x + d`. -/
theorem translate_id :
    translate (𝟙 R) = fst R _ + snd R _ ≫ firstOrderInfinitesimals.ι R :=
  ((eq_translate (𝟙 R) (t := fst R _ + snd R _ ≫ firstOrderInfinitesimals.ι R) (by simp))).symm

end Invariant

namespace KockLawvere

section Slope

variable {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R] {T : C}

/-- Under the Kock–Lawvere axiom, the slope `slopeOf F : T ⟶ R` of a family
`F : T ⊗ D ⟶ R`: the slope `curry ((β_ D T).hom ≫ F) ≫ slope R` of its transpose
`T ⟶ (ihom D).obj R`, `t ↦ (d ↦ F (t, d))`. -/
def slopeOf (F : T ⊗ firstOrderInfinitesimals R ⟶ R) : T ⟶ R :=
  curry ((β_ (firstOrderInfinitesimals R) T).hom ≫ F) ≫ slope R

/-- Under the Kock–Lawvere axiom, every family `F : T ⊗ D ⟶ R` is
`F (t, d) = F (t, 0_D) + d * slopeOf F t`. -/
theorem fst_comp_add_slopeOf (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    fst T _ ≫ (lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F) +
      (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ slopeOf F) = F := by
  have hl : lift (toUnit T ≫ firstOrderInfinitesimals.zero R) (𝟙 T) ≫
      (β_ (firstOrderInfinitesimals R) T).hom ≫ F =
        lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F := by
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  have h := uncurry_eq_constantPart_add_slope
    (curry ((β_ (firstOrderInfinitesimals R) T).hom ≫ F))
  rw [uncurry_curry, constantPart_eq_evalAt, comp_evalAt, uncurry_curry, hl] at h
  have h' := congrArg ((β_ T _).hom ≫ ·) h
  have hββ : (β_ T (firstOrderInfinitesimals R)).hom ≫ (β_ _ T).hom = 𝟙 _ := by
    ext <;> simp
  rw [← Category.assoc, hββ, Category.id_comp, AddMonObj.comp_add, MonObj.comp_mul,
    braiding_hom_snd_assoc, braiding_hom_fst_assoc, braiding_hom_snd_assoc] at h'
  exact h'.symm

/-- Under the Kock–Lawvere axiom, the slope is the second coefficient of any affine expansion: if
`F (t, d) = a t + d * b t`, then `slopeOf F = b`. -/
theorem slopeOf_eq {F : T ⊗ firstOrderInfinitesimals R ⟶ R} {a b : T ⟶ R}
    (h : fst T _ ≫ a + (snd T _ ≫ firstOrderInfinitesimals.ι R) * (fst T _ ≫ b) = F) :
    slopeOf F = b := by
  obtain ⟨p, -, hu⟩ := (kockLawvere_iff R).1 inferInstance T F
  exact congrArg (·.2) ((hu (_, slopeOf F) (fst_comp_add_slopeOf F)).trans (hu (a, b) h).symm)

/-- Under the Kock–Lawvere axiom, the slope of a family `F` is natural in the parameters:
`q ≫ slopeOf F` is the slope of `(q ▷ D) ≫ F` for every `q : T' ⟶ T`. -/
theorem comp_slopeOf {T' : C} (q : T' ⟶ T) (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    q ≫ slopeOf F = slopeOf ((q ▷ _) ≫ F) := by
  refine (slopeOf_eq
    (a := q ≫ lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F) ?_).symm
  conv_rhs => rw [← fst_comp_add_slopeOf F]
  exact (whiskerRight_comp_affine q _ _).symm

/-- Under the Kock–Lawvere axiom, the slope of a sum of families is the sum of their slopes. -/
@[simp]
theorem slopeOf_add (F G : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf (F + G) = slopeOf F + slopeOf G := by
  apply slopeOf_eq (a := lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F +
    lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ G)
  conv_rhs => rw [← fst_comp_add_slopeOf F, ← fst_comp_add_slopeOf G]
  simp only [AddMonObj.comp_add]
  ring

/-- Under the Kock–Lawvere axiom, the product rule for slopes: the slope of `F * G` is
`F₀ * slopeOf G + slopeOf F * G₀`, where `F₀ t = F (t, 0_D)` and `G₀ t = G (t, 0_D)`. -/
theorem slopeOf_mul (F G : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf (F * G) =
      (lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F) * slopeOf G +
        slopeOf F * (lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ G) := by
  apply slopeOf_eq (a := (lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ F) *
    (lift (𝟙 T) (toUnit T ≫ firstOrderInfinitesimals.zero R) ≫ G))
  conv_rhs => rw [← fst_comp_add_slopeOf F, ← fst_comp_add_slopeOf G]
  have hd := firstOrderInfinitesimals.comp_ι_mul_comp_ι R (snd T (firstOrderInfinitesimals R))
  simp only [AddMonObj.comp_add, MonObj.comp_mul]
  linear_combination (-((fst T _ ≫ slopeOf F) * (fst T _ ≫ slopeOf G))) * hd

/-- Under the Kock–Lawvere axiom, a family that does not depend on the infinitesimal has slope zero.
-/
@[simp]
theorem slopeOf_fst_comp (a : T ⟶ R) : slopeOf (fst T (firstOrderInfinitesimals R) ≫ a) = 0 :=
  slopeOf_eq (a := a) (by rw [AddMonObj.comp_zero, mul_zero, add_zero])

/-- Under the Kock–Lawvere axiom, the family `(t, d) ↦ d` has slope one. -/
@[simp]
theorem slopeOf_snd_comp_ι :
    slopeOf (snd T (firstOrderInfinitesimals R) ≫ firstOrderInfinitesimals.ι R) = 1 :=
  slopeOf_eq (a := 0) (by rw [AddMonObj.comp_zero, MonObj.comp_one, mul_one, zero_add])

/-- Under the Kock–Lawvere axiom, multiplying a family by a function of the parameters alone
multiplies its slope. -/
theorem slopeOf_fst_comp_mul (r : T ⟶ R) (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf ((fst T _ ≫ r) * F) = r * slopeOf F := by
  rw [slopeOf_mul, slopeOf_fst_comp, zero_mul, add_zero, lift_fst_assoc, Category.id_comp]

/-- Under the Kock–Lawvere axiom, the slope of the zero family is zero. -/
@[simp]
theorem slopeOf_zero : slopeOf (0 : T ⊗ firstOrderInfinitesimals R ⟶ R) = 0 := by
  rw [← AddMonObj.comp_zero (fst T (firstOrderInfinitesimals R)), slopeOf_fst_comp]

/-- Under the Kock–Lawvere axiom, the slope of the negative of a family is the negative of its
slope. -/
@[simp]
theorem slopeOf_neg (F : T ⊗ firstOrderInfinitesimals R ⟶ R) : slopeOf (-F) = -slopeOf F :=
  eq_neg_of_add_eq_zero_left (by rw [← slopeOf_add, neg_add_cancel, slopeOf_zero])

/-- Under the Kock–Lawvere axiom, the slope of a difference of families is the difference of their
slopes. -/
@[simp]
theorem slopeOf_sub (F G : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf (F - G) = slopeOf F - slopeOf G := by
  rw [sub_eq_add_neg, slopeOf_add, slopeOf_neg, ← sub_eq_add_neg]

end Slope

section Derivative

variable {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R] {U : C} (u : U ⟶ R)
  [IsInvariantUnderInfinitesimals u]

/-- Under the Kock–Lawvere axiom, the derivative `f' : U ⟶ R` of a morphism `f : U ⟶ R` along the
chosen translation of `u : U ⟶ R`, a morphism invariant under addition of first-order
infinitesimals (a subobject of `R` when `u` is a monomorphism): the slope of
`(x, d) ↦ f (x + d)`, that is `slopeOf (translate u ≫ f)`. -/
def derivative (f : U ⟶ R) : U ⟶ R :=
  slopeOf (translate u ≫ f)

variable {u}

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the defining identity of the derivative:
`f (x + d) = f x + d * f' x`, as an equality of morphisms `U ⊗ D ⟶ R`. -/
theorem translate_comp_eq [Mono u] (f : U ⟶ R) :
    translate u ≫ f = fst U _ ≫ f +
      (snd U _ ≫ firstOrderInfinitesimals.ι R) * (fst U _ ≫ derivative u f) := by
  conv_lhs => rw [← fst_comp_add_slopeOf (translate u ≫ f)]
  rw [lift_zero_comp_translate_assoc, derivative]

/-- Under the Kock–Lawvere axiom, any morphism `g : U ⟶ R` with `f (x + d) = f x + d * g x`, along
the chosen translation and as an equality of morphisms `U ⊗ D ⟶ R`, is the derivative
`derivative u f`. -/
theorem derivative_eq {f g : U ⟶ R}
    (h : translate u ≫ f = fst U _ ≫ f +
      (snd U _ ≫ firstOrderInfinitesimals.ι R) * (fst U _ ≫ g)) : derivative u f = g :=
  slopeOf_eq h.symm

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the defining identity at generalized
elements `x : T ⟶ U` and `d : T ⟶ D`: `f (x + d) = f x + d * f' x`. -/
theorem lift_comp_translate_comp_eq [Mono u] {T : C} (f : U ⟶ R) (x : T ⟶ U)
    (d : T ⟶ firstOrderInfinitesimals R) :
    lift x d ≫ translate u ≫ f =
      x ≫ f + (d ≫ firstOrderInfinitesimals.ι R) * (x ≫ derivative u f) := by
  rw [translate_comp_eq, AddMonObj.comp_add, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc,
    lift_fst_assoc]

variable (u) in
/-- The transpose `τ_U : U ⟶ (ihom D).obj U` of the translation, which sends `x` to the
infinitesimal path `d ↦ x + d`: `curry ((β_ D U).hom ≫ translate u)`. -/
def transposeTranslate : U ⟶ (ihom (firstOrderInfinitesimals R)).obj U :=
  curry ((β_ (firstOrderInfinitesimals R) U).hom ≫ translate u)

/-- Under the Kock–Lawvere axiom, the derivative is the slope of `f^D` along the infinitesimal paths
`d ↦ x + d`: `f' = τ_U ≫ (ihom D).map f ≫ slope R`. -/
theorem derivative_eq_transposeTranslate (f : U ⟶ R) :
    derivative u f = transposeTranslate u ≫ (ihom _).map f ≫ slope R := by
  rw [derivative, slopeOf, transposeTranslate, ← Category.assoc (curry _),
    ← curry_natural_right, Category.assoc]

omit [KockLawvere R] in
/-- For a monomorphism `u`, the infinitesimal path `τ_U x` passes through `x` at `0_D`. -/
@[reassoc (attr := simp)]
theorem transposeTranslate_comp_evalAt [Mono u] :
    transposeTranslate u ≫ evalAt (firstOrderInfinitesimals.zero R) U = 𝟙 U := by
  rw [comp_evalAt, transposeTranslate, uncurry_curry, ← Category.assoc]
  convert lift_zero_comp_translate u using 2
  ext <;> simp

/-- Under the Kock–Lawvere axiom, the derivative of `f` restricts along precomposition with every
`q : T ⟶ U`: `(t, d) ↦ f (q t + d)` has slope `q ≫ f'`. -/
theorem comp_derivative {T : C} (q : T ⟶ U) (f : U ⟶ R) :
    q ≫ derivative u f = slopeOf ((q ▷ _) ≫ translate u ≫ f) :=
  comp_slopeOf q _

variable (u) in
/-- Under the Kock–Lawvere axiom, the derivative of a family `F : T ⊗ U ⟶ R` in its variable
`x : U`, with parameters `t : T`, along the chosen translation of `u`: the slope of
`((t, x), d) ↦ F (t, x + d)`, that is `slopeOf ((α_ T U D).hom ≫ (T ◁ translate u) ≫ F)`. -/
def familyDerivative {T : C} (F : T ⊗ U ⟶ R) : T ⊗ U ⟶ R :=
  slopeOf ((α_ T U _).hom ≫ (T ◁ translate u) ≫ F)

omit [Closed (firstOrderInfinitesimals R)] [KockLawvere R] in
/-- For a monomorphism `u`, translation by `0_D` in the variable of a family is the identity. -/
@[reassoc (attr := simp)]
theorem lift_zero_comp_associator_comp_whiskerLeft_translate [Mono u] {T : C} :
    lift (𝟙 (T ⊗ U)) (toUnit _ ≫ firstOrderInfinitesimals.zero R) ≫ (α_ T U _).hom ≫
      (T ◁ translate u) = 𝟙 _ := by
  have h : lift (𝟙 (T ⊗ U)) (toUnit _ ≫ firstOrderInfinitesimals.zero R) ≫ (α_ T U _).hom ≫
      snd T _ = snd T U ≫ lift (𝟙 U) (toUnit U ≫ firstOrderInfinitesimals.zero R) := by
    ext <;> simp
  ext
  · simp
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, ← Category.assoc (α_ T U _).hom,
      ← Category.assoc, h, Category.assoc, lift_zero_comp_translate, Category.comp_id,
      Category.id_comp]

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the defining identity of the derivative of
a family: `F (t, x + d) = F (t, x) + d * ∂F (t, x)`, an equality of morphisms
`(T ⊗ U) ⊗ D ⟶ R`. -/
theorem associator_comp_translate_comp_eq [Mono u] {T : C} (F : T ⊗ U ⟶ R) :
    (α_ T U _).hom ≫ (T ◁ translate u) ≫ F = fst _ _ ≫ F +
      (snd _ _ ≫ firstOrderInfinitesimals.ι R) * (fst _ _ ≫ familyDerivative u F) := by
  conv_lhs => rw [← fst_comp_add_slopeOf ((α_ T U _).hom ≫ (T ◁ translate u) ≫ F)]
  rw [lift_zero_comp_associator_comp_whiskerLeft_translate_assoc, familyDerivative]

/-- Under the Kock–Lawvere axiom, any `G : T ⊗ U ⟶ R` with `F (t, x + d) = F (t, x) + d * G (t, x)`,
along the chosen translation and as an equality of morphisms `(T ⊗ U) ⊗ D ⟶ R`, is the derivative
`familyDerivative u F` of the family. -/
theorem familyDerivative_eq {T : C} {F G : T ⊗ U ⟶ R}
    (h : (α_ T U _).hom ≫ (T ◁ translate u) ≫ F = fst _ _ ≫ F +
      (snd _ _ ≫ firstOrderInfinitesimals.ι R) * (fst _ _ ≫ G)) : familyDerivative u F = G :=
  slopeOf_eq h.symm

/-- Under the Kock–Lawvere axiom, the derivative of a family is natural in the parameters: for
`q : T' ⟶ T`, the derivative of `(q ▷ U) ≫ F` is `(q ▷ U) ≫ ∂F`. -/
theorem familyDerivative_whiskerRight_comp {T T' : C} (q : T' ⟶ T) (F : T ⊗ U ⟶ R) :
    familyDerivative u ((q ▷ U) ≫ F) = (q ▷ U) ≫ familyDerivative u F := by
  have key : (q ▷ U) ▷ _ ≫ (α_ T U _).hom ≫ (T ◁ translate u) =
      (α_ T' U _).hom ≫ (T' ◁ translate u) ≫ (q ▷ U) := by
    rw [associator_naturality_left_assoc, whisker_exchange]
  rw [familyDerivative, familyDerivative, comp_slopeOf, ← reassoc_of% key]

/-- Under the Kock–Lawvere axiom, on a family `snd ≫ f` that does not depend on the parameters, the
derivative of the family is the derivative of `f`. -/
@[simp]
theorem familyDerivative_snd_comp {T : C} (f : U ⟶ R) :
    familyDerivative u (snd T U ≫ f) = snd T U ≫ derivative u f := by
  have key : (α_ T U _).hom ≫ (T ◁ translate u) ≫ snd T U = (snd T U ▷ _) ≫ translate u := by
    rw [whiskerLeft_snd, ← Category.assoc]
    congr 1
    ext <;> simp
  rw [familyDerivative, derivative, comp_slopeOf, reassoc_of% key]

/-- Under the Kock–Lawvere axiom, the derivative of `f` is the derivative of the family `snd ≫ f`
with parameters `𝟙_ C`, read at the parameter `toUnit U`. -/
theorem derivative_eq_lift_comp_familyDerivative (f : U ⟶ R) :
    derivative u f = lift (toUnit U) (𝟙 U) ≫ familyDerivative u (snd (𝟙_ C) U ≫ f) := by
  rw [familyDerivative_snd_comp, lift_snd_assoc, Category.id_comp]

end Derivative

end KockLawvere

end CategoryTheory
