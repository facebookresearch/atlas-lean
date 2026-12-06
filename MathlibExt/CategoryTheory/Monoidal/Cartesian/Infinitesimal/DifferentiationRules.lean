/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Derivative
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Rules of differentiation

Let `R` be a commutative ring object satisfying the Kock–Lawvere axiom, and let `u : U ⟶ R` and
`v : V ⟶ R` be monomorphisms invariant under addition of first-order infinitesimals. The
derivative `KockLawvere.derivative u` of morphisms `U ⟶ R` satisfies the sum, scalar and product
rules, `(f + h)' = f' + h'`, `(r f)' = r f'` for a scalar `r : 𝟙_ C ⟶ R` and
`(f h)' = f' h + f h'`; a constant map has derivative `0`, the inclusion `u` has derivative `1`
(so the identity of `R` has derivative `1`), and for `g : V ⟶ U` the chain rule is
`(g ≫ f)' = (g ≫ f') * (g ≫ u)'`, where `(g ≫ u)'` is the derivative of `V ⟶ U ⟶ R`. The chain
rule rests on `translate_comp_eq_lift_comp_translate`: `g (y + d) = g y + d * (g ≫ u)' y` in `U`.

The same rules hold for families `F : T ⊗ U ⟶ R` with arbitrary parameters `t : T`
(`familyDerivative`), where a scalar `r : T ⟶ R` may depend on the parameters but not on the
differentiated variable (`rules_of_differentiation`).

All of this is proved without inverting `2` or any other integer: the only hypotheses are the
Kock–Lawvere axiom (with its chosen equalizer and the closed structure on `D`) and the invariance
of `U` and `V` under addition of `D`.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.2, Theorem 2.2 (i)–(vi), with the invariance condition
  (2.3). Kock's §I.2 assumes that `2` is invertible; the rules here do not use it.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj MonObj RingObj CommRingObj

namespace CategoryTheory.KockLawvere

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

section Rules

variable {U : C} {u : U ⟶ R} [IsInvariantUnderInfinitesimals u]

/-- Under the Kock–Lawvere axiom, the sum rule: `(f + h)' = f' + h'`. -/
@[simp]
theorem derivative_add (f h : U ⟶ R) :
    derivative u (f + h) = derivative u f + derivative u h := by
  rw [derivative, AddMonObj.comp_add, slopeOf_add, derivative, derivative]

/-- Under the Kock–Lawvere axiom, the derivative of the zero morphism is zero. -/
@[simp]
theorem derivative_zero : derivative u (0 : U ⟶ R) = 0 := by
  rw [derivative, AddMonObj.comp_zero, slopeOf_zero]

/-- Under the Kock–Lawvere axiom, the derivative of `-f` is `-f'`. -/
@[simp]
theorem derivative_neg (f : U ⟶ R) : derivative u (-f) = -derivative u f := by
  rw [derivative, AddGrpObj.comp_neg, slopeOf_neg, derivative]

/-- Under the Kock–Lawvere axiom, the derivative of `f - h` is `f' - h'`. -/
@[simp]
theorem derivative_sub (f h : U ⟶ R) :
    derivative u (f - h) = derivative u f - derivative u h := by
  rw [sub_eq_add_neg, derivative_add, derivative_neg, ← sub_eq_add_neg]

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the product rule:
`(f h)' = f' h + f h'`. -/
theorem derivative_mul [Mono u] (f h : U ⟶ R) :
    derivative u (f * h) = derivative u f * h + f * derivative u h := by
  rw [derivative, MonObj.comp_mul, slopeOf_mul, lift_zero_comp_translate_assoc,
    lift_zero_comp_translate_assoc, ← derivative, ← derivative, add_comm, mul_comm f]

/-- Under the Kock–Lawvere axiom, a constant map `toUnit U ≫ r`, for a scalar `r : 𝟙_ C ⟶ R`, has
derivative zero. -/
@[simp]
theorem derivative_toUnit_comp (r : 𝟙_ C ⟶ R) : derivative u (toUnit U ≫ r) = 0 := by
  rw [derivative, ← Category.assoc, toUnit_unique (translate u ≫ toUnit U)
    (fst U _ ≫ toUnit U), Category.assoc, slopeOf_fst_comp]

/-- Under the Kock–Lawvere axiom, the scalar rule: `(r f)' = r f'` for a scalar `r : 𝟙_ C ⟶ R`,
constant on `U`. -/
@[simp]
theorem derivative_toUnit_comp_mul (r : 𝟙_ C ⟶ R) (f : U ⟶ R) :
    derivative u ((toUnit U ≫ r) * f) = (toUnit U ≫ r) * derivative u f := by
  have key : translate u ≫ toUnit U ≫ r = fst U (firstOrderInfinitesimals R) ≫ (toUnit U ≫ r) := by
    rw [← Category.assoc, toUnit_unique (translate u ≫ toUnit U)
      (fst U (firstOrderInfinitesimals R) ≫ toUnit U), Category.assoc]
  rw [derivative, MonObj.comp_mul, key, slopeOf_fst_comp_mul, derivative]

/-- Under the Kock–Lawvere axiom, the derivative of the one morphism is zero. -/
@[simp]
theorem derivative_one : derivative u (1 : U ⟶ R) = 0 := by
  rw [Hom.one_def, derivative_toUnit_comp]

variable (u) in
/-- Under the Kock–Lawvere axiom, the inclusion `u : U ⟶ R` has derivative `1`: `(x ↦ x)' = 1`. -/
@[simp]
theorem derivative_self : derivative u u = 1 :=
  derivative_eq (by rw [translate_comp, MonObj.comp_one, mul_one])

/-- Under the Kock–Lawvere axiom, the identity of `R` has derivative `1`. -/
theorem derivative_id : derivative (𝟙 R) (𝟙 R) = 1 :=
  derivative_self (𝟙 R)

variable {V : C} {v : V ⟶ R} [IsInvariantUnderInfinitesimals v]

/-- Under the Kock–Lawvere axiom, for monomorphisms `u` and `v` and `g : V ⟶ U`, translating in `V`
and then applying `g` is translating in `U` by the infinitesimal scaled by the derivative of
`g ≫ u`: `g (y + d) = g y + d * (g ≫ u)' y`, an equality of morphisms `V ⊗ D ⟶ U`. -/
theorem translate_comp_eq_lift_comp_translate [Mono u] [Mono v] (g : V ⟶ U) :
    translate v ≫ g = lift (fst V _ ≫ g) ((fst V (firstOrderInfinitesimals R) ≫
      derivative v (g ≫ u)) • snd V (firstOrderInfinitesimals R)) ≫ translate u := by
  apply (cancel_mono u).1
  rw [Category.assoc, translate_comp_eq, Category.assoc, lift_comp_translate_comp,
    Category.assoc, firstOrderInfinitesimals.smul_comp_ι, mul_comm]

/-- Under the Kock–Lawvere axiom, the chain rule for monomorphisms `u` and `v`: for `g : V ⟶ U` and
`f : U ⟶ R`, `(g ≫ f)' = (g ≫ f') * (g ≫ u)'`. -/
theorem derivative_comp [Mono u] [Mono v] (g : V ⟶ U) (f : U ⟶ R) :
    derivative v (g ≫ f) = (g ≫ derivative u f) * derivative v (g ≫ u) := by
  apply derivative_eq
  rw [reassoc_of% (translate_comp_eq_lift_comp_translate (u := u) (v := v) g), translate_comp_eq,
    AddMonObj.comp_add,
    MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, firstOrderInfinitesimals.smul_comp_ι,
    lift_fst_assoc, MonObj.comp_mul]
  simp only [Category.assoc]
  ring

end Rules

section FamilyRules

variable {U : C} {u : U ⟶ R} [IsInvariantUnderInfinitesimals u] {T : C}

/-- Under the Kock–Lawvere axiom, the sum rule for families: `∂(F + G) = ∂F + ∂G`. -/
@[simp]
theorem familyDerivative_add (F G : T ⊗ U ⟶ R) :
    familyDerivative u (F + G) = familyDerivative u F + familyDerivative u G := by
  rw [familyDerivative, AddMonObj.comp_add, AddMonObj.comp_add, slopeOf_add]
  rfl

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the product rule for families:
`∂(F G) = ∂F G + F ∂G`. -/
theorem familyDerivative_mul [Mono u] (F G : T ⊗ U ⟶ R) :
    familyDerivative u (F * G) = familyDerivative u F * G + F * familyDerivative u G := by
  simp only [familyDerivative, MonObj.comp_mul, slopeOf_mul,
    lift_zero_comp_associator_comp_whiskerLeft_translate_assoc]
  ring

/-- Under the Kock–Lawvere axiom, a family `fst ≫ r` that depends only on the parameters, through
`r : T ⟶ R`, has derivative zero. -/
@[simp]
theorem familyDerivative_fst_comp (r : T ⟶ R) : familyDerivative u (fst T U ≫ r) = 0 := by
  rw [familyDerivative, ← Category.assoc, ← Category.assoc,
    show ((α_ T U _).hom ≫ (T ◁ translate u)) ≫ fst T U = fst _ _ ≫ fst T U by simp,
    Category.assoc, slopeOf_fst_comp]

/-- Under the Kock–Lawvere axiom, the scalar rule for families: for a scalar `r : T ⟶ R` that
depends on the parameters but not on the differentiated variable, `∂((fst ≫ r) F) = (fst ≫ r) ∂F`.
-/
@[simp]
theorem familyDerivative_fst_comp_mul (r : T ⟶ R) (F : T ⊗ U ⟶ R) :
    familyDerivative u ((fst T U ≫ r) * F) = (fst T U ≫ r) * familyDerivative u F := by
  have key : (α_ T U (firstOrderInfinitesimals R)).hom ≫ (T ◁ translate u) ≫ fst T U ≫ r =
      fst (T ⊗ U) (firstOrderInfinitesimals R) ≫ (fst T U ≫ r) := by
    simp
  rw [familyDerivative, MonObj.comp_mul, MonObj.comp_mul, key, slopeOf_fst_comp_mul,
    familyDerivative]

/-- Under the Kock–Lawvere axiom, the family `(t, x) ↦ u x` has derivative `1`. -/
theorem familyDerivative_snd_comp_self : familyDerivative u (snd T U ≫ u) = 1 := by
  rw [familyDerivative_snd_comp, derivative_self, MonObj.comp_one]

variable {V : C} {v : V ⟶ R} [IsInvariantUnderInfinitesimals v]

/-- Under the Kock–Lawvere axiom, for monomorphisms `u` and `v` and a family of maps
`g : T ⊗ V ⟶ U`, translating `y` in `V` and then applying `g` is translating in `U` by the
infinitesimal scaled by `∂(g ≫ u)`: `g (t, y + d) = g (t, y) + d * ∂(g ≫ u) (t, y)`, an equality of
morphisms `(T ⊗ V) ⊗ D ⟶ T ⊗ U` over `T`. -/
theorem associator_comp_translate_comp_lift_eq [Mono u] [Mono v] (g : T ⊗ V ⟶ U) :
    (α_ T V _).hom ≫ (T ◁ translate v) ≫ lift (fst T V) g =
      lift (fst _ (firstOrderInfinitesimals R) ≫ lift (fst T V) g)
        ((fst (T ⊗ V) (firstOrderInfinitesimals R) ≫ familyDerivative v (g ≫ u)) •
          snd (T ⊗ V) (firstOrderInfinitesimals R)) ≫ (α_ T U _).hom ≫ (T ◁ translate u) := by
  have h₁ : lift (fst _ (firstOrderInfinitesimals R) ≫ lift (fst T V) g)
      ((fst (T ⊗ V) (firstOrderInfinitesimals R) ≫ familyDerivative v (g ≫ u)) •
        snd (T ⊗ V) (firstOrderInfinitesimals R)) ≫ (α_ T U _).hom ≫ snd T _ =
      lift (fst _ _ ≫ g) ((fst (T ⊗ V) (firstOrderInfinitesimals R) ≫
        familyDerivative v (g ≫ u)) • snd (T ⊗ V) (firstOrderInfinitesimals R)) := by
    ext <;> simp
  ext
  · simp
  · apply (cancel_mono u).1
    simp only [Category.assoc, lift_snd, whiskerLeft_snd]
    rw [associator_comp_translate_comp_eq (u := v) (g ≫ u), reassoc_of% h₁,
      lift_comp_translate_comp, firstOrderInfinitesimals.smul_comp_ι, Category.assoc, mul_comm]

/-- Under the Kock–Lawvere axiom, the chain rule for families, for monomorphisms `u` and `v`: for
`g : T ⊗ V ⟶ U` and `F : T ⊗ U ⟶ R`, `∂(F (t, g (t, y))) = ∂F (t, g (t, y)) * ∂(g ≫ u)`. -/
theorem familyDerivative_lift_comp [Mono u] [Mono v] (g : T ⊗ V ⟶ U) (F : T ⊗ U ⟶ R) :
    familyDerivative v (lift (fst T V) g ≫ F) =
      (lift (fst T V) g ≫ familyDerivative u F) * familyDerivative v (g ≫ u) := by
  apply familyDerivative_eq
  rw [reassoc_of% (associator_comp_translate_comp_lift_eq (u := u) (v := v) g),
    associator_comp_translate_comp_eq,
    AddMonObj.comp_add, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc,
    firstOrderInfinitesimals.smul_comp_ι, lift_fst_assoc, MonObj.comp_mul]
  simp only [Category.assoc]
  ring

end FamilyRules

section Derivations

variable {U : C} (u : U ⟶ R) [Mono u] [IsInvariantUnderInfinitesimals u]

variable (R) in
/-- The ring morphism `(T ⟶ R) →+* (T ⊗ U ⟶ R)`, `r ↦ fst T U ≫ r`, through which functions of the
parameters act on families of functions `T ⊗ U ⟶ R`. -/
@[simps]
def fstCompRingHom (T U : C) : (T ⟶ R) →+* (T ⊗ U ⟶ R) where
  toFun r := fst T U ≫ r
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _
  map_zero' := AddMonObj.comp_zero _
  map_add' := AddMonObj.comp_add _

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the derivation `F ↦ familyDerivative u F`
of the ring `T ⊗ U ⟶ R` over the ring `T ⟶ R` of functions of the parameters, which acts through
`fstCompRingHom R T U`, `r ↦ fst T U ≫ r`. -/
def familyDerivation (T : C) :
    letI := (fstCompRingHom R T U).toAlgebra
    Derivation (T ⟶ R) (T ⊗ U ⟶ R) (T ⊗ U ⟶ R) :=
  letI := (fstCompRingHom R T U).toAlgebra
  Derivation.mk'
    { toFun := familyDerivative u
      map_add' := familyDerivative_add
      map_smul' := fun r F ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
          fstCompRingHom_apply, familyDerivative_fst_comp_mul] }
    fun F G ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, familyDerivative_mul, smul_eq_mul, smul_eq_mul]
      ring

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the derivation `familyDerivation u T`, for
the algebra structure given by `fstCompRingHom R T U`, sends a family `F` to
`familyDerivative u F`. -/
theorem familyDerivation_apply {T : C} (F : T ⊗ U ⟶ R) :
    letI := (fstCompRingHom R T U).toAlgebra
    familyDerivation u T F = familyDerivative u F :=
  rfl

variable (R) in
/-- The ring morphism `(𝟙_ C ⟶ R) →+* (U ⟶ R)`, `r ↦ toUnit U ≫ r`, the constant functions. -/
@[simps]
def toUnitCompRingHom (U : C) : (𝟙_ C ⟶ R) →+* (U ⟶ R) where
  toFun r := toUnit U ≫ r
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _
  map_zero' := AddMonObj.comp_zero _
  map_add' := AddMonObj.comp_add _

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the derivation `f ↦ derivative u f` of the
ring `U ⟶ R` over the ring `𝟙_ C ⟶ R` of scalars, which acts by the constant functions
`toUnitCompRingHom R U`, `r ↦ toUnit U ≫ r`. -/
def derivation :
    letI := (toUnitCompRingHom R U).toAlgebra
    Derivation (𝟙_ C ⟶ R) (U ⟶ R) (U ⟶ R) :=
  letI := (toUnitCompRingHom R U).toAlgebra
  Derivation.mk'
    { toFun := derivative u
      map_add' := derivative_add
      map_smul' := fun r f ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
          toUnitCompRingHom_apply, derivative_toUnit_comp_mul] }
    fun f h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, derivative_mul, smul_eq_mul, smul_eq_mul]
      ring

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the derivation `derivation u`, for the
algebra structure given by `toUnitCompRingHom R U`, sends `f` to `derivative u f`. -/
theorem derivation_apply (f : U ⟶ R) :
    letI := (toUnitCompRingHom R U).toAlgebra
    derivation u f = derivative u f :=
  rfl

end Derivations

section Summary

variable {U V : C} (u : U ⟶ R) (v : V ⟶ R) [Mono u] [Mono v] [IsInvariantUnderInfinitesimals u]
  [IsInvariantUnderInfinitesimals v]

/-- Under the Kock–Lawvere axiom, the rules of differentiation hold. Let `R` be a commutative ring
object in a cartesian monoidal category satisfying the Kock–Lawvere axiom, for its object of
first-order infinitesimals `D` with a closed structure, and let `u : U ⟶ R` and `v : V ⟶ R` be
subobjects (monomorphisms) invariant under addition of `D`. For morphisms `f h : U ⟶ R`, a scalar
`r : 𝟙_ C ⟶ R` (the constant map `toUnit U ≫ r`) and `g : V ⟶ U`, the derivative
`(·)' = derivative u` satisfies `(f + h)' = f' + h'`, `(r f)' = r f'`, `(f h)' = f' h + f h'`, the
chain rule `(g ≫ f)' = (g ≫ f') * (g ≫ u)'` (with `(g ≫ u)'` the derivative of `V ⟶ U ⟶ R`),
`u' = 1`, the identity of `R` has derivative `1`, and `(toUnit U ≫ r)' = 0`. The same rules hold
uniformly after adjoining a parameter object `T`: for families `F G : T ⊗ U ⟶ R` with derivative
`familyDerivative u` in the variable of `U`, a scalar `r : T ⟶ R` depending on the parameters but
not on the variable (the family `fst T U ≫ r`), and a family of maps `g : T ⊗ V ⟶ U`. These are
equalities of morphisms on `U`, respectively `T ⊗ U` and `T ⊗ V`. No invertibility of `2` is
assumed, unlike in Kock's §I.2. -/
theorem rules_of_differentiation (T : C) :
    (∀ f h : U ⟶ R, derivative u (f + h) = derivative u f + derivative u h) ∧
    (∀ (r : 𝟙_ C ⟶ R) (f : U ⟶ R),
      derivative u ((toUnit U ≫ r) * f) = (toUnit U ≫ r) * derivative u f) ∧
    (∀ f h : U ⟶ R, derivative u (f * h) = derivative u f * h + f * derivative u h) ∧
    (∀ (g : V ⟶ U) (f : U ⟶ R),
      derivative v (g ≫ f) = (g ≫ derivative u f) * derivative v (g ≫ u)) ∧
    derivative u u = 1 ∧ derivative (𝟙 R) (𝟙 R) = 1 ∧
    (∀ r : 𝟙_ C ⟶ R, derivative u (toUnit U ≫ r) = 0) ∧
    (∀ F G : T ⊗ U ⟶ R,
      familyDerivative u (F + G) = familyDerivative u F + familyDerivative u G) ∧
    (∀ (r : T ⟶ R) (F : T ⊗ U ⟶ R),
      familyDerivative u ((fst T U ≫ r) * F) = (fst T U ≫ r) * familyDerivative u F) ∧
    (∀ F G : T ⊗ U ⟶ R,
      familyDerivative u (F * G) = familyDerivative u F * G + F * familyDerivative u G) ∧
    (∀ (g : T ⊗ V ⟶ U) (F : T ⊗ U ⟶ R),
      familyDerivative v (lift (fst T V) g ≫ F) =
        (lift (fst T V) g ≫ familyDerivative u F) * familyDerivative v (g ≫ u)) ∧
    familyDerivative u (snd T U ≫ u) = 1 ∧
    (∀ r : T ⟶ R, familyDerivative u (fst T U ≫ r) = 0) :=
  ⟨derivative_add, derivative_toUnit_comp_mul, derivative_mul, derivative_comp,
    derivative_self u, derivative_id, derivative_toUnit_comp, familyDerivative_add,
    familyDerivative_fst_comp_mul,
    familyDerivative_mul, familyDerivative_lift_comp, familyDerivative_snd_comp_self,
    familyDerivative_fst_comp⟩

end Summary

end CategoryTheory.KockLawvere
