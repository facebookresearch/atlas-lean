/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Lie
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Algebra.Polynomial.Derivation

/-!
Consumers for the Lie–Rinehart algebra of internal derivations. The first section works in a
cartesian closed category with finite limits, the setting of the planned page, and checks each of
its clauses and the comparison with Mathlib's `LieRinehartAlgebra.anchor`. The second, over
commutative ring objects `R` and `A`, assumes only the closed objects and equalizers that the
construction uses and checks the anchor map of an arbitrary internal Lie–Rinehart algebra and its
comparison with Mathlib's anchor. The type examples classify the derivations `d/dX` and
`X • d/dX` of `ℚ[X]`: the classification sends Mathlib's commutator to the internal bracket, and the
two derivations do not commute.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ModuleObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace DerivationLieTest

attribute [local instance] ModuleObj.regular

section CartesianClosed

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasFiniteLimits C] {R A : C} [CommRingObj R] [CommRingObj A]
  (i : R ⟶ A) [IsRingHom i]

/-- In a cartesian closed category with finite limits, the internal `R`-derivations of `A` with the
commutator bracket, the pointwise `A`-module structure and the evaluation anchor form an internal
Lie–Rinehart algebra over `i`. -/
example : IsLieRinehartAlgebra i (derivations i A) (derivationsBracket i) (derivationsAnchor i) :=
  derivations_isLieRinehartAlgebra i

variable {i} {T : C} (d₁ d₂ d₃ : T ⟶ derivations i A) (c x : T ⟶ A) (r : T ⟶ R)

/-- The commutator of the underlying linear maps satisfies the Leibniz rule. -/
example : IsLeibnizEvaluation A
    (linearHomEvaluation (algebraModule i) (algebraModule i) (derivationsCommutator i)) :=
  derivationsCommutator_isLeibnizEvaluation

/-- The bracket is the factorization of the commutator of the underlying linear maps. -/
example : derivationsBracket i ≫ derivationsι i A = derivationsCommutator i :=
  derivationsBracket_ι

example (q : T ⟶ derivations i A ⊗ derivations i A) :
    evaluationPoints (algebraModule i) (algebraModule i) x (q ≫ derivationsCommutator i) =
      derivationValue (derivationValue x (q ≫ snd _ _)) (q ≫ fst _ _) -
        derivationValue (derivationValue x (q ≫ fst _ _)) (q ≫ snd _ _) :=
  evaluationPoints_derivationsCommutator q x

/-- The bracket formula at an arbitrary parameter object `T`. -/
example : derivationValue x (lift d₁ d₂ ≫ derivationsBracket i) =
    derivationValue (derivationValue x d₂) d₁ - derivationValue (derivationValue x d₁) d₂ :=
  derivationValue_derivationsBracket d₁ d₂ x

/-- The bracket formula after substituting parameters along `p : W ⟶ T`. -/
example {W : C} (p : W ⟶ T) (y : W ⟶ A) :
    derivationValue y (p ≫ lift d₁ d₂ ≫ derivationsBracket i) =
      derivationValue (derivationValue y (p ≫ d₂)) (p ≫ d₁) -
        derivationValue (derivationValue y (p ≫ d₁)) (p ≫ d₂) := by
  rw [comp_lift_assoc, derivationValue_derivationsBracket]

/-- Antisymmetry `⁅δ₁, δ₂⁆ + ⁅δ₂, δ₁⁆ = 0`. -/
example : lift d₁ d₂ ≫ derivationsBracket i + lift d₂ d₁ ≫ derivationsBracket i = 0 := by
  rw [(derivations_isLieRinehartAlgebra i).lie_skew d₁ d₂, add_neg_cancel]

/-- The cyclic Jacobi identity. -/
example :
    lift d₁ (lift d₂ d₃ ≫ derivationsBracket i) ≫ derivationsBracket i +
        lift d₂ (lift d₃ d₁ ≫ derivationsBracket i) ≫ derivationsBracket i +
      lift d₃ (lift d₁ d₂ ≫ derivationsBracket i) ≫ derivationsBracket i = 0 :=
  (derivations_isLieRinehartAlgebra i).jacobi d₁ d₂ d₃

/-- The bracket is `R`-bilinear. -/
example : lift d₁ ((r ≫ i) • d₂) ≫ derivationsBracket i =
    (r ≫ i) • (lift d₁ d₂ ≫ derivationsBracket i) :=
  (derivations_isLieRinehartAlgebra i).lie_algebraMap_smul d₁ d₂ r

example : lift ((r ≫ i) • d₁) d₂ ≫ derivationsBracket i =
    (r ≫ i) • (lift d₁ d₂ ≫ derivationsBracket i) :=
  (derivations_isLieRinehartAlgebra i).algebraMap_smul_lie d₁ d₂ r

/-- The pointwise action `(c • δ) x = c * δ x`. -/
example : derivationValue x (c • d₁) = c * derivationValue x d₁ := by
  rw [derivationValue_derivation_smul, ModuleObj.regular_smul_eq_mul]

/-- Evaluation is `R`-bilinear. -/
example : lift d₁ ((r ≫ i) * x) ≫ derivationsAnchor i =
    (r ≫ i) * (lift d₁ x ≫ derivationsAnchor i) :=
  (derivations_isLieRinehartAlgebra i).anchor_algebraMap_mul d₁ r x

example : lift ((r ≫ i) • d₁) x ≫ derivationsAnchor i =
    (r ≫ i) * (lift d₁ x ≫ derivationsAnchor i) :=
  (derivations_isLieRinehartAlgebra i).anchor_smul_left (r ≫ i) x d₁

example : lift d₁ x ≫ derivationsAnchor i = derivationValue x d₁ :=
  lift_derivationsAnchor d₁ x

/-- The anchored Leibniz rule `⁅δ₁, c • δ₂⁆ = c • ⁅δ₁, δ₂⁆ + δ₁(c) • δ₂`. -/
example : lift d₁ (c • d₂) ≫ derivationsBracket i =
    c • (lift d₁ d₂ ≫ derivationsBracket i) + derivationValue c d₁ • d₂ := by
  rw [(derivations_isLieRinehartAlgebra i).lie_smul, lift_derivationsAnchor]

/-- At every stage `T`, the generalized derivations form a Mathlib Lie–Rinehart algebra over the
generalized scalars. -/
example : LieRinehartAlgebra (T ⟶ R) ((derivations_isLieRinehartAlgebra i).Functions T)
    ((derivations_isLieRinehartAlgebra i).Sections T) :=
  inferInstance

/-- Mathlib's anchor of the stage-wise Lie–Rinehart algebra evaluates generalized derivations. -/
example (d : (derivations_isLieRinehartAlgebra i).Sections T)
    (a : (derivations_isLieRinehartAlgebra i).Functions T) :
    LieRinehartAlgebra.anchor (T ⟶ R) ((derivations_isLieRinehartAlgebra i).Functions T)
        ((derivations_isLieRinehartAlgebra i).Sections T) d a =
      derivationValue (show T ⟶ A from a) (show T ⟶ derivations i A from d) := by
  rw [LieRinehartAlgebra.anchor_apply]
  exact lift_derivationsAnchor _ _

/-- The forgetful map from generalized derivations at stage `T` to Mathlib's derivations of
`T ⟶ A` sends the internal bracket to Mathlib's commutator bracket `Derivation.instLieRing`. -/
example (d d' : (derivations_isLieRinehartAlgebra i).Sections T)
    (a : (derivations_isLieRinehartAlgebra i).Functions T) :
    LieRinehartAlgebra.anchor (T ⟶ R) ((derivations_isLieRinehartAlgebra i).Functions T)
        ((derivations_isLieRinehartAlgebra i).Sections T) ⁅d, d'⁆ a =
      LieRinehartAlgebra.anchor (T ⟶ R) _ _ d (LieRinehartAlgebra.anchor (T ⟶ R) _ _ d' a) -
        LieRinehartAlgebra.anchor (T ⟶ R) _ _ d' (LieRinehartAlgebra.anchor (T ⟶ R) _ _ d a) := by
  rw [LieHom.map_lie, Derivation.commutator_apply]

/-- The internal anchor map of the derivations is the identity. -/
example : (derivations_isLieRinehartAlgebra i).anchorDerivations = 𝟙 (derivations i A) :=
  IsLieRinehartAlgebra.anchorDerivations_derivations i

end CartesianClosed

section AnchorMap

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] (i : R ⟶ A) [IsRingHom i]
  [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i A))
    (lawRhs (algebraModule i) (restrictedModule i A))]
  [HasEqualizer (leibnizLhs i A) (leibnizRhs i A)]
  {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L} {anchor : L ⊗ A ⟶ A}

/-- Without Cartesian closed structure, the derivations still form an internal Lie–Rinehart
algebra; only the closed objects and the two equalizers are used. -/
example : IsLieRinehartAlgebra i (derivations i A) (derivationsBracket i) (derivationsAnchor i) :=
  derivations_isLieRinehartAlgebra i

variable {i} (hA : IsLieRinehartAlgebra i L bracket anchor)

/-- The anchor map `L ⟶ derivations i A` evaluates to the anchor. -/
example {T : C} (x : T ⟶ L) (a : T ⟶ A) :
    derivationValue a (x ≫ hA.anchorDerivations) = lift x a ≫ anchor :=
  hA.derivationValue_anchorDerivations x a

example : IsModuleObjHom A hA.anchorDerivations := hA.isModuleObjHom_anchorDerivations

/-- The anchor map preserves brackets. -/
example : bracket ≫ hA.anchorDerivations =
    (hA.anchorDerivations ⊗ₘ hA.anchorDerivations) ≫ derivationsBracket i :=
  hA.bracket_anchorDerivations

example : (hA.anchorDerivations ▷ A) ≫ derivationsAnchor i = anchor :=
  hA.whiskerRight_anchorDerivations_derivationsAnchor

/-- On generalized elements, the anchor map sends brackets to brackets of derivations. -/
example {T : C} (x y : T ⟶ L) :
    lift x y ≫ bracket ≫ hA.anchorDerivations =
      lift (x ≫ hA.anchorDerivations) (y ≫ hA.anchorDerivations) ≫ derivationsBracket i := by
  rw [hA.bracket_anchorDerivations, lift_map_assoc]

/-- At every stage, Mathlib's anchor of the stage-wise Lie–Rinehart algebra is the anchor map. -/
example {T : C} (x : hA.Sections T) (a : hA.Functions T) :
    LieRinehartAlgebra.anchor (T ⟶ R) (hA.Functions T) (hA.Sections T) x a =
      derivationValue (show T ⟶ A from a) ((show T ⟶ L from x) ≫ hA.anchorDerivations) :=
  hA.lieRinehartAlgebra_anchor_apply x a

/-- The abelian Lie–Rinehart algebra has the zero anchor map. -/
example (L : C) [ModuleObj A L] :
    (IsLieRinehartAlgebra.zero i L).anchorDerivations = (0 : L ⟶ derivations i A) := by
  apply derivations_ext
  intro T q a
  rw [IsLieRinehartAlgebra.derivationValue_anchorDerivations, AddMonObj.comp_zero,
    AddMonObj.comp_zero, derivationValue_derivation_zero]

end AnchorMap

noncomputable section Types

@[instance_reducible]
private def typeCommRingObj (S : Type) [CommRing S] : CommRingObj (C := Type) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := by ext p; exact _root_.mul_comm p.2 p.1

local instance (S : Type) [CommRing S] : CommRingObj (C := Type) S := typeCommRingObj S

open Polynomial

private lemma typeHom_ext {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

/-- The structure map `ℚ ⟶ ℚ[X]` as a morphism of internal rings in `Type`. -/
private def iQ : (ℚ : Type) ⟶ ℚ[X] := ↾(algebraMap ℚ ℚ[X])

private instance : IsRingHom iQ where
  zero_hom := by
    apply typeHom_ext
    intro u
    change algebraMap ℚ ℚ[X] 0 = 0
    exact map_zero _
  add_hom := by
    apply typeHom_ext
    intro p
    change algebraMap ℚ ℚ[X] (p.1 + p.2) = algebraMap ℚ ℚ[X] p.1 + algebraMap ℚ ℚ[X] p.2
    exact map_add _ _ _
  one_hom := by
    apply typeHom_ext
    intro u
    change algebraMap ℚ ℚ[X] 1 = 1
    exact map_one _
  mul_hom := by
    apply typeHom_ext
    intro p
    change algebraMap ℚ ℚ[X] (p.1 * p.2) = algebraMap ℚ ℚ[X] p.1 * algebraMap ℚ ℚ[X] p.2
    exact map_mul _ _ _

/-- The evaluation `(f, ⋆) ↦ D f` of a Mathlib derivation of `ℚ[X]`. -/
private def evalOf (D : Derivation ℚ ℚ[X] ℚ[X]) : ℚ[X] ⊗ PUnit ⟶ ℚ[X] :=
  ↾fun p : ℚ[X] × PUnit ↦ D p.1

private lemma evalOf_linear (D : Derivation ℚ ℚ[X] ℚ[X]) :
    IsLinearEvaluation (algebraModule iQ) (restrictedModule iQ ℚ[X]) (evalOf D) where
  map_add x y a := by
    apply typeHom_ext
    intro t
    change D (x t + y t) = D (x t) + D (y t)
    exact map_add D _ _
  map_smul r x a := by
    apply typeHom_ext
    intro t
    change D (algebraMap ℚ ℚ[X] (r t) * x t) = algebraMap ℚ ℚ[X] (r t) * D (x t)
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private lemma evalOf_leibniz (D : Derivation ℚ ℚ[X] ℚ[X]) :
    IsLeibnizEvaluation ℚ[X] (evalOf D) where
  map_mul x y a := by
    apply typeHom_ext
    intro t
    change D (x t * y t) = x t * D (y t) + y t * D (x t)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The global internal derivation of `ℚ[X]` classifying a Mathlib derivation. -/
private def toInternal (D : Derivation ℚ ℚ[X] ℚ[X]) : PUnit ⟶ derivations iQ ℚ[X] :=
  classifyDerivation (evalOf D) (evalOf_linear D) (evalOf_leibniz D)

private lemma toInternal_value (D : Derivation ℚ ℚ[X] ℚ[X]) {T : Type} (q : T ⟶ PUnit)
    (x : T ⟶ ℚ[X]) (t : T) :
    derivationValue x (q ≫ toInternal D) t = D (x t) := by
  rw [toInternal, derivationValue_classifyDerivation]
  rfl

/-- The classification of Mathlib derivations sends Mathlib's commutator bracket to the internal
bracket of global derivations. -/
private lemma toInternal_lie (D₁ D₂ : Derivation ℚ ℚ[X] ℚ[X]) :
    lift (toInternal D₁) (toInternal D₂) ≫ derivationsBracket iQ = toInternal ⁅D₁, D₂⁆ := by
  apply derivations_ext
  intro T q x
  apply typeHom_ext
  intro t
  rw [comp_lift_assoc, derivationValue_derivationsBracket, toInternal_value,
    Derivation.commutator_apply]
  change derivationValue (derivationValue x (q ≫ toInternal D₂)) (q ≫ toInternal D₁) t +
      -(derivationValue (derivationValue x (q ≫ toInternal D₁)) (q ≫ toInternal D₂) t) = _
  rw [toInternal_value, toInternal_value, toInternal_value, toInternal_value, ← sub_eq_add_neg]

private lemma toInternal_value' (D : Derivation ℚ ℚ[X] ℚ[X]) (x : PUnit ⟶ ℚ[X]) (t : PUnit) :
    derivationValue x (toInternal D) t = D (x t) := by
  simpa only [Category.id_comp] using toInternal_value D (𝟙 _) x t

/-- The derivation `d/dX` of `ℚ[X]`. -/
private abbrev ddX : Derivation ℚ ℚ[X] ℚ[X] := derivative'

/-- The derivation `X • d/dX` of `ℚ[X]`. -/
private abbrev xddX : Derivation ℚ ℚ[X] ℚ[X] := (Polynomial.X : ℚ[X]) • derivative'

/-- The constant generalized element `X : PUnit ⟶ ℚ[X]`. -/
private def constX : PUnit ⟶ ℚ[X] := ↾fun _ ↦ Polynomial.X

private lemma one_ne_neg_one_polynomial : (1 : ℚ[X]) ≠ -1 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  norm_num at h0

/-- The two derivations are distinct: they differ at `X`. -/
example : toInternal ddX ≠ toInternal xddX := by
  intro h
  have hv := congrArg (fun d ↦ derivationValue constX d PUnit.unit) h
  simp only [toInternal_value'] at hv
  change derivative (Polynomial.X : ℚ[X]) = Polynomial.X * derivative Polynomial.X at hv
  rw [derivative_X, mul_one] at hv
  have h1 := congrArg (Polynomial.eval 0) hv
  norm_num at h1

/-- The internal bracket of `d/dX` and `X • d/dX` has value `1` at `X`. -/
example :
    derivationValue constX (lift (toInternal ddX) (toInternal xddX) ≫ derivationsBracket iQ)
      PUnit.unit = 1 := by
  rw [toInternal_lie, toInternal_value', Derivation.commutator_apply]
  change derivative (Polynomial.X * derivative (constX PUnit.unit)) -
    Polynomial.X * derivative (derivative (constX PUnit.unit)) = 1
  change derivative (Polynomial.X * derivative (Polynomial.X : ℚ[X])) -
    Polynomial.X * derivative (derivative (Polynomial.X : ℚ[X])) = 1
  simp [derivative_X]

/-- In the reverse order the internal bracket has value `-1` at `X`. -/
example :
    derivationValue constX (lift (toInternal xddX) (toInternal ddX) ≫ derivationsBracket iQ)
      PUnit.unit = -1 := by
  rw [toInternal_lie, toInternal_value', Derivation.commutator_apply]
  change Polynomial.X * derivative (derivative (Polynomial.X : ℚ[X])) -
    derivative (Polynomial.X * derivative (Polynomial.X : ℚ[X])) = -1
  simp [derivative_X]

/-- `d/dX` and `X • d/dX` do not commute for the internal bracket. -/
example :
    lift (toInternal ddX) (toInternal xddX) ≫ derivationsBracket iQ ≠
      lift (toInternal xddX) (toInternal ddX) ≫ derivationsBracket iQ := by
  intro h
  have hv := congrArg (fun d ↦ derivationValue constX d PUnit.unit) h
  simp only [toInternal_lie, toInternal_value', Derivation.commutator_apply] at hv
  change derivative (Polynomial.X * derivative (Polynomial.X : ℚ[X])) -
      Polynomial.X * derivative (derivative (Polynomial.X : ℚ[X])) =
    Polynomial.X * derivative (derivative (Polynomial.X : ℚ[X])) -
      derivative (Polynomial.X * derivative (Polynomial.X : ℚ[X])) at hv
  simp only [derivative_X, mul_one, derivative_one, mul_zero, sub_zero, zero_sub] at hv
  exact one_ne_neg_one_polynomial hv

end Types

end DerivationLieTest
