/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.InfinitesimalModalities
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for reduction, infinitesimal shape and infinitesimal flat

The abstract examples keep independent object and morphism universes. The chains `Fin 4` and
`Fin 3` carry the Galois quadruple `L = ![0, 1, 3] ⊣ U = ![0, 1, 1, 2] ⊣ I = ![0, 2, 3] ⊣
V = ![0, 0, 1, 2]`, whose infinitesimal shape `![0, 2, 2, 3]` moves `1` to `2`, whose reduction
`![0, 1, 1, 3]` moves `2` to `1`, and whose infinitesimal flat `![0, 0, 2, 3]` moves `1` to `0`.
Reduction after infinitesimal shape agrees with reduction, but differs from infinitesimal shape at
`1`. In the one-object category of `Multiplicative ℤ`, three adjunctions between identity functors
with unit the generator `z` form a quadruple whose absorption isomorphisms have components `z`.
These are ordinary category diagnostics, with no topos or geometric model.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Functor

namespace MathlibExtTest.InfinitesimalModalities

section IndependentUniverses

universe vC vR uC uR

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {L I : R ⥤ C} {U V : C ⥤ R} (q : Adjunction.Quadruple L U I V)

example : q.infinitesimalReduction.toFunctor ⊣ q.infinitesimalShape.toFunctor :=
  q.reductionShapeAdjunction

example : q.infinitesimalShape.toFunctor ⊣ q.infinitesimalFlat.toFunctor :=
  q.shapeFlatAdjunction

example : q.infinitesimalModalTriple.adj₁ = q.reductionShapeAdjunction ∧
    q.infinitesimalModalTriple.adj₂ = q.shapeFlatAdjunction :=
  ⟨rfl, rfl⟩

-- The four adjointness instances by name.
example : q.infinitesimalReduction.toFunctor.IsLeftAdjoint ∧
    q.infinitesimalShape.toFunctor.IsLeftAdjoint ∧ q.infinitesimalShape.toFunctor.IsRightAdjoint ∧
      q.infinitesimalFlat.toFunctor.IsRightAdjoint :=
  ⟨q.infinitesimalReductionIsLeftAdjoint, q.infinitesimalShapeIsLeftAdjoint,
    q.infinitesimalShapeIsRightAdjoint, q.infinitesimalFlatIsRightAdjoint⟩

-- Reduction preserves colimits and infinitesimal flat preserves limits, as adjoints.
example : PreservesColimitsOfShape WalkingSpan q.infinitesimalReduction.toFunctor :=
  inferInstance

example : PreservesLimitsOfShape WalkingCospan q.infinitesimalFlat.toFunctor := inferInstance

example : PreservesLimitsOfShape WalkingCospan q.infinitesimalShape.toFunctor ∧
    PreservesColimitsOfShape WalkingSpan q.infinitesimalShape.toFunctor :=
  ⟨inferInstance, inferInstance⟩

example [PreservesFiniteProducts L] :
    PreservesFiniteProducts q.infinitesimalReduction.toFunctor :=
  q.infinitesimalReductionPreservesFiniteProducts

variable [I.Full] [I.Faithful]

-- Full faithfulness of `L` follows from that of `I` by Mathlib's triple equivalence.
example : L.FullyFaithful :=
  q.leftTriple.fullyFaithfulEquiv.symm (Functor.FullyFaithful.ofFullyFaithful I)

example : IsIso q.infinitesimalReduction.δ ∧ IsIso q.infinitesimalShape.μ ∧
    IsIso q.infinitesimalFlat.δ :=
  ⟨q.infinitesimalReductionComultiplicationIsIso, q.infinitesimalShapeMultiplicationIsIso,
    q.infinitesimalFlatComultiplicationIsIso⟩

example : q.infinitesimalModality.functor = U ⋙ I ∧
    q.infinitesimalModality.unit = q.adj₂.unit :=
  ⟨q.infinitesimalModality_functor, q.infinitesimalModality_unit⟩

example : PreservesFiniteLimits q.infinitesimalModality.functor := inferInstance

-- Modal induction: maps into an object on which the unit is invertible extend along the unit.
example {X Y : C} [IsIso (q.infinitesimalModality.unit.app Y)] (f : X ⟶ Y) :
    q.adj₂.unit.app X ≫ q.infinitesimalModality.factor f = f :=
  q.infinitesimalModality.unit_factor f

example (X : C) :
    q.infinitesimalShapeReductionAbsorptionIso.hom.app X = I.map (U.map (q.adj₁.counit.app X)) ∧
      q.infinitesimalShapeReductionAbsorptionIso.inv.app X =
        I.map (q.adj₁.unit.app (U.obj X)) :=
  have hL := q.leftTriple.fullyFaithfulEquiv.symm (Functor.FullyFaithful.ofFullyFaithful I)
  have : L.Full := hL.full
  have : L.Faithful := hL.faithful
  ⟨q.leftTriple.outerCoreflectionReflectionIso_hom_app X,
    q.leftTriple.outerCoreflectionReflectionIso_inv_app X⟩

example (X : C) :
    q.infinitesimalReductionShapeAbsorptionIso.hom.app X =
        L.map (q.adj₂.counit.app (U.obj X)) ∧
      q.infinitesimalReductionShapeAbsorptionIso.inv.app X = L.map (U.map (q.adj₂.unit.app X)) :=
  ⟨q.leftTriple.outerReflectionCoreflectionIso_hom_app X,
    q.leftTriple.outerReflectionCoreflectionIso_inv_app X⟩

example (X : C) :
    q.infinitesimalShapeFlatAbsorptionIso.hom.app X = I.map (q.adj₂.counit.app (V.obj X)) ∧
      q.infinitesimalShapeFlatAbsorptionIso.inv.app X = q.adj₂.unit.app (I.obj (V.obj X)) :=
  ⟨q.rightTriple.coreflectionReflectionIso_hom_app X,
    q.rightTriple.coreflectionReflectionIso_inv_app X⟩

example (X : C) :
    q.infinitesimalFlatShapeAbsorptionIso.hom.app X = q.adj₃.counit.app (I.obj (U.obj X)) ∧
      q.infinitesimalFlatShapeAbsorptionIso.inv.app X = I.map (q.adj₃.unit.app (U.obj X)) :=
  ⟨q.rightTriple.reflectionCoreflectionIso_hom_app X,
    q.rightTriple.reflectionCoreflectionIso_inv_app X⟩

example (X : C) : IsIso (q.adj₂.unit.app X) ↔ IsIso (q.adj₃.counit.app X) :=
  q.rightTriple.isIso_adj₁_unit_app_iff_isIso_adj₂_counit_app X

end IndependentUniverses

namespace Chains

def leftFn : Fin 3 → Fin 4 := ![0, 1, 3]
def restrictFn : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def rightFn : Fin 3 → Fin 4 := ![0, 2, 3]
def exceptionalFn : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def beforeLeftFn : Fin 4 → Fin 3 := ![0, 1, 2, 2]
def afterExceptionalFn : Fin 3 → Fin 4 := ![1, 2, 3]

theorem left_restrict : GaloisConnection leftFn restrictFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem restrict_right : GaloisConnection restrictFn rightFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem right_exceptional : GaloisConnection rightFn exceptionalFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem before_left : GaloisConnection beforeLeftFn leftFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem exceptional_after : GaloisConnection exceptionalFn afterExceptionalFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

def rightEmbedding : Fin 3 ↪o Fin 4 where
  toFun := rightFn
  inj' x y h := by
    fin_cases x <;> fin_cases y <;> simp_all [rightFn]
  map_rel_iff' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide

abbrev left : Fin 3 ⥤ Fin 4 := left_restrict.monotone_l.functor
abbrev restriction : Fin 4 ⥤ Fin 3 := restrict_right.monotone_l.functor
abbrev right : Fin 3 ⥤ Fin 4 := rightEmbedding.monotone.functor
abbrev exceptional : Fin 4 ⥤ Fin 3 := right_exceptional.monotone_u.functor
abbrev afterExceptional : Fin 3 ⥤ Fin 4 := exceptional_after.monotone_u.functor

def quadruple : Adjunction.Quadruple left restriction right exceptional where
  adj₁ := left_restrict.adjunction
  adj₂ := restrict_right.adjunction
  adj₃ := right_exceptional.adjunction

instance leftRightAdjoint : left.IsRightAdjoint := before_left.adjunction.isRightAdjoint
instance restrictionRightAdjoint : restriction.IsRightAdjoint :=
  left_restrict.adjunction.isRightAdjoint

-- The three endofunctors move the middle objects.
example : quadruple.infinitesimalShape.toFunctor.obj (1 : Fin 4) = 2 := rfl
example : quadruple.infinitesimalShape.toFunctor.obj (1 : Fin 4) ≠ 1 := by decide
example : quadruple.infinitesimalReduction.toFunctor.obj (2 : Fin 4) = 1 := rfl
example : quadruple.infinitesimalFlat.toFunctor.obj (1 : Fin 4) = 0 := rfl

example : IsIso quadruple.infinitesimalShape.μ := inferInstance
example : IsIso quadruple.infinitesimalReduction.δ := inferInstance
example : IsIso quadruple.infinitesimalFlat.δ := inferInstance
example : quadruple.infinitesimalModality.functor.obj (1 : Fin 4) = 2 := rfl
example : PreservesFiniteLimits quadruple.infinitesimalModality.functor := inferInstance
example : PreservesFiniteProducts quadruple.infinitesimalReduction.toFunctor :=
  quadruple.infinitesimalReductionPreservesFiniteProducts

-- A nonidentity source arrow is collapsed by the infinitesimal shape.
example : quadruple.infinitesimalShape.map (homOfLE (show (1 : Fin 4) ≤ 2 by decide)) =
    𝟙 (2 : Fin 4) := Subsingleton.elim _ _

example (f : quadruple.infinitesimalReduction.toFunctor.obj (2 : Fin 4) ⟶ (3 : Fin 4)) :
    (quadruple.reductionShapeAdjunction.homEquiv 2 3).symm
        (quadruple.reductionShapeAdjunction.homEquiv 2 3 f) = f :=
  Equiv.symm_apply_apply _ _

-- Absorption: infinitesimal shape after reduction is infinitesimal shape, reduction after
-- infinitesimal shape is reduction, but reduction after infinitesimal shape is not infinitesimal
-- shape at `1`.
example (x : Fin 4) : ((restriction ⋙ left) ⋙ (restriction ⋙ right)).obj x =
    (restriction ⋙ right).obj x := by
  fin_cases x <;> rfl

example : (restriction ⋙ left).obj ((restriction ⋙ right).obj (1 : Fin 4)) = 1 := rfl
example : (restriction ⋙ left).obj ((restriction ⋙ right).obj (1 : Fin 4)) ≠
    (restriction ⋙ right).obj 1 := by decide

example : ((restriction ⋙ left) ⋙ (restriction ⋙ right)).obj (2 : Fin 4) =
    (restriction ⋙ right).obj 2 :=
  le_antisymm (leOfHom (quadruple.infinitesimalShapeReductionAbsorptionIso.hom.app 2))
    (leOfHom (quadruple.infinitesimalShapeReductionAbsorptionIso.inv.app 2))

example : ((restriction ⋙ right) ⋙ (exceptional ⋙ right)).obj (1 : Fin 4) =
    (restriction ⋙ right).obj 1 :=
  le_antisymm (leOfHom (quadruple.infinitesimalFlatShapeAbsorptionIso.hom.app 1))
    (leOfHom (quadruple.infinitesimalFlatShapeAbsorptionIso.inv.app 1))

-- The unit of `U ⊣ I` and the counit of `I ⊣ V` are invertible at `2` and not at `1`.
example : IsIso (quadruple.adj₃.counit.app (2 : Fin 4)) :=
  (quadruple.rightTriple.isIso_adj₁_unit_app_iff_isIso_adj₂_counit_app 2).1
    ⟨⟨homOfLE (by decide), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

example : ¬ IsIso (quadruple.adj₂.unit.app (1 : Fin 4)) := fun h ↦
  absurd (leOfHom (inv (quadruple.adj₂.unit.app (1 : Fin 4)))) (by decide)

end Chains

namespace Twisted

abbrev G := Multiplicative ℤ
abbrev C := SingleObj G
abbrev object : C := SingleObj.star G

def z : G := Multiplicative.ofAdd 1

/-- The inverse `z⁻¹` of the generator. -/
def zinv : G := z⁻¹

def zIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (z : X ⟶ X)
        inv := (Inv.inv (α := G) z : X ⟶ X)
        hom_inv_id := by change (z : G)⁻¹ * z = (1 : G); simp
        inv_hom_id := by change (z : G) * z⁻¹ = (1 : G); simp })
    (by
      intro X Y f
      change (z : G) * (show G from f) = (show G from f) * (z : G)
      exact mul_comm _ _)

/-- The adjunction `𝟭 C ⊣ 𝟭 C` with unit `z`. -/
def twistedAdjunction : 𝟭 C ⊣ 𝟭 C :=
  Adjunction.id.ofNatIsoLeft zIso

theorem twisted_unit : twistedAdjunction.unit.app object = (z : object ⟶ object) := by
  change z * 1 = z
  exact mul_one _

/-- The quadruple of identity functors whose three adjunctions have unit `z`. -/
def quadruple : Adjunction.Quadruple (𝟭 C) (𝟭 C) (𝟭 C) (𝟭 C) :=
  ⟨twistedAdjunction, twistedAdjunction, twistedAdjunction⟩

theorem twisted_counit : twistedAdjunction.counit.app object = (zinv : object ⟶ object) := by
  change 1 * zinv = zinv
  exact one_mul _

-- The inverse absorption components are the units, hence `z`, not identities.
example : quadruple.infinitesimalReductionShapeAbsorptionIso.inv.app object = z := by
  rw [Adjunction.Triple.outerReflectionCoreflectionIso_inv_app]
  exact twisted_unit

example : quadruple.infinitesimalShapeReductionAbsorptionIso.inv.app object = z := by
  rw [Adjunction.Triple.outerCoreflectionReflectionIso_inv_app]
  exact twisted_unit

example : quadruple.infinitesimalShapeFlatAbsorptionIso.inv.app object = z := by
  rw [Adjunction.Triple.coreflectionReflectionIso_inv_app]
  exact twisted_unit

example : quadruple.infinitesimalFlatShapeAbsorptionIso.inv.app object = z := by
  rw [Adjunction.Triple.reflectionCoreflectionIso_inv_app]
  exact twisted_unit

-- The forward components are the counits, hence `z⁻¹`.
example : quadruple.infinitesimalFlatShapeAbsorptionIso.hom.app object =
    (zinv : object ⟶ object) := by
  rw [Adjunction.Triple.reflectionCoreflectionIso_hom_app]
  exact twisted_counit

example : quadruple.infinitesimalShapeFlatAbsorptionIso.hom.app object =
    (zinv : object ⟶ object) := by
  rw [Adjunction.Triple.coreflectionReflectionIso_hom_app]
  exact twisted_counit

example : quadruple.infinitesimalReductionShapeAbsorptionIso.hom.app object =
    (zinv : object ⟶ object) := by
  rw [Adjunction.Triple.outerReflectionCoreflectionIso_hom_app]
  exact twisted_counit

example : quadruple.infinitesimalShapeReductionAbsorptionIso.hom.app object =
    (zinv : object ⟶ object) := by
  rw [Adjunction.Triple.outerCoreflectionReflectionIso_hom_app]
  exact twisted_counit

example : (z : object ⟶ object) ≠ 𝟙 object ∧ (zinv : object ⟶ object) ≠ 𝟙 object := by
  constructor
  · change (z : G) ≠ (1 : G)
    decide
  · change zinv ≠ (1 : G)
    decide

end Twisted

end MathlibExtTest.InfinitesimalModalities
