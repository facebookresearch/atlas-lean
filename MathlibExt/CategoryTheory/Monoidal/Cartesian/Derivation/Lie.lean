/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Module
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleComposition
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehart

/-!
# The Lie–Rinehart algebra of internal derivations

Let `i : R ⟶ A` be an internal ring map into a commutative ring object in a braided cartesian
monoidal category, with `A`, `A ⊗ A` and `R ⊗ A` closed and the two equalizers defining the
internal `R`-derivations `derivations i A` of `A`; these closed objects and equalizers exist in any
cartesian closed category with finite limits. The commutator `δ₁ ∘ δ₂ - δ₂ ∘ δ₁` of internal
derivations, built from internal composition of linear maps (`derivationsCommutator`), is again a
derivation (`derivationsBracket`). With the pointwise `A`-module structure and the evaluation anchor
`(δ, a) ↦ δ a` (`derivationsAnchor`), the internal derivations form an internal Lie–Rinehart
algebra over `i` (`derivations_isLieRinehartAlgebra`).

For every internal Lie–Rinehart algebra `L` over `i`, the anchor corresponds to an `A`-linear arrow
`L ⟶ derivations i A` that preserves brackets and anchors
(`IsLieRinehartAlgebra.anchorDerivations`); for the derivations themselves it is the identity.
These constructions need only a ring object `R`. When `R` is commutative, at every stage `T` the
anchor map is Mathlib's `LieRinehartAlgebra.anchor` of the stage-wise Lie–Rinehart algebra over
`T ⟶ R` (`IsLieRinehartAlgebra.lieRinehartAlgebra_anchor_apply`).

## References

* [A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society Lecture Note
  Series 333, Cambridge University Press, 2006], §I.11.
* [G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
  108 (1963), 195–222]
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A] (i : R ⟶ A) [IsRingHom i]

attribute [local instance] ModuleObj.regular

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i A))
    (lawRhs (algebraModule i) (restrictedModule i A))]
  [HasEqualizer (leibnizLhs i A) (leibnizRhs i A)]

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object, the commutator
`(δ₁, δ₂) ↦ δ₁ ∘ δ₂ - δ₂ ∘ δ₁` of the internal `R`-linear maps `A ⟶ A` underlying two internal
derivations, built from the internal composition `linearHomComposition`, the pointwise negation
`linearHomNeg` and the pointwise sum `linearHomAdd`. -/
def derivationsCommutator :
    derivations i A ⊗ derivations i A ⟶ linearHom (algebraModule i) (algebraModule i) :=
  lift
      (lift (snd _ _ ≫ derivationsι i A) (fst _ _ ≫ derivationsι i A) ≫
        linearHomComposition (algebraModule i) (algebraModule i) (algebraModule i))
      (lift (fst _ _ ≫ derivationsι i A) (snd _ _ ≫ derivationsι i A) ≫
        linearHomComposition (algebraModule i) (algebraModule i) (algebraModule i) ≫
          linearHomNeg (algebraModule i) (algebraModule i)) ≫
    linearHomAdd (algebraModule i) (algebraModule i)

variable {i}

/-- The commutator of two families of internal derivations `δ₁ = q ≫ fst`, `δ₂ = q ≫ snd` has value
`δ₁ (δ₂ x) - δ₂ (δ₁ x)`. -/
lemma evaluationPoints_derivationsCommutator {T : C} (q : T ⟶ derivations i A ⊗ derivations i A)
    (x : T ⟶ A) :
    evaluationPoints (algebraModule i) (algebraModule i) x (q ≫ derivationsCommutator i) =
      derivationValue (derivationValue x (q ≫ snd _ _)) (q ≫ fst _ _) -
        derivationValue (derivationValue x (q ≫ fst _ _)) (q ≫ snd _ _) := by
  rw [derivationsCommutator, ← Category.assoc, comp_lift, linearHomAdd_pair_value,
    ← Category.assoc, linearHomComposition_value, ← Category.assoc, ← Category.assoc,
    linearHomNeg_value, linearHomComposition_value, sub_eq_add_neg]
  simp only [Category.assoc, lift_fst, lift_snd, derivationValue_eq_evaluationPoints]

/-- The commutator of two internal derivations of the commutative ring object `A` satisfies the
Leibniz rule. -/
lemma derivationsCommutator_isLeibnizEvaluation :
    IsLeibnizEvaluation A
      (linearHomEvaluation (algebraModule i) (algebraModule i) (derivationsCommutator i)) where
  map_mul x y p := by
    simp only [linearEvaluationValue_linearHomEvaluation, evaluationPoints_derivationsCommutator,
      derivationValue_mul, ModuleObj.regular_smul_eq_mul, derivationValue_add]
    ring

variable (i)

/-- The bracket `derivations i A ⊗ derivations i A ⟶ derivations i A` of internal `R`-derivations
of `A`: the factorization `derivationsLift` of the commutator `(δ₁, δ₂) ↦ δ₁ ∘ δ₂ - δ₂ ∘ δ₁` of
the underlying internal linear maps. -/
def derivationsBracket : derivations i A ⊗ derivations i A ⟶ derivations i A :=
  derivationsLift (derivationsCommutator i) derivationsCommutator_isLeibnizEvaluation

/-- The anchor `derivations i A ⊗ A ⟶ A`, `(δ, a) ↦ δ a`, the evaluation of internal derivations
with its arguments exchanged. -/
def derivationsAnchor : derivations i A ⊗ A ⟶ A :=
  lift (snd _ _) (fst _ _) ≫ derivationsEvaluation i A

variable {i}

/-- The underlying internal linear map of the bracket of internal derivations is their commutator
`δ₁ ∘ δ₂ - δ₂ ∘ δ₁`. -/
@[reassoc (attr := simp)]
lemma derivationsBracket_ι :
    derivationsBracket i ≫ derivationsι i A = derivationsCommutator i :=
  derivationsLift_ι _ _

/-- The bracket of two families of internal derivations has value
`⁅δ₁, δ₂⁆ x = δ₁ (δ₂ x) - δ₂ (δ₁ x)`. -/
lemma derivationValue_derivationsBracket {T : C} (d₁ d₂ : T ⟶ derivations i A) (x : T ⟶ A) :
    derivationValue x (lift d₁ d₂ ≫ derivationsBracket i) =
      derivationValue (derivationValue x d₂) d₁ - derivationValue (derivationValue x d₁) d₂ := by
  rw [derivationsBracket, derivationValue_derivationsLift, evaluationPoints_derivationsCommutator,
    lift_fst, lift_snd]

/-- The anchor of internal derivations is evaluation: `lift δ a ≫ derivationsAnchor i = δ a`. -/
lemma lift_derivationsAnchor {T : C} (d : T ⟶ derivations i A) (a : T ⟶ A) :
    lift d a ≫ derivationsAnchor i = derivationValue a d := by
  rw [derivationsAnchor, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  rfl

variable (i)

/-- **Derivations of an algebra object form a Lie module.** In a braided cartesian monoidal
category, let `i : R ⟶ A` be an internal ring map from a ring object to a commutative ring object,
suppose that `A`, `A ⊗ A` and `R ⊗ A` are closed and that the equalizers defining the internal
`R`-linear maps `A ⟶ A` and the internal `R`-derivations `derivations i A` exist; these closed
objects and equalizers exist in any cartesian closed category with finite limits. Then the internal
derivations, with the pointwise `A`-module structure `(c • δ) x = c * δ x` (`derivationsModuleObj`),
the bracket `derivationsBracket i`, whose underlying linear map is the commutator
`δ₁ ∘ δ₂ - δ₂ ∘ δ₁`, and the evaluation anchor `(δ, a) ↦ δ a` (`derivationsAnchor i`), form an
internal Lie–Rinehart algebra over `i` (`IsLieRinehartAlgebra`). That is, at all generalized
elements: the bracket is biadditive, alternating and satisfies
`⁅δ₁, ⁅δ₂, δ₃⁆⁆ = ⁅⁅δ₁, δ₂⁆, δ₃⁆ + ⁅δ₂, ⁅δ₁, δ₃⁆⁆`; the anchor is biadditive with
`δ₁ (δ₂ a) = ⁅δ₁, δ₂⁆ a + δ₂ (δ₁ a)`; `(c • δ) a = c * δ a`, `δ (a * b) = a * δ b + δ a * b` and
`⁅δ₁, c • δ₂⁆ = c • ⁅δ₁, δ₂⁆ + δ₁ c • δ₂`; and `δ (r ≫ i) = 0`. -/
theorem derivations_isLieRinehartAlgebra :
    IsLieRinehartAlgebra i (derivations i A) (derivationsBracket i) (derivationsAnchor i) where
  add_lie x y z := by
    apply derivations_ext
    intro W q v
    simp only [comp_lift_assoc, AddMonObj.comp_add, derivationValue_derivationsBracket,
      derivationValue_derivation_add, derivationValue_add]
    abel
  lie_add x y z := by
    apply derivations_ext
    intro W q v
    simp only [comp_lift_assoc, AddMonObj.comp_add, derivationValue_derivationsBracket,
      derivationValue_derivation_add, derivationValue_add]
    abel
  lie_self x := by
    apply derivations_ext
    intro W q v
    simp only [comp_lift_assoc, AddMonObj.comp_zero, derivationValue_derivationsBracket,
      derivationValue_derivation_zero, sub_self]
  leibniz_lie x y z := by
    apply derivations_ext
    intro W q v
    simp only [comp_lift_assoc, AddMonObj.comp_add, derivationValue_derivationsBracket,
      derivationValue_derivation_add, derivationValue_sub]
    abel
  anchor_add_left x y a := by
    simp only [lift_derivationsAnchor, derivationValue_derivation_add]
  anchor_add_right x a b := by
    simp only [lift_derivationsAnchor, derivationValue_add]
  anchor_leibniz_lie x y a := by
    simp only [lift_derivationsAnchor, derivationValue_derivationsBracket]
    abel
  anchor_smul_left a b x := by
    rw [lift_derivationsAnchor, lift_derivationsAnchor, derivationValue_derivation_smul,
      ModuleObj.regular_smul_eq_mul]
  anchor_mul x a b := by
    rw [lift_derivationsAnchor, lift_derivationsAnchor, lift_derivationsAnchor,
      derivationValue_mul, ModuleObj.regular_smul_eq_mul, ModuleObj.regular_smul_eq_mul, mul_comm b]
  lie_smul x y a := by
    apply derivations_ext
    intro W q v
    simp only [comp_lift_assoc, AddMonObj.comp_add, ModObj.comp_smul,
      derivationValue_derivationsBracket, derivationValue_derivation_add,
      derivationValue_derivation_smul, ModuleObj.regular_smul_eq_mul, derivationValue_mul,
      lift_derivationsAnchor, derivationValue_reindex]
    ring
  anchor_algebraMap x r := by
    rw [lift_derivationsAnchor, derivationValue_algebraMap]

end CategoryTheory.ModuleObjCat

namespace CategoryTheory.IsLieRinehartAlgebra

open ModuleObjCat

universe v u

attribute [local instance] ModuleObj.regular

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i]
  [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i A))
    (lawRhs (algebraModule i) (restrictedModule i A))]
  [HasEqualizer (leibnizLhs i A) (leibnizRhs i A)]
  {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L} {anchor : L ⊗ A ⟶ A}
  (hA : IsLieRinehartAlgebra i L bracket anchor)

/-- The anchor of an internal Lie–Rinehart algebra over `i : R ⟶ A` as an arrow into the internal
derivations: the classifier `L ⟶ derivations i A` (`classifyDerivation`) of the arrow
`lift (snd A L) (fst A L) ≫ anchor : A ⊗ L ⟶ A`, `(a, x) ↦ x(a)`. -/
def anchorDerivations : L ⟶ derivations i A :=
  classifyDerivation (lift (snd A L) (fst A L) ≫ anchor)
    { map_add a b x := by
        simp only [linearEvaluationValue, comp_lift_assoc, lift_fst, lift_snd]
        exact hA.anchor_add_right x a b
      map_smul r a x := by
        simp only [linearEvaluationValue, comp_lift_assoc, lift_fst, lift_snd]
        rw [Mod.scalarRestriction_point_smul, Mod.scalarRestriction_point_smul]
        exact hA.anchor_algebraMap_mul x r a }
    { map_mul a b x := by
        simp only [linearEvaluationValue, comp_lift_assoc, lift_fst, lift_snd,
          ModuleObj.regular_smul_eq_mul]
        rw [hA.anchor_mul, mul_comm (lift x a ≫ anchor)] }

/-- The value of the anchor map at a generalized section `x` is its anchor:
`(anchorDerivations x) a = lift x a ≫ anchor`. -/
lemma derivationValue_anchorDerivations {T : C} (x : T ⟶ L) (a : T ⟶ A) :
    derivationValue a (x ≫ hA.anchorDerivations) = lift x a ≫ anchor := by
  rw [anchorDerivations, derivationValue_classifyDerivation, linearEvaluationValue,
    comp_lift_assoc, lift_fst, lift_snd]

/-- The anchor map of an internal Lie–Rinehart algebra is `A`-linear. -/
lemma isModuleObjHom_anchorDerivations : IsModuleObjHom A hA.anchorDerivations :=
  IsModuleObjHom.ofPointLaws A hA.anchorDerivations
    (fun x y ↦ by
      apply derivations_ext
      intro T q a
      simp only [← Category.assoc, AddMonObj.comp_add, derivationValue_derivation_add,
        derivationValue_anchorDerivations]
      exact hA.anchor_add_left _ _ _)
    (fun c x ↦ by
      apply derivations_ext
      intro T q a
      simp only [← Category.assoc, ModObj.comp_smul, derivationValue_derivation_smul,
        derivationValue_anchorDerivations, ModuleObj.regular_smul_eq_mul]
      exact hA.anchor_smul_left _ _ _)

/-- The anchor map of an internal Lie–Rinehart algebra preserves brackets:
`bracket ≫ anchorDerivations = (anchorDerivations ⊗ₘ anchorDerivations) ≫ derivationsBracket i`.
-/
lemma bracket_anchorDerivations :
    bracket ≫ hA.anchorDerivations =
      (hA.anchorDerivations ⊗ₘ hA.anchorDerivations) ≫ derivationsBracket i := by
  apply derivations_ext
  intro T q a
  have hq : q ≫ (hA.anchorDerivations ⊗ₘ hA.anchorDerivations) =
      lift (q ≫ fst L L ≫ hA.anchorDerivations) (q ≫ snd L L ≫ hA.anchorDerivations) := by
    ext <;> simp
  have hb : q ≫ bracket = lift (q ≫ fst L L) (q ≫ snd L L) ≫ bracket := by
    rw [← comp_lift_assoc, lift_fst_snd, Category.id_comp]
  rw [← Category.assoc, derivationValue_anchorDerivations, ← Category.assoc, hq,
    derivationValue_derivationsBracket]
  simp only [← Category.assoc, derivationValue_anchorDerivations]
  rw [hb, eq_sub_iff_add_eq]
  exact (hA.anchor_leibniz_lie _ _ _).symm

/-- The anchor map of an internal Lie–Rinehart algebra recovers its anchor through the anchor of
the internal derivations: `(anchorDerivations ▷ A) ≫ derivationsAnchor i = anchor`. -/
lemma whiskerRight_anchorDerivations_derivationsAnchor :
    (hA.anchorDerivations ▷ A) ≫ derivationsAnchor i = anchor := by
  have hw : hA.anchorDerivations ▷ A = lift (fst L A ≫ hA.anchorDerivations) (snd L A) := by
    ext <;> simp
  rw [hw, lift_derivationsAnchor, derivationValue_anchorDerivations, lift_fst_snd,
    Category.id_comp]

variable (i) in
/-- The anchor map of the internal Lie–Rinehart algebra of derivations is the identity. -/
lemma anchorDerivations_derivations :
    (derivations_isLieRinehartAlgebra i).anchorDerivations = 𝟙 (derivations i A) := by
  apply derivations_ext
  intro T q a
  rw [derivationValue_anchorDerivations, lift_derivationsAnchor, Category.comp_id]

end CategoryTheory.IsLieRinehartAlgebra

namespace CategoryTheory.IsLieRinehartAlgebra

open ModuleObjCat

universe v u

attribute [local instance] ModuleObj.regular

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i]
  [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i A))
    (lawRhs (algebraModule i) (restrictedModule i A))]
  [HasEqualizer (leibnizLhs i A) (leibnizRhs i A)]
  {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L} {anchor : L ⊗ A ⟶ A}
  (hA : IsLieRinehartAlgebra i L bracket anchor)

/-- For a commutative ring object `R`, at every stage `T`, Mathlib's anchor of the stage-wise
Lie–Rinehart algebra over `T ⟶ R` is the anchor map:
`(LieRinehartAlgebra.anchor _ _ _ x) a = derivationValue a (x ≫ hA.anchorDerivations)`. -/
lemma lieRinehartAlgebra_anchor_apply {T : C} (x : hA.Sections T) (a : hA.Functions T) :
    LieRinehartAlgebra.anchor (T ⟶ R) (hA.Functions T) (hA.Sections T) x a =
      derivationValue (show T ⟶ A from a) ((show T ⟶ L from x) ≫ hA.anchorDerivations) := by
  rw [LieRinehartAlgebra.anchor_apply, derivationValue_anchorDerivations]
  rfl

end CategoryTheory.IsLieRinehartAlgebra
