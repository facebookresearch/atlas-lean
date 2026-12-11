/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Representable
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModule

/-!
# Module structure on internal derivations

For an internal ring map `i : R ⟶ A` into a commutative ring object and an internal `A`-module
`X` in a braided cartesian monoidal category, the internal `R`-derivations `derivations i X` form an
internal `A`-module (`derivationsModuleObj`) with the pointwise operations `derivationsZero`,
`derivationsAdd`, `derivationsNeg` and `derivationsSMul`: `0 x = 0`,
`(δ₁ + δ₂) x = δ₁ x + δ₂ x`, `(-δ) x = -δ x` and `(a • δ) x = a • δ x`. These need only the closed
objects `A`, `A ⊗ A`, `R ⊗ A` and the two equalizers defining the derivations.

Restricting along `i` gives the `R`-module object `restrictedModule i (derivations i X)`. For a
commutative `R`, its inclusion into the pointwise `R`-module of linear maps
`linearHomModule (algebraModule i) (restrictedModule i X)` preserves addition and the `R`-action
(`derivationsModuleι`). For `X = B` an `A`-module through an internal ring map `φ : A ⟶ B` into a
commutative ring object `B`, this is the `R`-module object of derivations relative to `φ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section General

variable {R A : C} [RingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i] {X : C} [ModuleObj A X]

section Arithmetic

variable {P : C}

/-- The zero arrow `A ⊗ P ⟶ X` satisfies the Leibniz rule. -/
lemma IsLeibnizEvaluation.zero (X P : C) [ModuleObj A X] :
    IsLeibnizEvaluation X (0 : A ⊗ P ⟶ X) where
  map_mul x y p := by simp only [linearEvaluationValue, AddMonObj.comp_zero, smul_zero, add_zero]

/-- The pointwise sum of two arrows `A ⊗ P ⟶ X` satisfying the Leibniz rule satisfies it. -/
lemma IsLeibnizEvaluation.add {f g : A ⊗ P ⟶ X} (hf : IsLeibnizEvaluation X f)
    (hg : IsLeibnizEvaluation X g) : IsLeibnizEvaluation X (f + g) where
  map_mul x y p := by
    have hf' := hf.map_mul x y p
    have hg' := hg.map_mul x y p
    simp only [linearEvaluationValue] at hf' hg' ⊢
    simp only [AddMonObj.comp_add, hf', hg', smul_add]
    abel

/-- The pointwise negative of an arrow `A ⊗ P ⟶ X` satisfying the Leibniz rule satisfies it. -/
lemma IsLeibnizEvaluation.neg {f : A ⊗ P ⟶ X} (hf : IsLeibnizEvaluation X f) :
    IsLeibnizEvaluation X (-f) where
  map_mul x y p := by
    have hf' := hf.map_mul x y p
    simp only [linearEvaluationValue] at hf' ⊢
    simp only [AddGrpObj.comp_neg, hf', smul_neg, neg_add]

/-- For a commutative ring object `A`, `c : P ⟶ A` and an arrow `f : A ⊗ P ⟶ X` satisfying the
Leibniz rule, the arrow `(snd A P ≫ c) • f`, with value `c(p) • f(x, p)`, satisfies the Leibniz
rule. -/
lemma IsLeibnizEvaluation.smul (c : P ⟶ A) {f : A ⊗ P ⟶ X} (hf : IsLeibnizEvaluation X f) :
    IsLeibnizEvaluation X ((snd A P ≫ c) • f) where
  map_mul x y p := by
    simp only [linearEvaluationValue, ModObj.comp_smul, lift_snd_assoc]
    have h := hf.map_mul x y p
    simp only [linearEvaluationValue] at h
    rw [h, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (p ≫ c) x,
      mul_comm (p ≫ c) y]

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object, `c : P ⟶ A` and an
`R`-linear arrow `f : A ⊗ P ⟶ X`, the arrow `(snd A P ≫ c) • f`, with value `c(p) • f(x, p)`, is
`R`-linear, since the action of `A` on `X` commutes with that of `R` through `i`. -/
lemma IsLinearEvaluation.algebraSMul (c : P ⟶ A) {f : A ⊗ P ⟶ X}
    (hf : IsLinearEvaluation (algebraModule i) (restrictedModule i X) f) :
    IsLinearEvaluation (algebraModule i) (restrictedModule i X) ((snd A P ≫ c) • f) where
  map_add x y a := by
    simp only [linearEvaluationValue, ModObj.comp_smul, lift_snd_assoc]
    have h := hf.map_add x y a
    simp only [linearEvaluationValue] at h
    rw [h, smul_add]
  map_smul r x a := by
    simp only [linearEvaluationValue, ModObj.comp_smul, lift_snd_assoc]
    have h := hf.map_smul r x a
    simp only [linearEvaluationValue] at h
    rw [h, Mod.scalarRestriction_point_smul, Mod.scalarRestriction_point_smul, smul_smul,
      smul_smul, mul_comm]

end Arithmetic

section Operations

variable (i X) [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

/-- The zero derivation `𝟙_ C ⟶ derivations i X`, classifying the zero arrow `A ⊗ 𝟙_ C ⟶ X`. -/
def derivationsZero : 𝟙_ C ⟶ derivations i X :=
  classifyDerivation 0 (IsLinearEvaluation.zero (algebraModule i) (restrictedModule i X) _)
    (IsLeibnizEvaluation.zero X _)

/-- Addition `derivations i X ⊗ derivations i X ⟶ derivations i X` of internal derivations,
classifying `(x, (δ₁, δ₂)) ↦ δ₁ x + δ₂ x`. -/
def derivationsAdd : derivations i X ⊗ derivations i X ⟶ derivations i X :=
  classifyDerivation
    ((A ◁ fst _ _) ≫ derivationsEvaluation i X + (A ◁ snd _ _) ≫ derivationsEvaluation i X)
    (((derivationsEvaluation_isLinearEvaluation i X).whiskerLeft _).add
      ((derivationsEvaluation_isLinearEvaluation i X).whiskerLeft _))
    (((derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft _).add
      ((derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft _))

/-- Negation `derivations i X ⟶ derivations i X` of internal derivations, classifying
`(x, δ) ↦ -δ x`. -/
def derivationsNeg : derivations i X ⟶ derivations i X :=
  classifyDerivation (-derivationsEvaluation i X)
    (derivationsEvaluation_isLinearEvaluation i X).neg
    (derivationsEvaluation_isLeibnizEvaluation i X).neg

/-- For a commutative ring object `A`, the action `A ⊗ derivations i X ⟶ derivations i X` of `A` on
internal derivations, classifying `(x, (a, δ)) ↦ a • δ x`. -/
def derivationsSMul : A ⊗ derivations i X ⟶ derivations i X :=
  classifyDerivation
    ((snd A (A ⊗ derivations i X) ≫ fst _ _) • ((A ◁ snd _ _) ≫ derivationsEvaluation i X))
    (((derivationsEvaluation_isLinearEvaluation i X).whiskerLeft _).algebraSMul _)
    (((derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft _).smul _)

variable {i X}

/-- The zero derivation has value `0` at every element. -/
@[simp]
lemma derivationValue_derivationsZero {T : C} (q : T ⟶ 𝟙_ C) (x : T ⟶ A) :
    derivationValue x (q ≫ derivationsZero i X) = 0 := by
  rw [derivationsZero, derivationValue_classifyDerivation, linearEvaluationValue,
    AddMonObj.comp_zero]

/-- The sum of internal derivations has value `(δ₁ + δ₂) x = δ₁ x + δ₂ x`. -/
lemma derivationValue_derivationsAdd {T : C} (q : T ⟶ derivations i X ⊗ derivations i X)
    (x : T ⟶ A) :
    derivationValue x (q ≫ derivationsAdd i X) =
      derivationValue x (q ≫ fst _ _) + derivationValue x (q ≫ snd _ _) := by
  rw [derivationsAdd, derivationValue_classifyDerivation, linearEvaluationValue,
    AddMonObj.comp_add]
  simp only [lift_whiskerLeft_assoc, derivationValue]

/-- The negative of an internal derivation has value `(-δ) x = -δ x`. -/
lemma derivationValue_derivationsNeg {T : C} (d : T ⟶ derivations i X) (x : T ⟶ A) :
    derivationValue x (d ≫ derivationsNeg i X) = -derivationValue x d := by
  rw [derivationsNeg, derivationValue_classifyDerivation, linearEvaluationValue,
    AddGrpObj.comp_neg]
  rfl

/-- The action of `a : T ⟶ A` on an internal derivation has value `(a • δ) x = a • δ x`. -/
lemma derivationValue_derivationsSMul {T : C} (q : T ⟶ A ⊗ derivations i X) (x : T ⟶ A) :
    derivationValue x (q ≫ derivationsSMul i X) =
      (q ≫ fst _ _) • derivationValue x (q ≫ snd _ _) := by
  rw [derivationsSMul, derivationValue_classifyDerivation, linearEvaluationValue,
    ModObj.comp_smul]
  simp only [lift_snd_assoc, lift_whiskerLeft_assoc, derivationValue]

end Operations

section Module

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

/-- For a commutative ring object `A`, internal `R`-derivations from `A` to an `A`-module `X` form
an `A`-module, with the pointwise operations `derivationsZero`, `derivationsAdd`, `derivationsNeg`
and `derivationsSMul`: `0 x = 0`, `(δ₁ + δ₂) x = δ₁ x + δ₂ x`, `(-δ) x = -δ x` and
`(a • δ) x = a • δ x`. -/
instance derivationsModuleObj : ModuleObj A (derivations i X) where
  zero := derivationsZero i X
  add := derivationsAdd i X
  neg := derivationsNeg i X
  zero_add := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom]
    rw [← Category.assoc, derivationValue_derivationsZero, zero_add]
  add_zero := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_hom]
    rw [← Category.assoc, derivationValue_derivationsZero, add_zero]
  add_assoc := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd, associator_hom_fst]
    simp only [← Category.assoc, derivationValue_derivationsAdd]
    simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
    exact add_assoc _ _ _
  left_neg := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd,
      derivationValue_derivationsZero]
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id]
    rw [derivationValue_derivationsNeg, neg_add_cancel]
  right_neg := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd,
      derivationValue_derivationsZero]
    simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id]
    rw [derivationValue_derivationsNeg, add_neg_cancel]
  add_comm := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsAdd]
    simp only [Category.assoc, braiding_hom_fst, braiding_hom_snd]
    exact add_comm _ _
  smul := derivationsSMul i X
  one_smul := by
    change η[A] ▷ derivations i X ≫ derivationsSMul i X = (λ_ (derivations i X)).hom
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsSMul]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom]
    have h : q ≫ fst (𝟙_ C) (derivations i X) ≫ η[A] = (1 : T ⟶ A) := by
      rw [Hom.one_def, ← Category.assoc]
      exact congrArg (fun k ↦ k ≫ η[A]) (toUnit_unique _ _)
    rw [h, one_smul]
  mul_smul := by
    change μ[A] ▷ derivations i X ≫ derivationsSMul i X =
      (α_ A A (derivations i X)).hom ≫ (A ◁ derivationsSMul i X) ≫ derivationsSMul i X
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsSMul]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
      whiskerLeft_snd, associator_hom_fst]
    simp only [← Category.assoc, derivationValue_derivationsSMul]
    simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
    have hmul : q ≫ fst (A ⊗ A) (derivations i X) ≫ μ[A] =
        (q ≫ fst (A ⊗ A) (derivations i X) ≫ fst A A) *
          (q ≫ fst (A ⊗ A) (derivations i X) ≫ snd A A) := by
      simp only [Hom.mul_def, ← Category.assoc, lift_comp_fst_snd]
    rw [hmul, mul_smul]
  smul_add := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsSMul,
      derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, lift_fst, lift_snd]
    simp only [← Category.assoc, derivationValue_derivationsSMul,
      derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd]
    exact smul_add _ _ _
  add_smul := by
    apply derivations_ext
    intro T q x
    simp only [← Category.assoc, derivationValue_derivationsSMul,
      derivationValue_derivationsAdd]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, lift_fst, lift_snd]
    simp only [← Category.assoc, derivationValue_derivationsSMul]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd]
    have hadd : q ≫ fst (A ⊗ A) (derivations i X) ≫ σ[A] =
        (q ≫ fst (A ⊗ A) (derivations i X) ≫ fst A A) +
          (q ≫ fst (A ⊗ A) (derivations i X) ≫ snd A A) := by
      simp only [Hom.add_def, ← Category.assoc, lift_comp_fst_snd]
    rw [hadd, add_smul]

/-- The value of the zero family of internal derivations is zero. -/
@[simp]
lemma derivationValue_derivation_zero {T : C} (x : T ⟶ A) :
    derivationValue x (0 : T ⟶ derivations i X) = 0 :=
  derivationValue_derivationsZero (toUnit T) x

/-- Values of internal derivations are additive in the derivation:
`(δ₁ + δ₂) x = δ₁ x + δ₂ x`. -/
lemma derivationValue_derivation_add {T : C} (x : T ⟶ A) (d₁ d₂ : T ⟶ derivations i X) :
    derivationValue x (d₁ + d₂) = derivationValue x d₁ + derivationValue x d₂ := by
  rw [Hom.add_def]
  exact (derivationValue_derivationsAdd (lift d₁ d₂) x).trans (by rw [lift_fst, lift_snd])

/-- Values of internal derivations commute with negation of the derivation:
`(-δ) x = -δ x`. -/
lemma derivationValue_derivation_neg {T : C} (x : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue x (-d) = -derivationValue x d :=
  derivationValue_derivationsNeg d x

/-- Values of internal derivations commute with subtraction of derivations:
`(δ₁ - δ₂) x = δ₁ x - δ₂ x`. -/
lemma derivationValue_derivation_sub {T : C} (x : T ⟶ A) (d₁ d₂ : T ⟶ derivations i X) :
    derivationValue x (d₁ - d₂) = derivationValue x d₁ - derivationValue x d₂ := by
  rw [sub_eq_add_neg, derivationValue_derivation_add, derivationValue_derivation_neg,
    ← sub_eq_add_neg]

/-- Values of internal derivations are `A`-linear in the derivation: `(a • δ) x = a • δ x` for every
generalized element `a : T ⟶ A`. -/
lemma derivationValue_derivation_smul {T : C} (x : T ⟶ A) (a : T ⟶ A)
    (d : T ⟶ derivations i X) :
    derivationValue x (a • d) = a • derivationValue x d := by
  rw [Hom.smul_def]
  exact (derivationValue_derivationsSMul (lift a d) x).trans (by rw [lift_fst, lift_snd])

end Module

end General

section RModule

variable {R A : C} [CommRingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i] {X : C}
  [ModuleObj A X] [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

/-- For a commutative ring object `R`, the inclusion `derivationsι i X` as a morphism of internal
`R`-modules, from the `R`-module object of derivations `restrictedModule i (derivations i X)`, the
restriction along `i` of their `A`-module with action `r • δ = (r ≫ i) • δ`, to the pointwise
internal `R`-module of linear maps `linearHomModule (algebraModule i) (restrictedModule i X)`. -/
def derivationsModuleι :
    restrictedModule i (derivations i X) ⟶
      linearHomModule (algebraModule i) (restrictedModule i X) :=
  Hom.ofPointLaws (derivationsι i X)
    (fun d₁ d₂ ↦ by
      change (d₁ + d₂) ≫ derivationsι i X =
        lift (d₁ ≫ derivationsι i X) (d₂ ≫ derivationsι i X) ≫
          linearHomAdd (algebraModule i) (restrictedModule i X)
      apply evaluationPoints_ext (algebraModule i) (restrictedModule i X)
      intro T q v
      simp only [← Category.assoc, comp_lift, linearHomAdd_pair_value,
        ← derivationValue_eq_evaluationPoints]
      rw [AddMonObj.comp_add]
      exact derivationValue_derivation_add v (q ≫ d₁) (q ≫ d₂))
    (fun r d ↦ by
      rw [Mod.scalarRestriction_point_smul]
      change ((r ≫ i) • d) ≫ derivationsι i X = lift r (d ≫ derivationsι i X) ≫
        linearHomSMul (algebraModule i) (restrictedModule i X)
      apply evaluationPoints_ext (algebraModule i) (restrictedModule i X)
      intro T q v
      simp only [← Category.assoc, comp_lift, linearHomSMul_pair_value,
        ← derivationValue_eq_evaluationPoints]
      rw [ModObj.comp_smul, Mod.scalarRestriction_point_smul, Category.assoc]
      exact derivationValue_derivation_smul v (q ≫ r ≫ i) (q ≫ d))

/-- For a commutative ring object `R`, the carrier of `derivationsModuleι` is the inclusion
`derivationsι i X`. -/
@[simp]
lemma derivationsModuleι_hom : (derivationsModuleι (i := i) (X := X)).hom = derivationsι i X :=
  rfl

end RModule

end CategoryTheory.ModuleObjCat
