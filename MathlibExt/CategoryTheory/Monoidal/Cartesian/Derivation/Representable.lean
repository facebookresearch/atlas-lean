/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleEvaluation
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction

/-!
# Internal derivations

Let `C` be a braided cartesian monoidal category, `i : R ⟶ A` an internal ring map into a
commutative ring object `A`, and `X` an internal `A`-module. Write `algebraModule i` for `A` and
`restrictedModule i X` for `X`, regarded as `R`-modules through `i`.

The internal object of `R`-derivations `derivations i X` is the equalizer of the two sides
`f (x * y)` and `x • f y + y • f x` of the Leibniz law (`leibnizLhs`, `leibnizRhs`) on the internal
object `linearHom (algebraModule i) (restrictedModule i X)` of `R`-linear maps, itself an equalizer
inside the internal Hom `A ⟹ X`. It is thus a subobject of `A ⟹ X` cut out by two equalizers, and
it uses only the closed objects `A`, `A ⊗ A`, `R ⊗ A` and those equalizers.

The value `derivationValue x δ` of a family `δ : T ⟶ derivations i X` at `x : T ⟶ A` is additive and
`R`-linear, satisfies `δ (x * y) = x • δ y + y • δ x`, and vanishes at `1` and at every `r ≫ i`.
A family is determined by its values after all substitutions of parameters (`derivations_ext`), and
`derivations i X` represents the presheaf `derivationFamilies i X` of arrows `A ⊗ P ⟶ X` that are
`R`-linear and satisfy the Leibniz rule in their first argument
(`derivationFamiliesRepresentableBy`).

For an internal ring map `φ : A ⟶ B` into a commutative ring object `B` and `X = B`, an
`A`-module through `φ`, these are the `R`-derivations relative to `φ`, with
`δ (x * y) = δ x * φ(y) + φ(x) * δ y` (`isLeibnizEvaluation_relative_iff`).

## References

* [A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society Lecture Note
  Series 333, Cambridge University Press, 2006], §I.11: `R`-algebras and their `R`-derivations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Restriction

variable {R A : C} [RingObj R] [RingObj A] (i : R ⟶ A) [IsRingHom i]

/-- For an internal ring map `i : R ⟶ A` and an `A`-module structure on `X`, the `R`-module with
carrier `X`, the additive group of `X` and the action `r • x = (r ≫ i) • x` of
`ModuleObj.scalarRestriction i X`; its carrier is `X` up to reducible unfolding. It is the module
`(restrictScalars i).obj ⟨X⟩` (`restrictedModule_eq`). -/
abbrev restrictedModule (X : C) [hX : ModuleObj A X] : ModuleObjCat R :=
  { X := X, moduleObj := ModuleObj.scalarRestriction i X }

/-- For an internal ring map `i : R ⟶ A`, the ring object `A` as an `R`-module: carrier `A`, its
additive group, and the action `r • a = (r ≫ i) * a` restricted from the regular `A`-module. -/
abbrev algebraModule : ModuleObjCat R := restrictedModule i A (hX := ModuleObj.regular A)

/-- For an `A`-module `M`, restricting its carrier along `i` gives `(restrictScalars i).obj M`. -/
lemma restrictedModule_eq (M : ModuleObjCat A) :
    restrictedModule i M.X = (restrictScalars i).obj M := rfl

/-- The `R`-module `algebraModule i` is the restriction of the regular `A`-module along `i`. -/
lemma algebraModule_eq : algebraModule i = (restrictScalars i).obj (regular A) := rfl

omit [RingObj R] [IsRingHom i] in
/-- For the regular action `ModuleObj.regular A` of a ring object on itself, `a • b = a * b` on
generalized elements. -/
lemma _root_.CategoryTheory.ModuleObj.regular_smul_eq_mul {T : C} (a b : T ⟶ A) :
    letI := ModuleObj.regular A
    a • b = a * b := rfl

end Restriction

variable {R A : C} [RingObj R] [CommRingObj A] (i : R ⟶ A) [IsRingHom i] (X : C) [ModuleObj A X]

/-- For a commutative ring object `A` and an internal `A`-module `X`, an arrow `ev : A ⊗ P ⟶ X`
satisfies the Leibniz rule in its first argument when `ev(x * y, p) = x • ev(y, p) + y • ev(x, p)`
for every object `T` and all `x y : T ⟶ A`, `p : T ⟶ P`. -/
structure IsLeibnizEvaluation {P : C} (ev : A ⊗ P ⟶ X) : Prop where
  /-- The Leibniz rule at arbitrary generalized arguments. -/
  map_mul : ∀ {T : C} (x y : T ⟶ A) (p : T ⟶ P),
    linearEvaluationValue ev (x * y) p =
      x • linearEvaluationValue ev y p + y • linearEvaluationValue ev x p

section Relative

variable {B : C} [CommRingObj B] (φ : A ⟶ B) [IsRingHom φ]

/-- **Derivations relative to an algebra map.** For an internal ring map `φ : A ⟶ B` between
commutative ring objects, make `B` an `A`-module through `φ`, with `x • b = φ(x) * b`. An arrow
`ev : A ⊗ P ⟶ B` satisfies the Leibniz rule for this module iff
`ev (x * y, p) = ev (x, p) * φ(y) + φ(x) * ev (y, p)` at all generalized arguments. -/
lemma isLeibnizEvaluation_relative_iff {P : C} (ev : A ⊗ P ⟶ B) :
    letI := ModuleObj.regular B
    letI := ModuleObj.scalarRestriction φ B
    IsLeibnizEvaluation B ev ↔ ∀ {T : C} (x y : T ⟶ A) (p : T ⟶ P),
      linearEvaluationValue ev (x * y) p =
        linearEvaluationValue ev x p * (y ≫ φ) + (x ≫ φ) * linearEvaluationValue ev y p := by
  let := ModuleObj.regular B
  let := ModuleObj.scalarRestriction φ B
  have key : ∀ {T : C} (x y : T ⟶ A) (p : T ⟶ P),
      x • linearEvaluationValue ev y p + y • linearEvaluationValue ev x p =
        linearEvaluationValue ev x p * (y ≫ φ) + (x ≫ φ) * linearEvaluationValue ev y p := by
    intro T x y p
    rw [Mod.scalarRestriction_point_smul, Mod.scalarRestriction_point_smul]
    change (x ≫ φ) * linearEvaluationValue ev y p + (y ≫ φ) * linearEvaluationValue ev x p = _
    rw [add_comm, mul_comm (y ≫ φ)]
  constructor
  · intro h T x y p
    rw [h.map_mul, key]
  · intro h
    exact ⟨fun x y p ↦ by rw [h, key]⟩

end Relative

section Leibniz

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object and an internal `A`-module
`X`, the left side `f ↦ ((x, y) ↦ f (x * y))` of the Leibniz law, from internal `R`-linear maps
`A ⟶ X` to the internal Hom out of `A ⊗ A`. -/
def leibnizLhs : linearHom (algebraModule i) (restrictedModule i X) ⟶
    addLawObject (algebraModule i) (restrictedModule i X) :=
  MonoidalClosed.curry ((μ[A] ▷ _) ≫ evaluation (algebraModule i) (restrictedModule i X))

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object and an internal `A`-module
`X`, the right side `f ↦ ((x, y) ↦ x • f y + y • f x)` of the Leibniz law, from internal `R`-linear
maps `A ⟶ X` to the internal Hom out of `A ⊗ A`. -/
def leibnizRhs : linearHom (algebraModule i) (restrictedModule i X) ⟶
    addLawObject (algebraModule i) (restrictedModule i X) :=
  MonoidalClosed.curry
    ((fst (A ⊗ A) (linearHom (algebraModule i) (restrictedModule i X)) ≫ fst A A) •
        (lift (fst _ _ ≫ snd A A) (snd _ _) ≫
          evaluation (algebraModule i) (restrictedModule i X)) +
      (fst (A ⊗ A) (linearHom (algebraModule i) (restrictedModule i X)) ≫ snd A A) •
        (lift (fst _ _ ≫ fst A A) (snd _ _) ≫
          evaluation (algebraModule i) (restrictedModule i X)))

variable {i X}

/-- At `x y : T ⟶ A` and `w : T ⟶ W`, the uncurried left side of the Leibniz law on a family
`f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)` has value `f(w) (x * y)`. -/
lemma leibnizLhs_value {W T : C}
    (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (x y : T ⟶ A) (w : T ⟶ W) :
    lift (lift x y) w ≫ MonoidalClosed.uncurry (f ≫ leibnizLhs i X) =
      linearEvaluationValue (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)
        (x * y) w := by
  rw [MonoidalClosed.uncurry_natural_left, leibnizLhs, MonoidalClosed.uncurry_curry,
    linearEvaluationValue_linearHomEvaluation, evaluationPoints]
  simp only [← Category.assoc, lift_whiskerLeft, lift_whiskerRight, Hom.mul_def]

/-- At `x y : T ⟶ A` and `w : T ⟶ W`, the uncurried right side of the Leibniz law on a family
`f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)` has value
`x • f(w) y + y • f(w) x`. -/
lemma leibnizRhs_value {W T : C}
    (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (x y : T ⟶ A) (w : T ⟶ W) :
    lift (lift x y) w ≫ MonoidalClosed.uncurry (f ≫ leibnizRhs i X) =
      x • linearEvaluationValue (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)
          y w +
        y • linearEvaluationValue
          (linearHomEvaluation (algebraModule i) (restrictedModule i X) f) x w := by
  rw [MonoidalClosed.uncurry_natural_left, leibnizRhs, MonoidalClosed.uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, AddMonObj.comp_add, ModObj.comp_smul, ModObj.comp_smul]
  simp only [linearEvaluationValue_linearHomEvaluation, evaluationPoints, comp_lift_assoc,
    lift_fst_assoc, lift_fst, lift_snd]

/-- A family `f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)` of internal `R`-linear
maps equalizes the two sides of the Leibniz law iff its vector-first evaluation
`A ⊗ W ⟶ X` satisfies `f (x * y) = x • f y + y • f x` at all generalized arguments. -/
theorem leibniz_iff {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)) :
    f ≫ leibnizLhs i X = f ≫ leibnizRhs i X ↔
      IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f) := by
  constructor
  · intro h
    exact ⟨fun x y p ↦ by rw [← leibnizLhs_value, h, leibnizRhs_value]⟩
  · intro h
    apply MonoidalClosed.uncurry_injective
    have hp : lift (lift (fst (A ⊗ A) W ≫ fst A A) (fst (A ⊗ A) W ≫ snd A A)) (snd (A ⊗ A) W) =
        𝟙 _ := by
      simp only [lift_comp_fst_snd, lift_fst_snd]
    have hl := leibnizLhs_value f (fst (A ⊗ A) W ≫ fst A A) (fst (A ⊗ A) W ≫ snd A A)
      (snd (A ⊗ A) W)
    have hr := leibnizRhs_value f (fst (A ⊗ A) W ≫ fst A A) (fst (A ⊗ A) W ≫ snd A A)
      (snd (A ⊗ A) W)
    rw [hp, Category.id_comp] at hl hr
    rw [hl, hr, h.map_mul]

end Leibniz

section Derivations

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object and an internal `A`-module
`X`, with `A`, `A ⊗ A` and `R ⊗ A` closed, the internal object of `R`-derivations from `A` to `X`:
the equalizer, assumed to exist, of the two sides `f (x * y)` and `x • f y + y • f x` of the
Leibniz law on the internal object of `R`-linear maps `A ⟶ X`, itself an equalizer, assumed to
exist, inside the internal Hom `A ⟹ X`. -/
def derivations : C := equalizer (leibnizLhs i X) (leibnizRhs i X)

/-- The inclusion of internal `R`-derivations `A ⟶ X` into internal `R`-linear maps. -/
def derivationsι : derivations i X ⟶ linearHom (algebraModule i) (restrictedModule i X) :=
  equalizer.ι _ _

/-- The inclusion of internal derivations into internal linear maps is a monomorphism. -/
instance : Mono (derivationsι i X) := equalizer.ι_mono

/-- The inclusion of internal derivations equalizes the two sides of the Leibniz law. -/
lemma derivationsι_leibniz :
    derivationsι i X ≫ leibnizLhs i X = derivationsι i X ≫ leibnizRhs i X :=
  equalizer.condition _ _

variable {i X}

/-- The factorization `equalizer.lift` through `derivations i X` of a family
`f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)` of internal `R`-linear maps whose
evaluation satisfies the Leibniz rule. -/
def derivationsLift {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (h : IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)) :
    W ⟶ derivations i X :=
  equalizer.lift f ((leibniz_iff f).2 h)

/-- The factorization `derivationsLift f h` composed with the inclusion is `f`. -/
@[reassoc (attr := simp)]
lemma derivationsLift_ι {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (h : IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)) :
    derivationsLift f h ≫ derivationsι i X = f :=
  equalizer.lift_ι _ _

variable (i X)

/-- The evaluation `A ⊗ derivations i X ⟶ X`, `(x, δ) ↦ δ x`, of internal derivations. -/
def derivationsEvaluation : A ⊗ derivations i X ⟶ X :=
  linearHomEvaluation (algebraModule i) (restrictedModule i X) (derivationsι i X)

variable {i X}

/-- The value `δ x : T ⟶ X` of a family of internal derivations `δ : T ⟶ derivations i X` at a
generalized element `x : T ⟶ A`. -/
def derivationValue {T : C} (x : T ⟶ A) (d : T ⟶ derivations i X) : T ⟶ X :=
  lift x d ≫ derivationsEvaluation i X

/-- The value of a family of internal derivations is the value of the underlying family of
internal linear maps: `derivationValue x δ = evaluationPoints _ _ x (δ ≫ derivationsι i X)`. -/
lemma derivationValue_eq_evaluationPoints {T : C} (x : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue x d =
      evaluationPoints (algebraModule i) (restrictedModule i X) x (d ≫ derivationsι i X) :=
  linearEvaluationValue_linearHomEvaluation (algebraModule i) (restrictedModule i X)
    (derivationsι i X) x d

/-- Values commute with substitution of parameters:
`q ≫ derivationValue x δ = derivationValue (q ≫ x) (q ≫ δ)`. -/
lemma derivationValue_reindex {T T' : C} (q : T' ⟶ T) (x : T ⟶ A) (d : T ⟶ derivations i X) :
    q ≫ derivationValue x d = derivationValue (q ≫ x) (q ≫ d) := by
  simp only [derivationValue, comp_lift_assoc]

/-- Internal derivations are additive: `δ (x + y) = δ x + δ y`. -/
lemma derivationValue_add {T : C} (x y : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue (x + y) d = derivationValue x d + derivationValue y d := by
  simp only [derivationValue_eq_evaluationPoints]
  exact evaluationPoints_add (algebraModule i) (restrictedModule i X) x y _

/-- Internal derivations are `R`-linear: `δ (i(r) * x) = i(r) • δ x` for every generalized scalar
`r : T ⟶ R`. -/
lemma derivationValue_algebraMap_mul {T : C} (r : T ⟶ R) (x : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue ((r ≫ i) * x) d = (r ≫ i) • derivationValue x d := by
  simp only [derivationValue_eq_evaluationPoints]
  have h := evaluationPoints_smul (algebraModule i) (restrictedModule i X) r x
    (d ≫ derivationsι i X)
  rw [Mod.scalarRestriction_point_smul, Mod.scalarRestriction_point_smul] at h
  exact h

/-- The Leibniz rule for internal derivations: `δ (x * y) = x • δ y + y • δ x`. -/
lemma derivationValue_mul {T : C} (x y : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue (x * y) d = x • derivationValue y d + y • derivationValue x d :=
  ((leibniz_iff (derivationsι i X)).1 (derivationsι_leibniz i X)).map_mul x y d

/-- Internal derivations vanish at zero: `δ 0 = 0`. -/
@[simp]
lemma derivationValue_zero {T : C} (d : T ⟶ derivations i X) : derivationValue 0 d = 0 := by
  simp only [derivationValue_eq_evaluationPoints]
  exact evaluationPoints_zero (algebraModule i) (restrictedModule i X) _

/-- The additive map `(T ⟶ A) →+ (T ⟶ X)`, `x ↦ δ x`, of values of a family of internal
derivations `δ : T ⟶ derivations i X`. -/
@[simps]
def derivationValueAddHom {T : C} (d : T ⟶ derivations i X) : (T ⟶ A) →+ (T ⟶ X) where
  toFun x := derivationValue x d
  map_zero' := derivationValue_zero d
  map_add' x y := derivationValue_add x y d

/-- Internal derivations commute with negation: `δ (-x) = -δ x`. -/
lemma derivationValue_neg {T : C} (x : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue (-x) d = -derivationValue x d :=
  (derivationValueAddHom d).map_neg x

/-- Internal derivations commute with subtraction: `δ (x - y) = δ x - δ y`. -/
lemma derivationValue_sub {T : C} (x y : T ⟶ A) (d : T ⟶ derivations i X) :
    derivationValue (x - y) d = derivationValue x d - derivationValue y d :=
  (derivationValueAddHom d).map_sub x y

/-- Internal derivations vanish at the unit: `δ 1 = 0`. -/
@[simp]
lemma derivationValue_one {T : C} (d : T ⟶ derivations i X) : derivationValue 1 d = 0 := by
  have h := derivationValue_mul (1 : T ⟶ A) 1 d
  rw [one_mul, one_smul] at h
  simpa using h

/-- Internal `R`-derivations vanish on the scalars: `δ (i(r)) = 0` for every generalized scalar
`r : T ⟶ R`. -/
@[simp]
lemma derivationValue_algebraMap {T : C} (r : T ⟶ R) (d : T ⟶ derivations i X) :
    derivationValue (r ≫ i) d = 0 := by
  have h := derivationValue_algebraMap_mul r (1 : T ⟶ A) d
  rwa [mul_one, derivationValue_one, smul_zero] at h

/-- A factor killed by an internal derivation behaves as a scalar:
if `δ c = 0` then `δ (c * x) = c • δ x`. -/
lemma derivationValue_mul_of_derivationValue_eq_zero {T : C} (c x : T ⟶ A)
    (d : T ⟶ derivations i X) (hc : derivationValue c d = 0) :
    derivationValue (c * x) d = c • derivationValue x d := by
  rw [derivationValue_mul, hc, smul_zero, add_zero]

/-- Two families of internal derivations over `W` are equal when their values agree at every
generalized element `x : T ⟶ A` after every substitution `q : T ⟶ W` of parameters. -/
lemma derivations_ext {W : C} {d d' : W ⟶ derivations i X}
    (h : ∀ ⦃T : C⦄ (q : T ⟶ W) (x : T ⟶ A),
      derivationValue x (q ≫ d) = derivationValue x (q ≫ d')) :
    d = d' := by
  rw [← cancel_mono (derivationsι i X)]
  apply evaluationPoints_ext (algebraModule i) (restrictedModule i X)
  intro T q x
  simpa only [derivationValue_eq_evaluationPoints, Category.assoc] using h q x

/-- The values of a factorization `derivationsLift f h` are those of `f`. -/
lemma derivationValue_derivationsLift {W T : C}
    (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (h : IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f))
    (q : T ⟶ W) (x : T ⟶ A) :
    derivationValue x (q ≫ derivationsLift f h) =
      evaluationPoints (algebraModule i) (restrictedModule i X) x (q ≫ f) := by
  rw [derivationValue_eq_evaluationPoints, Category.assoc, derivationsLift_ι]

end Derivations

section Families

/-- Precomposing the parameter of a linear evaluation `ev : M.X ⊗ P ⟶ N.X` with `q : P' ⟶ P`
gives the linear evaluation `(M.X ◁ q) ≫ ev`. -/
lemma IsLinearEvaluation.whiskerLeft {R' : C} [RingObj R'] {M N : ModuleObjCat R'} {P P' : C}
    {ev : M.X ⊗ P ⟶ N.X} (h : IsLinearEvaluation M N ev) (q : P' ⟶ P) :
    IsLinearEvaluation M N ((M.X ◁ q) ≫ ev) where
  map_add x y a := by
    simp only [linearEvaluationValue, lift_whiskerLeft_assoc]
    exact h.map_add x y (a ≫ q)
  map_smul r x a := by
    simp only [linearEvaluationValue, lift_whiskerLeft_assoc]
    exact h.map_smul r x (a ≫ q)

variable {X} in
/-- Precomposing the parameter of an arrow `ev : A ⊗ P ⟶ X` satisfying the Leibniz rule with
`q : P' ⟶ P` gives the arrow `(A ◁ q) ≫ ev`, which satisfies the Leibniz rule. -/
lemma IsLeibnizEvaluation.whiskerLeft {P P' : C} {ev : A ⊗ P ⟶ X}
    (h : IsLeibnizEvaluation X ev) (q : P' ⟶ P) : IsLeibnizEvaluation X ((A ◁ q) ≫ ev) where
  map_mul x y p := by
    simp only [linearEvaluationValue, lift_whiskerLeft_assoc]
    exact h.map_mul x y (p ≫ q)

/-- For an internal ring map `i : R ⟶ A` into a commutative ring object and an internal `A`-module
`X`, the presheaf of families of `R`-derivations from `A` to `X`. Its value at `P` is the set of
arrows `ev : A ⊗ P ⟶ X` that are `R`-linear and satisfy the Leibniz rule in their first argument,
at all generalized arguments; a map `q : P' ⟶ P` acts by `ev ↦ (A ◁ q) ≫ ev`. -/
@[simps obj]
def derivationFamilies : Cᵒᵖ ⥤ Type v where
  obj P := {ev : A ⊗ P.unop ⟶ X //
    IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev ∧ IsLeibnizEvaluation X ev}
  map {P P'} q := TypeCat.ofHom fun ev ↦
    ⟨(A ◁ q.unop) ≫ ev.1, ev.2.1.whiskerLeft q.unop, ev.2.2.whiskerLeft q.unop⟩
  map_id P := by
    ext ev
    change (A ◁ (𝟙 P).unop) ≫ ev.1 = ev.1
    rw [unop_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp q q' := by
    ext ev
    change (A ◁ (q ≫ q').unop) ≫ ev.1 = (A ◁ q'.unop) ≫ (A ◁ q.unop) ≫ ev.1
    rw [unop_comp, MonoidalCategory.whiskerLeft_comp_assoc]

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

/-- The evaluation of internal derivations is `R`-linear in its first argument. -/
lemma derivationsEvaluation_isLinearEvaluation :
    IsLinearEvaluation (algebraModule i) (restrictedModule i X) (derivationsEvaluation i X) :=
  linearHomEvaluation_linear (algebraModule i) (restrictedModule i X) (derivationsι i X)

/-- The evaluation of internal derivations satisfies the Leibniz rule in its first argument. -/
lemma derivationsEvaluation_isLeibnizEvaluation :
    IsLeibnizEvaluation X (derivationsEvaluation i X) :=
  (leibniz_iff (derivationsι i X)).1 (derivationsι_leibniz i X)

variable {i X}

/-- The arrow `P ⟶ derivations i X` classifying an arrow `ev : A ⊗ P ⟶ X` that is `R`-linear and
satisfies the Leibniz rule in its first argument: the factorization `derivationsLift` of the
linear-map classifier `classifyLinearEvaluation` of `ev`. -/
def classifyDerivation {P : C} (ev : A ⊗ P ⟶ X)
    (hlin : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev)
    (hleib : IsLeibnizEvaluation X ev) : P ⟶ derivations i X :=
  derivationsLift (classifyLinearEvaluation (algebraModule i) (restrictedModule i X) ev hlin)
    (by rwa [classifyLinearEvaluation_evaluation])

/-- The classifier of `ev` has value `ev(x, q)` at `x : T ⟶ A` after substituting `q : T ⟶ P`. -/
lemma derivationValue_classifyDerivation {P T : C} (ev : A ⊗ P ⟶ X)
    (hlin : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev)
    (hleib : IsLeibnizEvaluation X ev) (q : T ⟶ P) (x : T ⟶ A) :
    derivationValue x (q ≫ classifyDerivation ev hlin hleib) = linearEvaluationValue ev x q := by
  rw [classifyDerivation, derivationValue_derivationsLift, classifyLinearEvaluation_value]

/-- Evaluating the classifier of `ev` recovers `ev`:
`(A ◁ classifyDerivation ev hlin hleib) ≫ derivationsEvaluation i X = ev`. -/
@[simp]
lemma whiskerLeft_classifyDerivation_derivationsEvaluation {P : C} (ev : A ⊗ P ⟶ X)
    (hlin : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev)
    (hleib : IsLeibnizEvaluation X ev) :
    (A ◁ classifyDerivation ev hlin hleib) ≫ derivationsEvaluation i X = ev := by
  rw [derivationsEvaluation, linearHomEvaluation, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, classifyDerivation, derivationsLift_ι]
  exact classifyLinearEvaluation_evaluation (algebraModule i) (restrictedModule i X) ev hlin

/-- Every family `d : P ⟶ derivations i X` classifies its own evaluation
`(A ◁ d) ≫ derivationsEvaluation i X`. -/
@[simp]
lemma classifyDerivation_whiskerLeft_derivationsEvaluation {P : C} (d : P ⟶ derivations i X) :
    classifyDerivation ((A ◁ d) ≫ derivationsEvaluation i X)
        ((derivationsEvaluation_isLinearEvaluation i X).whiskerLeft d)
        ((derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft d) = d := by
  apply derivations_ext
  intro T q x
  rw [derivationValue_classifyDerivation, linearEvaluationValue, lift_whiskerLeft_assoc]
  rfl

variable (i X)

/-- The representation of the presheaf `derivationFamilies i X` of `R`-derivation families by the
internal object `derivations i X`: the natural bijection between arrows `P ⟶ derivations i X` and
arrows `A ⊗ P ⟶ X` that are `R`-linear and satisfy the Leibniz rule in their first argument,
`d ↦ (A ◁ d) ≫ derivationsEvaluation i X`, with inverse `classifyDerivation`. -/
def derivationFamiliesRepresentableBy :
    (derivationFamilies i X).RepresentableBy (derivations i X) where
  homEquiv {P} :=
    { toFun d := ⟨(A ◁ d) ≫ derivationsEvaluation i X,
        (derivationsEvaluation_isLinearEvaluation i X).whiskerLeft d,
        (derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft d⟩
      invFun ev := classifyDerivation ev.1 ev.2.1 ev.2.2
      left_inv d := classifyDerivation_whiskerLeft_derivationsEvaluation d
      right_inv ev :=
        Subtype.ext (whiskerLeft_classifyDerivation_derivationsEvaluation _ _ _) }
  homEquiv_comp q d := Subtype.ext (by
    change (A ◁ (q ≫ d)) ≫ derivationsEvaluation i X =
      (A ◁ q) ≫ (A ◁ d) ≫ derivationsEvaluation i X
    rw [MonoidalCategory.whiskerLeft_comp_assoc])

/-- The bijection of `derivationFamiliesRepresentableBy` sends `d : P ⟶ derivations i X` to the
evaluation `(A ◁ d) ≫ derivationsEvaluation i X`. -/
@[simp]
lemma derivationFamiliesRepresentableBy_homEquiv_coe {P : C} (d : P ⟶ derivations i X) :
    ((derivationFamiliesRepresentableBy i X).homEquiv d).1 =
      (A ◁ d) ≫ derivationsEvaluation i X := rfl

end Families

end CategoryTheory.ModuleObjCat
