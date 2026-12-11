/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModule

/-!
# Composition of whole internal linear-map families

For an internal ring in a braided Cartesian category, vector-first evaluations classify
composition and identity on the native linear-Hom objects. For modules `M,N,P`, composition needs
only the closed objects `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` and the
three defining equalizers for `(M,N)`, `(N,P)` and `(M,P)`. Identity needs only the three closed
objects for its source and its endomorphism equalizer.

Composition is associative, unital, compatible with every parameter substitution and additive
in each argument over any internal ring. For a commutative internal ring, it also commutes with
the pointwise scalar action in each argument. Each law assumes only the equalizers it involves;
no Cartesian closed structure or equalizers for unrelated objects are required. Under the native
inclusions, composition and identity are the restrictions of Mathlib's ambient
`MonoidalClosed.comp` and `MonoidalClosed.id`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

section Composable

variable {M N P : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]
  [HasEqualizer (lawLhs N P) (lawRhs N P)]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)` and
`(N,P)` exist. Families `f : A ⟶ linearHom M N` and `g : A ⟶ linearHom N P` define the evaluation
`M.X ⊗ A ⟶ P.X` sending `(x,a)` to `g(a)(f(a)(x))`. -/
def composeLinearEvaluation {A : C}
    (f : A ⟶ linearHom M N) (g : A ⟶ linearHom N P) : M.X ⊗ A ⟶ P.X :=
  lift (linearHomEvaluation M N f) (snd M.X A ≫ g) ≫ evaluation N P

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)` and
`(N,P)` exist. The value of `composeLinearEvaluation f g` at `x : T ⟶ M.X`, `a : T ⟶ A` is
`evaluationPoints N P (evaluationPoints M N x (a ≫ f)) (a ≫ g)`. -/
lemma composeLinearEvaluation_value {A T : C}
    (f : A ⟶ linearHom M N) (g : A ⟶ linearHom N P) (x : T ⟶ M.X) (a : T ⟶ A) :
    linearEvaluationValue (composeLinearEvaluation f g) x a =
      evaluationPoints N P (evaluationPoints M N x (a ≫ f)) (a ≫ g) := by
  simp only [linearEvaluationValue, composeLinearEvaluation, ← Category.assoc,
    comp_lift, lift_snd]
  rw [show lift x a ≫ linearHomEvaluation M N f = evaluationPoints M N x (a ≫ f) from
    linearEvaluationValue_linearHomEvaluation M N f x a]
  rfl

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)` and
`(N,P)` exist. The composition evaluation satisfies `ev(x + y,a) = ev(x,a) + ev(y,a)` and
`ev(r • x,a) = r • ev(x,a)` for every parameter object, scalar, vector and parameter. -/
lemma composeLinearEvaluation_linear {A : C}
    (f : A ⟶ linearHom M N) (g : A ⟶ linearHom N P) :
    IsLinearEvaluation M P (composeLinearEvaluation f g) where
  map_add x y a := by
    simp only [composeLinearEvaluation_value, evaluationPoints_add]
  map_smul r x a := by
    simp only [composeLinearEvaluation_value, evaluationPoints_smul]

variable (M N P) [HasEqualizer (lawLhs M P) (lawRhs M P)]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. The arrow `linearHom M N ⊗ linearHom N P ⟶ linearHom M P` classifies
composition, with the first map applied first and the second applied second. -/
def linearHomComposition : linearHom M N ⊗ linearHom N P ⟶ linearHom M P :=
  classifyLinearEvaluation M P (composeLinearEvaluation (fst _ _) (snd _ _))
    (composeLinearEvaluation_linear _ _)

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. For `q : T ⟶ linearHom M N ⊗ linearHom N P` and `x : T ⟶ M.X`,
evaluation of `q ≫ linearHomComposition M N P` is evaluation by `q ≫ snd` after `q ≫ fst`. -/
lemma linearHomComposition_value {T : C}
    (q : T ⟶ linearHom M N ⊗ linearHom N P) (x : T ⟶ M.X) :
    evaluationPoints M P x (q ≫ linearHomComposition M N P) =
      evaluationPoints N P (evaluationPoints M N x (q ≫ fst _ _)) (q ≫ snd _ _) := by
  rw [linearHomComposition, classifyLinearEvaluation_value, composeLinearEvaluation_value]

variable {M N P}

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. Composition of two families over `T` is the arrow
`lift f g ≫ linearHomComposition M N P : T ⟶ linearHom M P`. -/
def composeLinearFamily {T : C}
    (f : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) : T ⟶ linearHom M P :=
  lift f g ≫ linearHomComposition M N P

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. The value of `composeLinearFamily f g` at any `x : T ⟶ M.X` is
`evaluationPoints N P (evaluationPoints M N x f) g`. -/
lemma composeLinearFamily_value {T : C}
    (f : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) (x : T ⟶ M.X) :
    evaluationPoints M P x (composeLinearFamily f g) =
      evaluationPoints N P (evaluationPoints M N x f) g := by
  rw [composeLinearFamily, linearHomComposition_value, lift_fst, lift_snd]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. Composition commutes with every `q : T ⟶ A`:
`q ≫ composeLinearFamily f g = composeLinearFamily (q ≫ f) (q ≫ g)`. -/
lemma composeLinearFamily_reindex {A T : C}
    (q : T ⟶ A) (f : A ⟶ linearHom M N) (g : A ⟶ linearHom N P) :
    q ≫ composeLinearFamily f g = composeLinearFamily (q ≫ f) (q ≫ g) := by
  simp only [composeLinearFamily, ← Category.assoc, comp_lift]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. Composition preserves pointwise sums in its first argument:
`(f₁ + f₂) ≫ g = f₁ ≫ g + f₂ ≫ g` for families over the same parameter object `T`. -/
lemma composeLinearFamily_add_left {T : C}
    (f₁ f₂ : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) :
    composeLinearFamily (lift f₁ f₂ ≫ linearHomAdd M N) g =
      lift (composeLinearFamily f₁ g) (composeLinearFamily f₂ g) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro W q v
  rw [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc, comp_lift,
    linearHomAdd_pair_value, ← Category.assoc, comp_lift, linearHomAdd_pair_value,
    composeLinearFamily_reindex, composeLinearFamily_reindex, composeLinearFamily_value,
    composeLinearFamily_value, evaluationPoints_add]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. Composition preserves pointwise sums in its second argument:
`f ≫ (g₁ + g₂) = f ≫ g₁ + f ≫ g₂` for families over the same parameter object `T`. -/
lemma composeLinearFamily_add_right {T : C}
    (f : T ⟶ linearHom M N) (g₁ g₂ : T ⟶ linearHom N P) :
    composeLinearFamily f (lift g₁ g₂ ≫ linearHomAdd N P) =
      lift (composeLinearFamily f g₁) (composeLinearFamily f g₂) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro W q v
  rw [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc, comp_lift,
    linearHomAdd_pair_value, ← Category.assoc, comp_lift, linearHomAdd_pair_value,
    composeLinearFamily_reindex, composeLinearFamily_reindex, composeLinearFamily_value,
    composeLinearFamily_value]

variable (M N P)

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining equalizers for `(M,N)`,
`(N,P)` and `(M,P)` exist. Under the native inclusions, internal linear composition is the
restriction of Mathlib's ambient `MonoidalClosed.comp M.X N.X P.X`. -/
lemma linearHomComposition_linearHomι :
    linearHomComposition M N P ≫ linearHomι M P =
      (linearHomι M N ⊗ₘ linearHomι N P) ≫ MonoidalClosed.comp M.X N.X P.X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.comp, MonoidalClosed.uncurry_curry]
  change linearHomEvaluation M P (linearHomComposition M N P) =
    (M.X ◁ (linearHomι M N ⊗ₘ linearHomι N P)) ≫
      MonoidalClosed.compTranspose M.X N.X P.X
  rw [linearHomComposition, classifyLinearEvaluation_evaluation]
  unfold composeLinearEvaluation linearHomEvaluation evaluation MonoidalClosed.compTranspose
  simp only [lift_whiskerLeft_assoc]
  simp only [← Category.assoc]
  apply congrArg (fun k ↦ k ≫ (ihom.ev N.X).app P.X)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, whiskerRight_fst]
    simp only [← Category.assoc]
    apply congrArg (fun k ↦ k ≫ (ihom.ev M.X).app N.X)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

end Composable

section Associativity

variable {M N P Q : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [Closed P.X] [Closed (P.X ⊗ P.X)] [Closed (R ⊗ P.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]
  [HasEqualizer (lawLhs N P) (lawRhs N P)]
  [HasEqualizer (lawLhs P Q) (lawRhs P Q)]
  [HasEqualizer (lawLhs M P) (lawRhs M P)]
  [HasEqualizer (lawLhs N Q) (lawRhs N Q)]
  [HasEqualizer (lawLhs M Q) (lawRhs M Q)]

/-- For an internal ring `R` in a braided Cartesian category, suppose the objects
`X`, `X ⊗ X`, `R ⊗ X` are closed for `X = M.X,N.X,P.X`, and the defining equalizers for `(M,N)`,
`(N,P)`, `(P,Q)`, `(M,P)`, `(N,Q)` and `(M,Q)` exist. Composition of three complete families is
associative: `composeLinearFamily (composeLinearFamily f g) h` equals
`composeLinearFamily f (composeLinearFamily g h)` for any parameter object `T`. -/
lemma composeLinearFamily_assoc {T : C}
    (f : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) (h : T ⟶ linearHom P Q) :
    composeLinearFamily (composeLinearFamily f g) h =
      composeLinearFamily f (composeLinearFamily g h) := by
  apply evaluationPoints_ext M Q
  intro W q v
  simp only [composeLinearFamily_reindex, composeLinearFamily_value]

end Associativity

section Identity

variable (M : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M M) (lawRhs M M)]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M M` and `lawRhs M M`, the arrow
`𝟙_ C ⟶ linearHom M M` classifies `fst M.X (𝟙_ C) : M.X ⊗ 𝟙_ C ⟶ M.X`. -/
def linearHomIdentity : 𝟙_ C ⟶ linearHom M M :=
  classifyLinearEvaluation M M (fst _ _)
    { map_add := by intros; simp only [linearEvaluationValue, lift_fst]
      map_smul := by intros; simp only [linearEvaluationValue, lift_fst] }

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M M` and `lawRhs M M`, the identity classifier
has value `x` for every `x : T ⟶ M.X` and every `q : T ⟶ 𝟙_ C`. -/
lemma linearHomIdentity_value {T : C} (q : T ⟶ 𝟙_ C) (x : T ⟶ M.X) :
    evaluationPoints M M x (q ≫ linearHomIdentity M) = x := by
  rw [linearHomIdentity, classifyLinearEvaluation_value]
  exact lift_fst _ _

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and the defining equalizer for `(M,M)`, the native inclusion sends the linear
identity classifier to Mathlib's ambient `MonoidalClosed.id M.X`. -/
lemma linearHomIdentity_linearHomι :
    linearHomIdentity M ≫ linearHomι M M = MonoidalClosed.id M.X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left]
  change linearHomEvaluation M M (linearHomIdentity M) =
    MonoidalClosed.uncurry (MonoidalClosed.id M.X)
  rw [linearHomIdentity, classifyLinearEvaluation_evaluation, MonoidalClosed.id,
    MonoidalClosed.uncurry_curry]
  exact (rightUnitor_hom M.X).symm

end Identity

section LeftUnit

variable {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M M) (lawRhs M M)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and defining equalizers for `(M,M)` and `(M,N)`, the identity at `M` is a left
unit for complete families: `composeLinearFamily (toUnit T ≫ linearHomIdentity M) f = f`. -/
lemma composeLinearFamily_id_left {T : C} (f : T ⟶ linearHom M N) :
    composeLinearFamily (toUnit T ≫ linearHomIdentity M) f = f := by
  apply evaluationPoints_ext M N
  intro W q v
  simp only [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc,
    linearHomIdentity_value]

end LeftUnit

section RightUnit

variable {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]
  [HasEqualizer (lawLhs N N) (lawRhs N N)]

/-- For an internal ring `R` in a braided Cartesian category, suppose `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and defining equalizers for `(M,N)` and
`(N,N)` exist. The identity at `N` is a right unit:
`composeLinearFamily f (toUnit T ≫ linearHomIdentity N) = f`. -/
lemma composeLinearFamily_id_right {T : C} (f : T ⟶ linearHom M N) :
    composeLinearFamily f (toUnit T ≫ linearHomIdentity N) = f := by
  apply evaluationPoints_ext M N
  intro W q v
  simp only [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc,
    linearHomIdentity_value]

end RightUnit

section Commutative

variable {R' : C} [CommRingObj R'] {M N P : ModuleObjCat R'}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R' ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R' ⊗ N.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]
  [HasEqualizer (lawLhs N P) (lawRhs N P)]
  [HasEqualizer (lawLhs M P) (lawRhs M P)]

/-- For a commutative internal ring `R'` in a braided Cartesian category, suppose `M.X`,
`M.X ⊗ M.X`, `R' ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R' ⊗ N.X` are closed and defining equalizers for
`(M,N)`, `(N,P)` and `(M,P)` exist. Composition commutes with the pointwise action in its first
argument: `(c • f) ≫ g = c • (f ≫ g)` for every parameter-dependent scalar `c : T ⟶ R'`. -/
lemma composeLinearFamily_smul_left {T : C} (c : T ⟶ R')
    (f : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) :
    composeLinearFamily (lift c f ≫ linearHomSMul M N) g =
      lift c (composeLinearFamily f g) ≫ linearHomSMul M P := by
  apply evaluationPoints_ext M P
  intro W q v
  rw [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc, comp_lift,
    linearHomSMul_pair_value, ← Category.assoc, comp_lift, linearHomSMul_pair_value,
    composeLinearFamily_reindex, composeLinearFamily_value, evaluationPoints_smul]

/-- For a commutative internal ring `R'` in a braided Cartesian category, suppose `M.X`,
`M.X ⊗ M.X`, `R' ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R' ⊗ N.X` are closed and defining equalizers for
`(M,N)`, `(N,P)` and `(M,P)` exist. Composition commutes with the pointwise action in its second
argument: `f ≫ (c • g) = c • (f ≫ g)` for every parameter-dependent scalar `c : T ⟶ R'`. -/
lemma composeLinearFamily_smul_right {T : C} (c : T ⟶ R')
    (f : T ⟶ linearHom M N) (g : T ⟶ linearHom N P) :
    composeLinearFamily f (lift c g ≫ linearHomSMul N P) =
      lift c (composeLinearFamily f g) ≫ linearHomSMul M P := by
  apply evaluationPoints_ext M P
  intro W q v
  rw [composeLinearFamily_reindex, composeLinearFamily_value, ← Category.assoc, comp_lift,
    linearHomSMul_pair_value, ← Category.assoc, comp_lift, linearHomSMul_pair_value,
    composeLinearFamily_reindex, composeLinearFamily_value]

end Commutative

end CategoryTheory.ModuleObjCat
