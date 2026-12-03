/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleArithmetic

/-!
# Pointwise module structures on internal linear Hom

In a braided Cartesian category, the existing equalizer of the addition and scalar-linearity
laws carries pointwise addition and negation over any internal ring. For a commutative internal
ring, it also carries the target scalar action `(r • f)(x) = r • f(x)`. These operations are
classified through the original equalizer; its carrier, inclusion and vector-first evaluation
are unchanged. For fixed modules `M,N`, only `M.X`, `M.X ⊗ M.X` and `R ⊗ M.X` must be closed,
and only the defining equalizer is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C}

section Additive

variable [RingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the zero arrow
`𝟙_ C ⟶ linearHom M N` classifies the zero evaluation `M.X ⊗ 𝟙_ C ⟶ N.X`. -/
def linearHomZero : 𝟙_ C ⟶ linearHom M N :=
  classifyLinearEvaluation M N 0 (IsLinearEvaluation.zero M N _)

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, addition on `linearHom M N` classifies the
sum of the evaluations of its two projections: `(f + g)(x) = f(x) + g(x)`. -/
def linearHomAdd : linearHom M N ⊗ linearHom M N ⟶ linearHom M N :=
  classifyLinearEvaluation M N
    (linearHomEvaluation M N (fst _ _) + linearHomEvaluation M N (snd _ _))
    ((linearHomEvaluation_linear M N _).add (linearHomEvaluation_linear M N _))

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, negation on `linearHom M N` classifies the
negative of its universal evaluation: `(-f)(x) = -f(x)`. -/
def linearHomNeg : linearHom M N ⟶ linearHom M N :=
  classifyLinearEvaluation M N (-linearHomEvaluation M N (𝟙 _))
    (linearHomEvaluation_linear M N _).neg

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, evaluation of the zero
classifier is zero for every vector `x : T ⟶ M.X` and every `q : T ⟶ 𝟙_ C`. -/
lemma linearHomZero_value {T : C} (q : T ⟶ 𝟙_ C) (x : T ⟶ M.X) :
    evaluationPoints M N x (q ≫ linearHomZero M N) = 0 := by
  rw [linearHomZero, classifyLinearEvaluation_value, linearEvaluationValue_zero]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the addition classifier
evaluates a pair `q : T ⟶ linearHom M N ⊗ linearHom M N` to the sum of the evaluations of `q ≫ fst`
and `q ≫ snd`, at the same vector `x : T ⟶ M.X`. -/
lemma linearHomAdd_value {T : C} (q : T ⟶ linearHom M N ⊗ linearHom M N) (x : T ⟶ M.X) :
    evaluationPoints M N x (q ≫ linearHomAdd M N) =
      evaluationPoints M N x (q ≫ fst _ _) + evaluationPoints M N x (q ≫ snd _ _) := by
  rw [linearHomAdd, classifyLinearEvaluation_value, linearEvaluationValue_add,
    linearEvaluationValue_linearHomEvaluation, linearEvaluationValue_linearHomEvaluation]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the sum classifier satisfies
`evaluationPoints M N x (lift f g ≫ linearHomAdd M N)` equal to
`evaluationPoints M N x f + evaluationPoints M N x g` for every parameter object `T`. -/
lemma linearHomAdd_pair_value {T : C} (f g : T ⟶ linearHom M N) (x : T ⟶ M.X) :
    evaluationPoints M N x (lift f g ≫ linearHomAdd M N) =
      evaluationPoints M N x f + evaluationPoints M N x g := by
  rw [linearHomAdd_value, lift_fst, lift_snd]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the negation classifier
satisfies `evaluationPoints M N x (f ≫ linearHomNeg M N) = -evaluationPoints M N x f` for every
parameter object `T`. -/
lemma linearHomNeg_value {T : C} (f : T ⟶ linearHom M N) (x : T ⟶ M.X) :
    evaluationPoints M N x (f ≫ linearHomNeg M N) = -evaluationPoints M N x f := by
  rw [linearHomNeg, classifyLinearEvaluation_value, linearEvaluationValue_neg,
    linearEvaluationValue_linearHomEvaluation, Category.comp_id]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the whole vector-first evaluation of the
zero classifier is the zero arrow `M.X ⊗ 𝟙_ C ⟶ N.X`. -/
lemma linearHomEvaluation_linearHomZero :
    linearHomEvaluation M N (linearHomZero M N) = 0 :=
  classifyLinearEvaluation_evaluation M N _ _

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the whole vector-first evaluation of the
addition classifier is the pointwise sum of the evaluations of the two projections
`linearHom M N ⊗ linearHom M N ⟶ linearHom M N`. -/
lemma linearHomEvaluation_linearHomAdd :
    linearHomEvaluation M N (linearHomAdd M N) =
      linearHomEvaluation M N (fst _ _) + linearHomEvaluation M N (snd _ _) :=
  classifyLinearEvaluation_evaluation M N _ _

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the whole vector-first evaluation of the
negation classifier is the pointwise negative of the universal evaluation
`linearHomEvaluation M N (𝟙 (linearHom M N))`. -/
lemma linearHomEvaluation_linearHomNeg :
    linearHomEvaluation M N (linearHomNeg M N) = -linearHomEvaluation M N (𝟙 _) :=
  classifyLinearEvaluation_evaluation M N _ _

/-- For an internal ring `R` and modules `M,N` in a braided Cartesian category, with `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, zero on the left is
an additive unit: `linearHomZero M N ▷ linearHom M N ≫ linearHomAdd M N = (λ_ _).hom`. -/
lemma linearHomZero_add :
    linearHomZero M N ▷ linearHom M N ≫ linearHomAdd M N = (λ_ (linearHom M N)).hom := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, linearHomAdd_value]
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom]
  rw [← Category.assoc, linearHomZero_value, zero_add]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, zero on the right is an additive unit:
`linearHom M N ◁ linearHomZero M N ≫ linearHomAdd M N = (ρ_ _).hom`. -/
lemma linearHomAdd_zero :
    linearHom M N ◁ linearHomZero M N ≫ linearHomAdd M N = (ρ_ (linearHom M N)).hom := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, linearHomAdd_value]
  simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_hom]
  rw [← Category.assoc, linearHomZero_value, add_zero]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, pointwise addition on the native
linear-Hom carrier is associative with the Cartesian associator `α_`. -/
lemma linearHomAdd_assoc :
    linearHomAdd M N ▷ linearHom M N ≫ linearHomAdd M N =
      (α_ (linearHom M N) (linearHom M N) (linearHom M N)).hom ≫
        (linearHom M N ◁ linearHomAdd M N) ≫ linearHomAdd M N := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, linearHomAdd_value]
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
    whiskerLeft_snd, associator_hom_fst]
  simp only [← Category.assoc, linearHomAdd_value]
  simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
  exact add_assoc _ _ _

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, pointwise negation is a left additive
inverse: `lift (linearHomNeg M N) (𝟙 _) ≫ linearHomAdd M N = toUnit _ ≫ zero`. -/
lemma linearHomNeg_add :
    lift (linearHomNeg M N) (𝟙 _) ≫ linearHomAdd M N =
      toUnit _ ≫ linearHomZero M N := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, comp_lift, Category.comp_id, linearHomAdd_pair_value,
    linearHomNeg_value, linearHomZero_value, neg_add_cancel]

/-- For an internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X`
closed and an equalizer of `lawLhs M N` and `lawRhs M N`, pointwise negation is a right additive
inverse: `lift (𝟙 _) (linearHomNeg M N) ≫ linearHomAdd M N = toUnit _ ≫ zero`. -/
lemma linearHomAdd_neg :
    lift (𝟙 _) (linearHomNeg M N) ≫ linearHomAdd M N =
      toUnit _ ≫ linearHomZero M N := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, comp_lift, Category.comp_id, linearHomAdd_pair_value,
    linearHomNeg_value, linearHomZero_value, add_neg_cancel]

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the native linear-Hom carrier is
an additive group object. Its zero, addition and negation are `linearHomZero`, `linearHomAdd` and
`linearHomNeg`. They satisfy both unit laws, associativity and both additive inverse laws. -/
@[reducible]
def linearHomAddGrpObj : AddGrpObj (linearHom M N) where
  zero := linearHomZero M N
  add := linearHomAdd M N
  neg := linearHomNeg M N
  zero_add := linearHomZero_add M N
  add_zero := linearHomAdd_zero M N
  add_assoc := linearHomAdd_assoc M N
  left_neg := linearHomNeg_add M N
  right_neg := linearHomAdd_neg M N

/-- For internal `R`-modules `M,N` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the pointwise additive group on
`linearHom M N` is commutative: `(β_ _ _).hom ≫ linearHomAdd M N = linearHomAdd M N`. -/
lemma linearHomIsCommAddMonObj :
    letI := linearHomAddGrpObj M N
    IsCommAddMonObj (linearHom M N) := by
  let := linearHomAddGrpObj M N
  constructor
  apply evaluationPoints_ext M N
  intro T q x
  change evaluationPoints M N x (q ≫ (β_ _ _).hom ≫ linearHomAdd M N) =
    evaluationPoints M N x (q ≫ linearHomAdd M N)
  simp only [← Category.assoc, linearHomAdd_value]
  simp only [Category.assoc, braiding_hom_fst, braiding_hom_snd]
  exact add_comm _ _

end Additive

section Scalar

variable [CommRingObj R] (M N : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M N) (lawRhs M N)]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, scalar multiplication on
`linearHom M N` classifies `(r • f)(x) = r • f(x)`. The scalar is the projection from the full
parameter `R ⊗ linearHom M N`. Commutativity ensures the result remains linear in `x`. -/
def linearHomSMul : R ⊗ linearHom M N ⟶ linearHom M N :=
  classifyLinearEvaluation M N
    ((snd M.X (R ⊗ linearHom M N) ≫ fst _ _) • linearHomEvaluation M N (snd _ _))
    ((linearHomEvaluation_linear M N _).smul (fst _ _))

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the whole vector-first
evaluation of the scalar classifier is the scalar projection, read on the parameter factor, times
the evaluation of the linear-map projection. -/
lemma linearHomEvaluation_linearHomSMul :
    linearHomEvaluation M N (linearHomSMul M N) =
      (snd M.X (R ⊗ linearHom M N) ≫ fst _ _) • linearHomEvaluation M N (snd _ _) :=
  classifyLinearEvaluation_evaluation M N _ _

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, evaluation of
`q ≫ linearHomSMul M N` is `(q ≫ fst) • evaluationPoints M N x (q ≫ snd)` for every
`q : T ⟶ R ⊗ linearHom M N`. -/
lemma linearHomSMul_value {T : C} (q : T ⟶ R ⊗ linearHom M N) (x : T ⟶ M.X) :
    evaluationPoints M N x (q ≫ linearHomSMul M N) =
      (q ≫ fst _ _) • evaluationPoints M N x (q ≫ snd _ _) := by
  rw [linearHomSMul, classifyLinearEvaluation_value, linearEvaluationValue_smul,
    linearEvaluationValue_linearHomEvaluation]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, evaluation satisfies
`evaluationPoints M N x (lift c f ≫ linearHomSMul M N) = c • evaluationPoints M N x f` for every
parameter-dependent scalar `c : T ⟶ R` and linear family `f`. -/
lemma linearHomSMul_pair_value {T : C} (c : T ⟶ R) (f : T ⟶ linearHom M N) (x : T ⟶ M.X) :
    evaluationPoints M N x (lift c f ≫ linearHomSMul M N) = c • evaluationPoints M N x f := by
  rw [linearHomSMul_value, lift_fst, lift_snd]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the unit scalar acts trivially:
`η[R] ▷ linearHom M N ≫ linearHomSMul M N = (λ_ _).hom`. -/
lemma linearHomOne_smul :
    η[R] ▷ linearHom M N ≫ linearHomSMul M N = (λ_ (linearHom M N)).hom := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, linearHomSMul_value]
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_hom]
  rw [← Category.assoc]
  have h : (q ≫ fst (𝟙_ C) (linearHom M N)) ≫ η[R] = (1 : T ⟶ R) := by
    rw [Hom.one_def]
    exact congrArg (fun k ↦ k ≫ η[R]) (toUnit_unique _ _)
  rw [h, one_smul]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the pointwise action is
associative: `μ[R] ▷ _ ≫ smul = α_.hom ≫ (R ◁ smul) ≫ smul`. -/
lemma linearHomMul_smul :
    μ[R] ▷ linearHom M N ≫ linearHomSMul M N =
      (α_ R R (linearHom M N)).hom ≫ (R ◁ linearHomSMul M N) ≫ linearHomSMul M N := by
  apply evaluationPoints_ext M N
  intro T q x
  simp only [← Category.assoc, linearHomSMul_value]
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst,
    whiskerLeft_snd, associator_hom_fst]
  simp only [← Category.assoc, linearHomSMul_value]
  simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]
  have hmul : q ≫ fst (R ⊗ R) (linearHom M N) ≫ μ[R] =
      (q ≫ fst (R ⊗ R) (linearHom M N) ≫ fst R R) *
        (q ≫ fst (R ⊗ R) (linearHom M N) ≫ snd R R) := by
    simp only [Hom.mul_def, ← Category.assoc, lift_comp_fst_snd]
  rw [hmul, mul_smul]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the pointwise scalar arrow
`linearHomSMul M N` gives a native unital associative action on the unchanged linear-Hom carrier. -/
@[reducible]
def linearHomModObj : ModObj R (linearHom M N) where
  smul := linearHomSMul M N
  one_smul := linearHomOne_smul M N
  mul_smul := linearHomMul_smul M N

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the pointwise action distributes
over pointwise addition: `c • (f + g) = c • f + c • g` for every parameter-dependent scalar
`c : T ⟶ R` and families `f g : T ⟶ linearHom M N`. -/
lemma linearHomSMul_add {T : C} (c : T ⟶ R) (f g : T ⟶ linearHom M N) :
    lift c (lift f g ≫ linearHomAdd M N) ≫ linearHomSMul M N =
      lift (lift c f ≫ linearHomSMul M N) (lift c g ≫ linearHomSMul M N) ≫
        linearHomAdd M N := by
  apply evaluationPoints_ext M N
  intro W q v
  simp only [← Category.assoc, comp_lift, linearHomSMul_pair_value, linearHomAdd_pair_value]
  exact smul_add (q ≫ c) _ _

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, pointwise scalar addition
distributes over the action: `(c + d) • f = c • f + d • f` for every parameter-dependent
`c d : T ⟶ R` and family `f`. -/
lemma linearHomAdd_smul {T : C} (c d : T ⟶ R) (f : T ⟶ linearHom M N) :
    lift (lift c d ≫ σ[R]) f ≫ linearHomSMul M N =
      lift (lift c f ≫ linearHomSMul M N) (lift d f ≫ linearHomSMul M N) ≫
        linearHomAdd M N := by
  apply evaluationPoints_ext M N
  intro W q v
  simp only [← Category.assoc, comp_lift, linearHomSMul_pair_value, linearHomAdd_pair_value]
  rw [← CategoryTheory.Hom.add_def]
  exact add_smul (q ≫ c) (q ≫ d) _

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X` closed and the equalizer of `lawLhs M N` and `lawRhs M N`,
`linearHom M N` is an internal `R`-module. Its zero, addition, negation and action are
`linearHomZero M N`, `linearHomAdd M N`, `linearHomNeg M N` and `linearHomSMul M N`.
The action is unital, associative, and satisfies `r • (f + g) = r • f + r • g` and
`(r + s) • f = r • f + s • f` for every parameter object. Its carrier is the original equalizer. -/
def linearHomModule : ModuleObjCat R :=
  letI := linearHomAddGrpObj M N
  letI := linearHomModObj M N
  { X := linearHom M N
    moduleObj :=
      { toAddGrpObj := inferInstance
        toIsCommAddMonObj := linearHomIsCommAddMonObj M N
        toModObj := inferInstance
        smul_add := by
          apply (smul_add_iff R (linearHom M N)).mpr
          intro T c f g
          exact linearHomSMul_add M N c f g
        add_smul := by
          apply (add_smul_iff R (linearHom M N)).mpr
          intro T c d f
          exact linearHomAdd_smul M N c d f } }

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the pointwise linear-Hom module
has carrier exactly the native equalizer `linearHom M N`. -/
lemma linearHomModule_X : (linearHomModule M N).X = linearHom M N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the zero of the pointwise
linear-Hom module is the classified zero arrow `linearHomZero M N`. -/
lemma linearHomModule_zero :
    (linearHomModule M N).moduleObj.toAddGrpObj.zero = linearHomZero M N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the addition of the pointwise
linear-Hom module is the classified sum `linearHomAdd M N`. -/
lemma linearHomModule_add :
    (linearHomModule M N).moduleObj.toAddGrpObj.add = linearHomAdd M N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the negation of the pointwise
linear-Hom module is the classified negative `linearHomNeg M N`. -/
lemma linearHomModule_neg :
    (linearHomModule M N).moduleObj.toAddGrpObj.neg = linearHomNeg M N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the action of the pointwise
linear-Hom module is the classified scalar arrow `linearHomSMul M N`. -/
lemma linearHomModule_smul :
    (linearHomModule M N).moduleObj.toModObj.smul = linearHomSMul M N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, the zero generalized point
`0 : T ⟶ (linearHomModule M N).X` evaluates to zero at every vector:
`evaluationPoints M N x 0 = 0`. -/
lemma evaluationPoints_linearHomModule_zero {T : C} (x : T ⟶ M.X) :
    evaluationPoints M N x (0 : T ⟶ (linearHomModule M N).X) = 0 :=
  linearHomZero_value M N (toUnit T) x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, sums of generalized points of
`linearHomModule M N` evaluate pointwise:
`evaluationPoints M N x (φ + ψ) = evaluationPoints M N x φ + evaluationPoints M N x ψ`. -/
lemma evaluationPoints_linearHomModule_add {T : C} (φ ψ : T ⟶ (linearHomModule M N).X)
    (x : T ⟶ M.X) :
    evaluationPoints M N x (φ + ψ) = evaluationPoints M N x φ + evaluationPoints M N x ψ :=
  linearHomAdd_pair_value M N φ ψ x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, negatives of generalized points
of `linearHomModule M N` evaluate pointwise:
`evaluationPoints M N x (-φ) = -evaluationPoints M N x φ`. -/
lemma evaluationPoints_linearHomModule_neg {T : C} (φ : T ⟶ (linearHomModule M N).X)
    (x : T ⟶ M.X) :
    evaluationPoints M N x (-φ) = -evaluationPoints M N x φ :=
  linearHomNeg_value M N φ x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M N` and `lawRhs M N`, scalar multiples of generalized
points of `linearHomModule M N` evaluate pointwise:
`evaluationPoints M N x (c • φ) = c • evaluationPoints M N x φ` for every `c : T ⟶ R`. -/
lemma evaluationPoints_linearHomModule_smul {T : C} (c : T ⟶ R)
    (φ : T ⟶ (linearHomModule M N).X) (x : T ⟶ M.X) :
    evaluationPoints M N x (c • φ) = c • evaluationPoints M N x φ :=
  linearHomSMul_pair_value M N c φ x

end Scalar

end CategoryTheory.ModuleObjCat
