/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Tangent
public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomInterchange

/-!
# Vector fields for a pointed closed object

For a global point `zero : 𝟙_ C ⟶ D` in a Cartesian monoidal category with `D` closed, a
vector field is a section of `M^D ⟶ M`. Families with parameter `P` are maps `M ⊗ P ⟶ M^D`
over the first projection. They are equivalently maps `M ⊗ (D ⊗ P) ⟶ M` restricting to the
first projection at `zero`. If `M` is closed, they also correspond to maps `D ⊗ P ⟶ M^M`
restricting to the constant identity family. The internal object of vector fields exists
when the pullback of `(M^D)^M ⟶ M^M` at the identity point exists.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University Press, 2006, §I.8.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)

/-- A vector field on `M` for the pointed closed object `D` is a section of `M^D ⟶ M`. -/
abbrev VectorField (M : C) := {s : M ⟶ (ihom D).obj M // s ≫ (projection zero).app M = 𝟙 M}

/-- A `P`-parameterized vector field on `M` is a map `M ⊗ P ⟶ M^D` over `fst M P`. -/
abbrev FieldFamily (M P : C) :=
  {s : M ⊗ P ⟶ (ihom D).obj M // s ≫ (projection zero).app M = fst M P}

/-- An uncurried family of fields acts by a map `M ⊗ (D ⊗ P) ⟶ M` restricting to
`fst M P` when the `D` coordinate is `zero`. -/
abbrev FlowFamily (M P : C) :=
  {X : M ⊗ (D ⊗ P) ⟶ M // (M ◁ zeroAt zero P) ≫ X = fst M P}

/-- A family of infinitesimal transformations is a map `D ⊗ P ⟶ M^M` restricting at `zero`
to the family constantly equal to `id_M`. This definition does not require invertibility. -/
abbrev TransformationFamily (M P : C) [Closed M] :=
  {X : D ⊗ P ⟶ (ihom M).obj M // zeroAt zero P ≫ X = toUnit P ≫ MonoidalClosed.id M}

variable {M P : C}

/-- Change the parameters of a family of sections along `k : P' ⟶ P`. -/
def FieldFamily.reindex {P' : C} (k : P' ⟶ P) (s : FieldFamily zero M P) :
    FieldFamily zero M P' := ⟨M ◁ k ≫ s.1, by simp [s.2]⟩

/-- A field section is equivalent to the family it defines with terminal parameter, using
`fst M (𝟙_ C)` and the inverse right unitor to pass between `M ⊗ 𝟙_ C` and `M`. -/
def fieldUnitEquiv (M : C) : VectorField zero M ≃ FieldFamily zero M (𝟙_ C) where
  toFun s := ⟨fst _ _ ≫ s.1, by simp [s.2]⟩
  invFun s := ⟨(ρ_ M).inv ≫ s.1, by simp [s.2]⟩
  left_inv s := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by
    change fst M (𝟙_ C) ≫ (ρ_ M).inv ≫ s.1 = s.1
    simp [fst_def])

omit [Closed D] in
private theorem zeroAt_interchange (M P : C) :
    M ◁ zeroAt zero P ≫ (tensorInterchange D M).hom.app P = zeroAt zero (M ⊗ P) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [tensorInterchange, zeroAt]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [tensorInterchange, zeroAt]

/-- A family of sections is equivalently a family of maps `(m, d, p) ↦ X(m,d,p)` with
`X(m,zero,p) = m`. The forward map uncurries and swaps the first two factors; the inverse
swaps them back and curries. Only `D` needs to be closed. -/
def flowEquiv : FieldFamily zero M P ≃ FlowFamily zero M P :=
  (pathEquiv zero (fst M P)).trans <|
    ((tensorInterchange D M).app P).symm.homCongr (Iso.refl M) |>.subtypeEquiv (fun q ↦ by
      change (zeroAt zero (M ⊗ P) ≫ q = fst M P) ↔
        (M ◁ zeroAt zero P ≫ (tensorInterchange D M).hom.app P ≫ q ≫ 𝟙 M = fst M P)
      rw [Category.comp_id, ← Category.assoc, zeroAt_interchange])

/-- The uncurried action is obtained by interchanging the first two factors of `uncurry s`. -/
@[simp]
theorem flowEquiv_apply (s : FieldFamily zero M P) :
    (flowEquiv zero s).1 = (tensorInterchange D M).hom.app P ≫ uncurry s.1 := by
  change _ ≫ _ ≫ 𝟙 M = _
  rw [Category.comp_id]
  rfl

/-- Uncurried field families commute with reindexing along `k : P' ⟶ P`. -/
theorem flowEquiv_reindex {P' : C} (k : P' ⟶ P) (s : FieldFamily zero M P) :
    (flowEquiv zero (s.reindex zero k)).1 = M ◁ (D ◁ k) ≫ (flowEquiv zero s).1 := by
  simp only [flowEquiv_apply, FieldFamily.reindex, uncurry_natural_left]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun h ↦ h ≫ uncurry s.1) ((tensorInterchange D M).hom.naturality k).symm

private theorem uncurry_const_id [Closed M] (P : C) :
    uncurry (toUnit P ≫ MonoidalClosed.id M) = fst M P := by
  rw [← curry'_id, curry', uncurry_natural_left, uncurry_curry, Category.comp_id,
    whiskerLeft_toUnit_comp_rightUnitor_hom]

/-- If `M` is closed, currying in `M` identifies the uncurried normalized actions with
`D ⊗ P ⟶ M^M` taking `zero` to the identity family. The inverse uncurries in `M`. -/
def flowTransformationEquiv [Closed M] : FlowFamily zero M P ≃ TransformationFamily zero M P :=
  ((ihom.adjunction M).homEquiv (D ⊗ P) M).subtypeEquiv (fun q ↦ by
    change (M ◁ zeroAt zero P ≫ q = fst M P) ↔
      (zeroAt zero P ≫ curry q = toUnit P ≫ MonoidalClosed.id M)
    rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_curry, uncurry_const_id])

/-- The infinitesimal transformation of a family of sections is the curry in `M` of its
uncurried action. This gives an equivalence for closed `M` and `D`. -/
def transformationEquiv [Closed M] : FieldFamily zero M P ≃ TransformationFamily zero M P :=
  (flowEquiv zero).trans (flowTransformationEquiv zero)

/-- The transformation of a reindexed field is obtained by reindexing the transformation. -/
theorem transformationEquiv_reindex [Closed M] {P' : C} (k : P' ⟶ P)
    (s : FieldFamily zero M P) :
    (transformationEquiv zero (s.reindex zero k)).1 =
      D ◁ k ≫ (transformationEquiv zero s).1 := by
  change curry (flowEquiv zero (s.reindex zero k)).1 = D ◁ k ≫ curry (flowEquiv zero s).1
  rw [flowEquiv_reindex, curry_natural_left]

/-- Recovering a family of sections from an uncurried action commutes with parameter change. -/
theorem flowEquiv_symm_reindex {P' : C} (k : P' ⟶ P) (X : FlowFamily zero M P) :
    (flowEquiv (P := P') zero).symm ⟨M ◁ (D ◁ k) ≫ X.1, by
      rw [← Category.assoc, ← whiskerLeft_comp, zeroAt_natural, whiskerLeft_comp,
        Category.assoc, X.2, whiskerLeft_fst]⟩ =
      ((flowEquiv zero).symm X).reindex zero k := by
  apply (flowEquiv zero).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, flowEquiv_reindex, Equiv.apply_symm_apply]

/-- Recovering a family of sections from its transformation commutes with parameter change. -/
theorem transformationEquiv_symm_reindex [Closed M] {P' : C} (k : P' ⟶ P)
    (X : TransformationFamily zero M P) :
    (transformationEquiv (P := P') zero).symm ⟨D ◁ k ≫ X.1, by
      rw [← Category.assoc, zeroAt_natural, Category.assoc, X.2, comp_toUnit_assoc]⟩ =
      ((transformationEquiv zero).symm X).reindex zero k := by
  apply (transformationEquiv zero).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply, transformationEquiv_reindex, Equiv.apply_symm_apply]

/-- A section `M ⟶ M^D` is equivalently a map `M ⊗ D ⟶ M` restricting to `𝟙 M` at
`zero`. The forward map uncurries and swaps the factors, and the inverse swaps them back and
curries. Only `D` needs to be closed. -/
def fieldFlowEquiv (M : C) : VectorField zero M ≃
    {q : M ⊗ D ⟶ M // lift (𝟙 M) (toUnit M ≫ zero) ≫ q = 𝟙 M} :=
  (pathEquiv zero (𝟙 M)).trans <|
    ((β_ D M).homCongr (Iso.refl M)).subtypeEquiv (fun q ↦ by
      change (zeroAt zero M ≫ q = 𝟙 M) ↔
        (lift (𝟙 M) (toUnit M ≫ zero) ≫ (β_ D M).inv ≫ q ≫ 𝟙 M = 𝟙 M)
      rw [Category.comp_id, lift_braiding_inv_assoc, zeroAt])

/-- If `M` is also closed, a section `M ⟶ M^D` is equivalently a map `D ⟶ M^M`
whose value at `zero` is the identity point. This is `fieldFlowEquiv` followed by currying in
`M`; its inverse uncurries in `M` and recovers the section. -/
def fieldTransformationEquiv (M : C) [Closed M] : VectorField zero M ≃
    {X : D ⟶ (ihom M).obj M // zero ≫ X = MonoidalClosed.id M} :=
  (fieldFlowEquiv zero M).trans <|
    ((ihom.adjunction M).homEquiv D M).subtypeEquiv (fun q ↦ by
      change (lift (𝟙 M) (toUnit M ≫ zero) ≫ q = 𝟙 M) ↔
        (zero ≫ curry q = MonoidalClosed.id M)
      rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_curry,
        ← curry'_id, curry', uncurry_curry, Category.comp_id]
      have h : (ρ_ M).inv ≫ M ◁ zero = lift (𝟙 M) (toUnit M ≫ zero) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← h, Category.assoc, Iso.inv_comp_eq, Category.comp_id])

section Representability

variable (M : C) [Closed M]
  [HasPullback ((ihom M).map ((projection zero).app M)) (MonoidalClosed.id M)]

/-- For closed `M` and `D`, the internal object of vector fields is the chosen pullback
of `(M^D)^M ⟶ M^M` over the identity point `𝟙_ C ⟶ M^M`. -/
abbrev vectorFieldObject : C :=
  pullback ((ihom M).map ((projection zero).app M)) (MonoidalClosed.id M)

/-- Maps from `P` to the internal object of vector fields correspond to `P`-parameterized
families of sections. The forward map uncurries the first pullback projection; the inverse
pairs the curry with the unique map to `𝟙_ C`. -/
def vectorFieldObjectEquiv (P : C) : (P ⟶ vectorFieldObject zero M) ≃ FieldFamily zero M P where
  toFun q := ⟨uncurry (q ≫ pullback.fst _ _), by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc]
    rw [toUnit_unique (q ≫ pullback.snd _ _) (toUnit P), uncurry_const_id]⟩
  invFun s := pullback.lift (curry s.1) (toUnit P) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, s.2, uncurry_const_id])
  left_inv q := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd]
      exact toUnit_unique _ _
  right_inv s := by
    apply Subtype.ext
    change uncurry (pullback.lift (curry s.1) (toUnit P) _ ≫ pullback.fst _ _) = s.1
    rw [pullback.lift_fst, uncurry_curry]

/-- The representing equivalence commutes with precomposition on parameter objects. -/
theorem vectorFieldObjectEquiv_natural {P P' : C} (k : P' ⟶ P)
    (q : P ⟶ vectorFieldObject zero M) :
    vectorFieldObjectEquiv zero M P' (k ≫ q) =
      (vectorFieldObjectEquiv zero M P q).reindex zero k := by
  apply Subtype.ext
  change uncurry ((k ≫ q) ≫ pullback.fst _ _) = M ◁ k ≫ uncurry (q ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- The representing equivalence's inverse commutes with precomposition on parameter objects. -/
theorem vectorFieldObjectEquiv_symm_natural {P P' : C} (k : P' ⟶ P) (s : FieldFamily zero M P) :
    (vectorFieldObjectEquiv zero M P').symm (s.reindex zero k) =
      k ≫ (vectorFieldObjectEquiv zero M P).symm s := by
  apply (vectorFieldObjectEquiv zero M P').injective
  rw [Equiv.apply_symm_apply, vectorFieldObjectEquiv_natural, Equiv.apply_symm_apply]

end Representability

end CategoryTheory.PointedTangent
