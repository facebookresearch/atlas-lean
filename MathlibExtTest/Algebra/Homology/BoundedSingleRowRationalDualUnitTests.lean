/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedSingleRowActualUnit
public import MathlibExt.Algebra.Homology.TwoCellComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Tactic

/-!
# A finite rational dual complex and its original single-row unit

Use the opposite of rational modules, the two-cell zero-differential cochain
complex on the opposite rational line, and the ordinary additive coefficient
functor $\operatorname{Hom}(-,\mathbb Q)$. The rational line is projective, so its
opposite is injective. Extension by zero earns the finite complex's bound and
injective terms. The native single-row total comparison supplies the original
augmentation and its bounded right-derived unit. Multiplication by two is a
nonzero, nonidentity coefficient map on the actual Hom group.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace BoundedSingleRowRationalDual

abbrev V : ModuleCat ℚ := ModuleCat.of ℚ ℚ
abbrev C := (ModuleCat ℚ)ᵒᵖ
abbrev X : C := op V
abbrev F : C ⥤ AddCommGrpCat := preadditiveYoneda.obj V

/-- **Actual finite dual complex.** The native two-cell cochain complex has
opposite rational-line terms in degrees zero and one and zero differential.
All other integer terms are zero by the original extension by zero.

Source: derived here. -/
def K : CochainComplex C ℤ := TwoCell.cochain X 0

/-- **Actual original chain input.** Take the native op of the finite dual
cochain complex. The original single-row construction receives this chain
complex; its unop is compared with the original $K$ by the native counit.

Source: derived here. -/
def A : ChainComplex Cᵒᵖ ℤ := K.op

/-- **Projective rational line.** The line is a free rational module, so the
native module-category projective instance applies.

Source: derived here. -/
instance projectiveV : Projective V := by infer_instance

/-- **Injective opposite rational line.** Native projective/injective duality
provides injectivity in the actual opposite category.

Source: derived here. -/
instance injectiveX : Injective X := by infer_instance

/-- **Earned lower support of the finite cochain.** The native integer extension
vanishes below degree zero; no boundedness certificate is supplied.

Source: derived here. -/
lemma K_below : ∀ n : ℤ, n < 0 → IsZero (K.X n) := by
  intro n hn
  exact TwoCell.cochain_isZero X 0 n (by omega) (by omega)

/-- **The original op input has the same lower bound.** Taking op preserves
these actual zero terms.

Source: derived here. -/
lemma A_below : ∀ n : ℤ, n < 0 → IsZero (A.X n) := by
  intro n hn
  exact (K_below n hn).op

/-- **Actual injective finite terms.** The two original finite coordinates are
isomorphic to the injective opposite line, and the remaining terms are zero.

Source: derived here. -/
lemma K_injective : ∀ n : ℤ, Injective (K.X n) := by
  intro n
  by_cases h0 : n = 0
  · subst n
    exact Injective.of_iso
      ((TwoCell.constant X 0).extendXIso TwoCell.integerEmbedding
        (i := (0 : Fin 2)) (i' := (0 : ℤ)) rfl).symm inferInstance
  · by_cases h1 : n = 1
    · subst n
      exact Injective.of_iso
        ((TwoCell.constant X 0).extendXIso TwoCell.integerEmbedding
          (i := (1 : Fin 2)) (i' := (1 : ℤ)) rfl).symm inferInstance
    · exact (TwoCell.cochain_isZero X 0 n h0 h1).injective

/-- **The native double-unop counit.** The actual original chain's unop has
exactly the original finite cochain target, through the native complex counit.

Source: derived here. -/
def inputCounit : A.unop ≅ K :=
  (HomologicalComplex.unopEquivalence C (.down ℤ)).counitIso.app K

/-- **Injectivity on the actual unop input.** The component counit transports
the earned original finite injective terms to the actual original chain input.

Source: derived here. -/
lemma A_unop_injective : ∀ n : ℤ, Injective (A.unop.X n) := by
  intro n
  exact Injective.of_iso (HomologicalComplex.Hom.isoApp inputCounit n).symm (K_injective n)

/-- **Nonzero multiplication-two coefficient.** The source coefficient is the
opposite of multiplication by two on the actual rational line.

Source: derived here. -/
def two : X ⟶ X := (2 • (𝟙 V)).op

/-- **Nonzero raw source coefficient.** Evaluation at one distinguishes the
actual multiplication-two morphism from zero.

Source: derived here. -/
lemma two_ne_zero : two ≠ 0 := by
  intro h
  have h' := congrArg Quiver.Hom.unop h
  change (2 • (𝟙 V)) = 0 at h'
  have h1 := congrArg (fun t : V ⟶ V => t.hom (1 : ℚ)) h'
  norm_num at h1

/-- **Nonidentity raw source coefficient.** Multiplication by two differs from
the identity on the same rational line.

Source: derived here. -/
lemma two_ne_id : two ≠ 𝟙 X := by
  intro h
  have h' := congrArg Quiver.Hom.unop h
  change (2 • (𝟙 V)) = 𝟙 V at h'
  have h1 := congrArg (fun t : V ⟶ V => t.hom (1 : ℚ)) h'
  norm_num at h1

/-- **Nonzero coefficient in the ordinary Hom functor.** Evaluating the native
Hom-group coefficient at the identity returns multiplication by two itself.

Source: derived here. -/
lemma F_two_ne_zero : F.map two ≠ 0 := by
  intro h
  have h' := congrArg (fun t : F.obj X ⟶ F.obj X => t (𝟙 V)) h
  change (2 • (𝟙 V)) ≫ 𝟙 V = 0 at h'
  rw [Category.comp_id] at h'
  have h1 := congrArg (fun t : V ⟶ V => t.hom (1 : ℚ)) h'
  norm_num at h1

/-- **Nonidentity coefficient in the ordinary Hom functor.** Evaluation at the
same identity distinguishes the actual coefficient from the Hom-group identity.

Source: derived here. -/
lemma F_two_ne_id : F.map two ≠ 𝟙 (F.obj X) := by
  intro h
  have h' := congrArg (fun t : F.obj X ⟶ F.obj X => t (𝟙 V)) h
  change (2 • (𝟙 V)) ≫ 𝟙 V = 𝟙 V at h'
  rw [Category.comp_id] at h'
  have h1 := congrArg (fun t : V ⟶ V => t.hom (1 : ℚ)) h'
  norm_num at h1

universe wC wD
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} AddCommGrpCat]

/-- **Computed full original model.** The actual finite complex supplies the
bound and injective terms to the native original single-row unit comparison.
The two derived-category universes are independent.

Source: derived here. -/
def modelIso := HomologicalComplex₂.originalSingleRowRightDerivedPlusIso
  A 0 A_below A_unop_injective F

/-- **The exact original augmentation-unit equality.** This is a direct call
to the earned comparison for the actual original chain, with no supplied model
or unit-outcome assumption.

Source: derived here. -/
lemma model_unit :
    DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map
      (HomologicalComplex₂.originalSingleRowAugmentation A 0 A_below)) ≫ modelIso.hom =
        F.rightDerivedFunctorPlusUnit.app
          (HomologicalComplex₂.boundedOriginalProductTotalInputPlus 0 A A_below) :=
  HomologicalComplex₂.originalSingleRowRightDerivedPlusIso_unit
    A 0 A_below A_unop_injective F

/-- **The actual native unit is invertible.** The original single-row
augmentation is a computed isomorphism; its coefficient image and computed
model comparison therefore make the native unit an isomorphism.

Source: derived here. -/
instance nativeUnit_isIso : IsIso (F.rightDerivedFunctorPlusUnit.app
    (HomologicalComplex₂.boundedOriginalProductTotalInputPlus 0 A A_below)) := by
  rw [← model_unit]
  infer_instance

end BoundedSingleRowRationalDual
