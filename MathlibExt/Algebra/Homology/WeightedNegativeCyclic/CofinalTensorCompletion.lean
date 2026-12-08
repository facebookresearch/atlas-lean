/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageCompletion
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalIndexNaturality
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalUAdicTails
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorColumnCoefficients
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCompletionCoefficients

/-!
# Tensor maps to cofinal negative-cyclic completion

For any coefficient module U, the canonical completed tensor map to a
normalized target model gives a map to its cofinal column homotopy limit.
The tensor images of the finite columns are isomorphic to the target
columns for every U. Their homotopy limits are therefore isomorphic,
without identifying tensoring a homotopy limit with that homotopy limit.

The mapped-column completion map agrees with the completed tensor map
followed by target completion. This gives all finite quotient values and
maps into the cofinally indexed u-adic kernels without assuming flatness.
Finite projectivity gives a quasi-isomorphism by the completed
tensor isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalTensorCompletion

variable {R : Type u} [CommRing R] (U : ModuleCat.{u} R)
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (N : NegativeCyclicModel (TensorCoefficients.graded U G) p)
  (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

local notation "F" => (ModuleCat.tensorBifunctorAt R).obj U
local notation "FC" => F.mapHomologicalComplex (.up ℤ)

def towerIso :
    CofinalColumnLimit.tower M ι ⋙ FC ≅ CofinalColumnLimit.tower N ι :=
  Functor.isoWhiskerLeft ι (TensorColumnCoefficients.towerIso U M N)

def columnHolimIso :
    CofinalFunctorImageCompletion.holim F M ι ≅ CofinalHomotopyCompletion.holim N ι :=
  (CochainComplex.sequentialHomotopyLimitFunctor).mapIso (towerIso U M N ι)

def columnHolimMap :
    CofinalFunctorImageCompletion.holim F M ι ⟶ CofinalHomotopyCompletion.holim N ι :=
  CochainComplex.sequentialHomotopyLimitMap (towerIso U M N ι).hom

@[simp]
theorem columnHolimIso_hom : (columnHolimIso U M N ι).hom = columnHolimMap U M N ι := rfl

def strictComparison : FC.obj M.complex ⟶ limit (CofinalColumnLimit.tower N ι) :=
  TensorCoefficients.comparison U M N ≫ (CofinalColumnLimit.strictIso N ι).hom

def comparison : FC.obj M.complex ⟶ CofinalHomotopyCompletion.holim N ι :=
  TensorCoefficients.comparison U M N ≫ CofinalHomotopyCompletion.comparison N ι

/-- The finite tensor isomorphisms determine the strict cofinal limit map. -/
@[reassoc]
theorem strict_image_comparison :
    CofinalFunctorImageCompletion.strictMap F M ι ≫ limMap (towerIso U M N ι).hom =
      strictComparison U M N ι := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc,
    CofinalFunctorImageCompletion.strictMap_projection,
    strictComparison, Category.assoc, CofinalColumnLimit.strictIso_hom_π]
  exact TensorColumnCoefficients.projection_naturality U M N
    (CofinalColumnLimit.width ι n)

/-- No completed product preservation is needed for this comparison square. -/
@[reassoc]
theorem image_comparison :
    CofinalFunctorImageCompletion.comparison F M ι ≫ columnHolimMap U M N ι =
      comparison U M N ι := by
  simp only [CofinalFunctorImageCompletion.comparison, columnHolimMap, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, strict_image_comparison]
  rw [strictComparison, Category.assoc]
  rfl

@[reassoc]
theorem comparison_first_projection (q : ℤ) (n : ℕ) :
    (comparison U M N ι).f q ≫
        CochainComplex.sequentialHomotopyLimitFirst (CofinalColumnLimit.tower N ι) q ≫
        (Pi.π (fun k : ℕ => (CofinalColumnLimit.tower N ι).obj (op k)) n).f q =
      (FC.map (FiniteColumns.projection M (CofinalColumnLimit.width ι (op n))) ≫
        (TensorColumnCoefficients.stageIso U M N (CofinalColumnLimit.width ι (op n))).hom).f q := by
  rw [comparison, HomologicalComplex.comp_f, Category.assoc,
    CofinalHomotopyCompletion.comparison_first_projection]
  exact congrArg (fun f => f.f q)
    (TensorColumnCoefficients.projection_naturality U M N
      (CofinalColumnLimit.width ι (op n))).symm

@[reassoc]
theorem comparison_second (q : ℤ) :
    (comparison U M N ι).f q ≫
        CochainComplex.sequentialHomotopyLimitSecond (CofinalColumnLimit.tower N ι) q = 0 := by
  rw [comparison, HomologicalComplex.comp_f, Category.assoc,
    CofinalHomotopyCompletion.comparison_second, comp_zero]

def tailMap (n : ℕᵒᵖ) :
    FC.obj (ColumnTails.tail M (CofinalColumnLimit.width ι n)) ⟶
      CofinalUAdicTails.limitTail N ι n :=
  kernel.lift (limit.π (CofinalColumnLimit.tower N ι) n)
    (FC.map (ColumnTails.inclusion M (CofinalColumnLimit.width ι n)) ≫
      strictComparison U M N ι) (by
        rw [Category.assoc, strictComparison, Category.assoc,
          CofinalColumnLimit.strictIso_hom_π,
          ← TensorColumnCoefficients.projection_naturality, ← Category.assoc,
          ← FC.map_comp, ColumnTails.inclusion_projection, FC.map_zero, zero_comp])

@[reassoc (attr := simp)]
theorem tailMap_inclusion (n : ℕᵒᵖ) :
    tailMap U M N ι n ≫ kernel.ι (limit.π (CofinalColumnLimit.tower N ι) n) =
      FC.map (ColumnTails.inclusion M (CofinalColumnLimit.width ι n)) ≫
        strictComparison U M N ι :=
  kernel.lift_ι _ _ _

def limitTailBonding {H : GradedMixed R} (P : NegativeCyclicModel H p)
    (κ : ℕᵒᵖ ⥤ ℕᵒᵖ) [κ.Initial] {n m : ℕᵒᵖ} (a : n ⟶ m) :
    CofinalUAdicTails.limitTail P κ n ⟶ CofinalUAdicTails.limitTail P κ m :=
  kernel.map _ _ (𝟙 _) ((CofinalColumnLimit.tower P κ).map a) (by
    simpa only [Category.id_comp] using limit.w (CofinalColumnLimit.tower P κ) a)

@[reassoc]
theorem tailMap_bonding {n m : ℕᵒᵖ} (a : n ⟶ m) :
    tailMap U M N ι n ≫ limitTailBonding N ι a =
      FC.map (ColumnTails.tailBonding M (leOfHom (ι.map a).unop)) ≫
        tailMap U M N ι m := by
  apply (cancel_mono (kernel.ι (limit.π (CofinalColumnLimit.tower N ι) m))).1
  rw [Category.assoc, limitTailBonding, kernel.map, kernel.lift_ι, Category.comp_id,
    tailMap_inclusion,
    Category.assoc, tailMap_inclusion, ← Category.assoc, ← FC.map_comp,
    ColumnTails.tailBonding_inclusion]

variable {κ : ℕᵒᵖ ⥤ ℕᵒᵖ} [κ.Initial] (a : ι ⟶ κ)

@[reassoc]
theorem comparison_index :
    comparison U M N ι ≫ CofinalIndexNaturality.map N a = comparison U M N κ := by
  rw [comparison, Category.assoc, CofinalIndexNaturality.comparison_naturality]
  rfl

section FiniteProjective

variable [Module.Finite R U] [Module.Projective R U]

instance comparison_quasiIso : QuasiIso (comparison U M N ι) := by
  dsimp only [comparison]
  infer_instance

def homologyIso (q : ℤ) :
    (FC.obj M.complex).homology q ≅ (CofinalHomotopyCompletion.holim N ι).homology q :=
  asIso (homologyMap (comparison U M N ι) q)

end FiniteProjective

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalTensorCompletion
