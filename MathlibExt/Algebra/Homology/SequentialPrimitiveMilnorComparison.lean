/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleSequentialRoosEpimorphism
public import MathlibExt.Algebra.Homology.SequentialPrimitiveLimitClass
public import MathlibExt.Algebra.Homology.SequentialMilnor

/-!
# The original cycle-choice class and the positive Milnor connecting map

The actual finite primitive family is assembled in the chosen product complex.
Its image under identity minus shift is the cycle-valued choice discrepancy.
The native connecting-map formula identifies its class with the original limit
cycle, determining the sign. The existing product-homology and cokernel charts
then identify the descended choice obstruction with the Milnor left arrow.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialPrimitiveMilnorComparison

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U W : C}

local instance towerHasLimit : HasLimit T :=
  hasLimit_of_sequential_product_and_kernel T

local notation "P" => sequentialProduct T
local notation "H" i => homologyFunctor C (.up ℤ) i

/-- This is the original native cycle-to-homology transformation of the tower. -/
def cycleHomologyTransformation : SequentialPrimitiveDefect.cycleTower T n ⟶ T ⋙ H n where
  app m := (T.obj m).homologyπ n
  naturality {a b} f := (homologyπ_naturality (T.map f) n).symm

/-- The native evaluated product, with its ORIGINAL degree projections. -/
def degreeIso : P.X n ≅ ∏ᶜ (fun m : ℕ => (T.obj (op m)).X n) :=
  PreservesProduct.iso (HomologicalComplex.eval C (.up ℤ) n) (fun m : ℕ => T.obj (op m))

@[reassoc]
theorem degreeIso_hom_π (m : ℕ) :
    (degreeIso T n).hom ≫ Pi.π (fun m : ℕ => (T.obj (op m)).X n) m =
      (Pi.π (fun m : ℕ => T.obj (op m)) m).f n := by
  exact piComparison_comp_π (HomologicalComplex.eval C (.up ℤ) n)
    (fun m : ℕ => T.obj (op m)) m

def degreePrimitive (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n) : W ⟶ P.X n :=
  Pi.lift y ≫ (degreeIso T n).inv

@[reassoc]
theorem degreePrimitive_projection (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n) (m : ℕ) :
    degreePrimitive T n y ≫ (Pi.π (fun m : ℕ => T.obj (op m)) m).f n = y m := by
  dsimp only [degreePrimitive]
  rw [← degreeIso_hom_π]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]

@[reassoc]
theorem difference_degree_π (i : ℤ) (m : ℕ) :
    (sequentialDifference T).f i ≫ (Pi.π (fun m : ℕ => T.obj (op m)) m).f i =
      (Pi.π (fun m : ℕ => T.obj (op m)) m).f i -
        (Pi.π (fun m : ℕ => T.obj (op m)) (m + 1)).f i ≫
          (SequentialPrimitiveDefect.transition T m).f i := by
  change (HomologicalComplex.eval C (.up ℤ) i).map (sequentialDifference T) ≫
    (HomologicalComplex.eval C (.up ℤ) i).map (Pi.π (fun m : ℕ => T.obj (op m)) m) = _
  rw [← Functor.map_comp, sequentialDifference_π, Functor.map_sub, Functor.map_comp]
  rfl

@[reassoc]
theorem limitToProduct_degree_π (i : ℤ) (m : ℕ) :
    (sequentialLimitToProduct T).f i ≫ (Pi.π (fun m : ℕ => T.obj (op m)) m).f i =
      (limit.π T (op m)).f i := by
  change (sequentialLimitToProduct T ≫ Pi.π (fun m : ℕ => T.obj (op m)) m).f i = _
  rw [sequentialLimitToProduct_π]

section Primitive

variable (z : U ⟶ (limit T).cycles (n + 1)) (q : W ⟶ U)
    (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n)
    (hy : ∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ (SequentialPrimitiveLimitClass.input T n z).app (op m) ≫
        (T.obj (op m)).iCycles (n + 1))

local notation "X" => SequentialPrimitiveLimitClass.input T n z

/-- The assembled primitive has the ORIGINAL limit-cycle differential. -/
theorem degreePrimitive_d : degreePrimitive T n y ≫ P.d n (n + 1) =
    q ≫ z ≫ (limit T).iCycles (n + 1) ≫ (sequentialLimitToProduct T).f (n + 1) := by
  apply (cancel_mono (degreeIso T (n + 1)).hom).1
  apply Pi.hom_ext
  intro m
  simp only [Category.assoc, degreeIso_hom_π]
  rw [← (Pi.π (fun m : ℕ => T.obj (op m)) m).comm n (n + 1),
    ← Category.assoc, degreePrimitive_projection, hy]
  simp only [Category.assoc, limitToProduct_degree_π,
    SequentialPrimitiveLimitClass.input, HomologicalComplex.cyclesMap_i]

def rightTerm : W ⟶ P.X n := degreePrimitive T n y ≫ (sequentialDifference T).f n

include hy

theorem rightTerm_closed : rightTerm T n y ≫ P.d n (n + 1) = 0 := by
  have hz : (sequentialLimitToProduct T).f (n + 1) ≫
      (sequentialDifference T).f (n + 1) = 0 := by
    change (sequentialLimitToProduct T ≫ sequentialDifference T).f (n + 1) = 0
    rw [sequentialLimitToProduct_comp_difference]
    rfl
  simp only [rightTerm, Category.assoc, (sequentialDifference T).comm n (n + 1)]
  rw [← Category.assoc, degreePrimitive_d T n z q y hy]
  simp only [Category.assoc, hz, comp_zero]

def rightCycle : W ⟶ P.cycles n :=
  P.liftCycles (rightTerm T n y) (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl))
    (rightTerm_closed T n z q y hy)

@[reassoc]
theorem rightCycle_iCycles : rightCycle T n z q y hy ≫ P.iCycles n = rightTerm T n y :=
  P.liftCycles_i _ _ _ _

/-- Every original right-hand product coordinate is the finite choice discrepancy. -/
@[reassoc]
theorem rightCycle_projection (m : ℕ) :
    rightCycle T n z q y hy ≫ cyclesMap (Pi.π (fun m : ℕ => T.obj (op m)) m) n =
      SequentialPrimitiveDefect.cycle T n X q y hy m := by
  apply (cancel_mono ((T.obj (op m)).iCycles n)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, rightCycle_iCycles_assoc,
    rightTerm, difference_degree_π, Preadditive.comp_sub,
    degreePrimitive_projection, degreePrimitive_projection_assoc,
    SequentialPrimitiveDefect.cycle_iCycles, SequentialPrimitiveDefect.term]

/-- The actual homology product chart retains the entire cycle-valued discrepancy. -/
@[reassoc]
theorem product_discrepancy_homology :
    SequentialPrimitiveDefect.product T n X q y hy ≫
        sequentialProductMap (cycleHomologyTransformation T n) =
      rightCycle T n z q y hy ≫ P.homologyπ n ≫ (sequentialProductHomologyIso T n).hom := by
  apply Pi.hom_ext
  intro m
  simp only [Category.assoc, sequentialProductMap_π,
    SequentialPrimitiveDefect.product_π_assoc, cycleHomologyTransformation,
    sequentialProductHomologyIso_hom_π]
  rw [HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc, rightCycle_projection]

variable [Epi (sequentialDifference T)]

local notation "hR" => SequentialRoosEpimorphism.shortExact T

/-- The native connecting-map formula fixes the POSITIVE sign of this reader. -/
theorem rightCycle_connecting :
    rightCycle T n z q y hy ≫ P.homologyπ n ≫ hR.δ n (n + 1) (by rfl) =
      q ≫ z ≫ (limit T).homologyπ (n + 1) := by
  simpa only [Category.assoc] using hR.δ_eq' n (n + 1) (by rfl)
    (rightCycle T n z q y hy ≫ P.homologyπ n)
    (degreePrimitive T n y ≫ P.pOpcycles n) (q ≫ z)
    (by simp only [Category.assoc, HomologicalComplex.p_opcyclesMap,
      HomologicalComplex.homology_π_ι, rightCycle_iCycles_assoc, rightTerm])
    (by
      apply (cancel_mono (P.iCycles (n + 1))).1
      simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.pOpcycles_opcyclesToCycles_iCycles]
      exact (degreePrimitive_d T n z q y hy).symm)

end Primitive

section MilnorArrow

variable [Epi (sequentialDifference T)]

local notation "hR" => SequentialRoosEpimorphism.shortExact T

/-- The original connecting map factors through its actual homology-difference cokernel. -/
def rawMilnorLeft : cokernel (homologyMap (sequentialDifference T) n) ⟶
    (limit T).homology (n + 1) :=
  cokernel.desc (homologyMap (sequentialDifference T) n)
    (hR.δ n (n + 1) (by rfl)) (hR.comp_δ n (n + 1) (by rfl))

/-- The EXISTING canonical cokernel chart gives the Milnor left arrow. -/
def milnorLeft : sequentialLimOne (T ⋙ H n) ⟶ (limit T).homology (n + 1) :=
  (sequentialMilnorCokernelIso T n).inv ≫ rawMilnorLeft T n

@[reassoc]
theorem milnorLeft_π : sequentialLimOneπ (T ⋙ H n) ≫ milnorLeft T n =
    (sequentialProductHomologyIso T n).inv ≫ hR.δ n (n + 1) (by rfl) := by
  simp only [milnorLeft, Category.assoc, sequentialMilnorCokernelIso_inv_π_assoc,
    rawMilnorLeft, cokernel.π_desc]

private theorem rawMilnorLeft_mono : Mono (rawMilnorLeft T n) := by
  let F := ComposableArrows.mk₄ (homologyMap (sequentialDifference T) n)
    (hR.δ n (n + 1) (by rfl)) (homologyMap (sequentialLimitToProduct T) (n + 1))
    (homologyMap (sequentialDifference T) (n + 1))
  have hF : F.Exact := by
    exact ComposableArrows.exact_of_δ₀
      (hR.homology_exact₃ n (n + 1) (by rfl)).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (hR.homology_exact₁ n (n + 1) (by rfl)).exact_toComposableArrows
        (hR.homology_exact₂ (n + 1)).exact_toComposableArrows)
  let S := ComposableArrows.exactSequenceFourShortComplex F hF
  haveI : Mono S.f := (ComposableArrows.exactSequenceFourShortComplex_shortExact F hF).mono_f
  have he : rawMilnorLeft T n = S.f := by
    apply (cancel_epi (cokernel.π (homologyMap (sequentialDifference T) n))).1
    rw [rawMilnorLeft, cokernel.π_desc]
    exact (ComposableArrows.exactSequenceFourShortComplex_π_f F hF).symm
  rw [he]
  infer_instance

/-- Monicity is earned from the adjacent native LES and the existing exact-window extractor. -/
instance milnorLeft_mono : Mono (milnorLeft T n) := by
  haveI := rawMilnorLeft_mono T n
  dsimp only [milnorLeft]
  infer_instance

variable (z : U ⟶ (limit T).cycles (n + 1)) (q : W ⟶ U)
    (y : ∀ m : ℕ, W ⟶ (T.obj (op m)).X n)
    (hy : ∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ (SequentialPrimitiveLimitClass.input T n z).app (op m) ≫
        (T.obj (op m)).iCycles (n + 1))

local notation "X" => SequentialPrimitiveLimitClass.input T n z

/-- The ACTUAL pre-descent Roos class has the positive original Milnor reader. -/
theorem raw_obstruction_milnor :
    SequentialPrimitiveDefect.obstruction T n X q y hy ≫
        sequentialLimOneMap (cycleHomologyTransformation T n) ≫ milnorLeft T n =
      q ≫ z ≫ (limit T).homologyπ (n + 1) := by
  calc
    _ = SequentialPrimitiveDefect.product T n X q y hy ≫
        sequentialProductMap (cycleHomologyTransformation T n) ≫
        (sequentialProductHomologyIso T n).inv ≫ hR.δ n (n + 1) (by rfl) := by
      simp only [SequentialPrimitiveDefect.obstruction, Category.assoc,
        sequentialLimOneπ_comp_map_assoc, milnorLeft_π]
    _ = rightCycle T n z q y hy ≫ P.homologyπ n ≫ hR.δ n (n + 1) (by rfl) := by
      simp only [product_discrepancy_homology_assoc, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := rightCycle_connecting T n z q y hy

variable [Epi q]

/-- The original-base obstruction is mapped to the HOMOLOGY lim-one by the actual Hπ maps. -/
def homologyObstruction : U ⟶ sequentialLimOne (T ⋙ H n) :=
  SequentialPrimitiveDescent.obstruction T n X q y hy ≫
    sequentialLimOneMap (cycleHomologyTransformation T n)

/-- Epi descent preserves the positive native Milnor connecting reader. -/
theorem descended_obstruction_milnor :
    homologyObstruction T n z q y hy ≫ milnorLeft T n =
      z ≫ (limit T).homologyπ (n + 1) := by
  apply (cancel_epi q).1
  simpa only [homologyObstruction, Category.assoc,
    SequentialPrimitiveDescent.projection_obstruction_assoc] using
      raw_obstruction_milnor T n z q y hy

/-- The HOMOLOGY Roos class vanishes exactly when the original limit-cycle class does. -/
theorem homologyObstruction_zero_iff_original_class :
    homologyObstruction T n z q y hy = 0 ↔ z ≫ (limit T).homologyπ (n + 1) = 0 := by
  constructor
  · intro hzero
    rw [← descended_obstruction_milnor T n z q y hy, hzero, zero_comp]
  · intro hzero
    apply (cancel_mono (milnorLeft T n)).1
    rw [descended_obstruction_milnor, hzero, zero_comp]

/-- The canonical common cover gives the SAME original limit-cycle reader. -/
theorem canonical_obstruction_milnor
    (hX : ∀ m : ℕ, X.app (op m) ≫ (T.obj (op m)).homologyπ (n + 1) = 0) :
    SequentialPrimitiveCriterion.canonicalObstruction T n X hX ≫
        sequentialLimOneMap (cycleHomologyTransformation T n) ≫ milnorLeft T n =
      z ≫ (limit T).homologyπ (n + 1) := by
  simpa only [homologyObstruction, SequentialPrimitiveCriterion.canonicalObstruction,
    Category.assoc] using descended_obstruction_milnor T n z
    (SequentialCommonPrimitives.projection T n X hX)
    (SequentialCommonPrimitives.primitive T n X hX)
    (SequentialCommonPrimitives.primitive_projection T n X hX)

end MilnorArrow

end HomologicalComplex.SequentialPrimitiveMilnorComparison
