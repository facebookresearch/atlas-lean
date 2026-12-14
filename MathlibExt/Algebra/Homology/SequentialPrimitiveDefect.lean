/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.Abel

/-!
# The native cycle-valued defect of finite primitive choices

The difference between two successive finite primitives is closed. Its class
in the actual identity-minus-shift cokernel is unchanged by choosing different
finite primitives. The construction is covariant under source precomposition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialPrimitiveDefect

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U W V : C}

abbrev stage (m : ℕ) := T.obj (op m)

def transition (m : ℕ) : stage T (m + 1) ⟶ stage T m :=
  T.map (homOfLE (Nat.le_succ m)).op

abbrev cycleTower : ℕᵒᵖ ⥤ C := T ⋙ cyclesFunctor C (.up ℤ) n

variable (X : (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor C (.up ℤ) (n + 1))

/-- The actual cycle family has the original successor compatibility. -/
theorem input_iCycles_transition (m : ℕ) :
    X.app (op (m + 1)) ≫ (stage T (m + 1)).iCycles (n + 1) ≫
        (transition T m).f (n + 1) =
      X.app (op m) ≫ (stage T m).iCycles (n + 1) := by
  have h := X.naturality (homOfLE (Nat.le_succ m)).op
  change (𝟙 U) ≫ X.app (op m) = X.app (op (m + 1)) ≫
    cyclesMap (transition T m) (n + 1) at h
  rw [Category.id_comp] at h
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i] using
    congrArg (fun k => k ≫ (stage T m).iCycles (n + 1)) h.symm

variable (q : W ⟶ U) (y : ∀ m : ℕ, W ⟶ (stage T m).X n)
    (hy : ∀ m, y m ≫ (stage T m).d n (n + 1) =
      q ≫ X.app (op m) ≫ (stage T m).iCycles (n + 1))

def term (m : ℕ) : W ⟶ (stage T m).X n :=
  y m - y (m + 1) ≫ (transition T m).f n

include hy

theorem term_closed (m : ℕ) : term T n y m ≫ (stage T m).d n (n + 1) = 0 := by
  simp only [term, Preadditive.sub_comp, Category.assoc,
    (transition T m).comm n (n + 1)]
  rw [← Category.assoc, hy m, hy (m + 1)]
  simp only [Category.assoc, input_iCycles_transition, sub_self]

/-- The actual discrepancy is a native cycle, not an assumed primitive. -/
def cycle (m : ℕ) : W ⟶ (stage T m).cycles n :=
  (stage T m).liftCycles (term T n y m) (n + 1) ((ComplexShape.up ℤ).next_eq' (by rfl))
    (term_closed T n X q y hy m)

@[reassoc]
theorem cycle_iCycles (m : ℕ) :
    cycle T n X q y hy m ≫ (stage T m).iCycles n = term T n y m :=
  (stage T m).liftCycles_i _ _ _ _

def product : W ⟶ sequentialProduct (cycleTower T n) :=
  Pi.lift (cycle T n X q y hy)

@[reassoc]
theorem product_π (m : ℕ) : product T n X q y hy ≫
    Pi.π (fun m => (stage T m).cycles n) m = cycle T n X q y hy m :=
  Pi.lift_comp_π _ _

/-- The original sequential difference cokernel carries the obstruction. -/
def obstruction : W ⟶ sequentialLimOne (cycleTower T n) :=
  product T n X q y hy ≫ sequentialLimOneπ (cycleTower T n)

theorem cycle_precomp (f : V ⟶ W) (m : ℕ) :
    cycle T n X (f ≫ q) (fun m => f ≫ y m)
        (fun m => by
          simpa only [Category.assoc] using congrArg (fun k => f ≫ k) (hy m)) m =
      f ≫ cycle T n X q y hy m := by
  apply (cancel_mono ((stage T m).iCycles n)).1
  simp only [Category.assoc, cycle_iCycles, term, Preadditive.comp_sub]

theorem product_precomp (f : V ⟶ W) :
    product T n X (f ≫ q) (fun m => f ≫ y m)
        (fun m => by
          simpa only [Category.assoc] using congrArg (fun k => f ≫ k) (hy m)) =
      f ≫ product T n X q y hy := by
  apply Pi.hom_ext
  intro m
  simp only [Category.assoc, product_π, cycle_precomp]

/-- The obstruction keeps the actual source refinement. -/
@[reassoc]
theorem obstruction_precomp (f : V ⟶ W) :
    obstruction T n X (f ≫ q) (fun m => f ≫ y m)
        (fun m => by
          simpa only [Category.assoc] using congrArg (fun k => f ≫ k) (hy m)) =
      f ≫ obstruction T n X q y hy := by
  simp only [obstruction, product_precomp, Category.assoc]

section ChoiceChange

variable (y' : ∀ m : ℕ, W ⟶ (stage T m).X n)
    (hy' : ∀ m, y' m ≫ (stage T m).d n (n + 1) =
      q ≫ X.app (op m) ≫ (stage T m).iCycles (n + 1))

include hy'

private theorem difference_closed (m : ℕ) :
    (y' m - y m) ≫ (stage T m).d n (n + 1) = 0 := by
  rw [Preadditive.sub_comp, hy' m, hy m, sub_self]

def differenceCycle (m : ℕ) : W ⟶ (stage T m).cycles n :=
  (stage T m).liftCycles (y' m - y m) (n + 1)
    ((ComplexShape.up ℤ).next_eq' (by rfl)) (by exact difference_closed T n X q y hy y' hy' m)

@[reassoc]
theorem differenceCycle_iCycles (m : ℕ) :
    differenceCycle T n X q y hy y' hy' m ≫ (stage T m).iCycles n = y' m - y m :=
  (stage T m).liftCycles_i _ _ _ _

def differenceProduct : W ⟶ sequentialProduct (cycleTower T n) :=
  Pi.lift (differenceCycle T n X q y hy y' hy')

@[reassoc]
theorem differenceProduct_π (m : ℕ) : differenceProduct T n X q y hy y' hy' ≫
    Pi.π (fun m => (stage T m).cycles n) m =
      differenceCycle T n X q y hy y' hy' m :=
  Pi.lift_comp_π _ _

/-- Changing choices changes the discrepancy by the ORIGINAL identity-minus-shift map. -/
theorem product_difference :
    product T n X q y' hy' - product T n X q y hy =
      differenceProduct T n X q y hy y' hy' ≫ sequentialDifference (cycleTower T n) := by
  apply Pi.hom_ext
  intro m
  apply (cancel_mono ((stage T m).iCycles n)).1
  simp only [Preadditive.sub_comp, Category.assoc, product_π, product_π_assoc,
    sequentialDifference_π, sequentialDifference_π_assoc,
    Preadditive.comp_sub, differenceProduct_π, differenceProduct_π_assoc,
    cycle_iCycles, cycleTower,
    Functor.comp_map, cyclesFunctor_map, HomologicalComplex.cyclesMap_i,
    differenceCycle_iCycles, differenceCycle_iCycles_assoc, term, transition]
  abel

/-- The native Roos class is independent of the finite primitive choices. -/
theorem obstruction_eq : obstruction T n X q y' hy' = obstruction T n X q y hy := by
  apply sub_eq_zero.mp
  change (product T n X q y' hy' ≫ sequentialLimOneπ (cycleTower T n)) -
    (product T n X q y hy ≫ sequentialLimOneπ (cycleTower T n)) = 0
  rw [← Preadditive.sub_comp, product_difference]
  simp only [Category.assoc, sequentialDifference_comp_limOneπ, comp_zero]

end ChoiceChange

/-- Compatible finite choices have zero discrepancy class. -/
theorem obstruction_eq_zero_of_compatible
    (hc : ∀ m, y (m + 1) ≫ (transition T m).f n = y m) :
    obstruction T n X q y hy = 0 := by
  have hprod : product T n X q y hy = 0 := by
    apply Pi.hom_ext
    intro m
    apply (cancel_mono ((stage T m).iCycles n)).1
    simp only [Category.assoc, product_π, product_π_assoc, cycle_iCycles, term, hc,
      sub_self, zero_comp]
  rw [obstruction, hprod, zero_comp]

/-- Over the zero input all finite choices have zero obstruction. -/
theorem obstruction_eq_zero_of_projection_zero (hq : q = 0) :
    obstruction T n X q y hy = 0 := by
  let y₀ : ∀ m : ℕ, W ⟶ (stage T m).X n := fun _ => 0
  have hy₀ : ∀ m, y₀ m ≫ (stage T m).d n (n + 1) =
      q ≫ X.app (op m) ≫ (stage T m).iCycles (n + 1) := by
    intro m
    simp only [y₀, hq, zero_comp]
  have heq := obstruction_eq T n X q y hy y₀ hy₀
  have hzero := obstruction_eq_zero_of_compatible T n X q y₀ hy₀
    (fun m => by simp only [y₀, zero_comp])
  exact heq.symm.trans hzero

end HomologicalComplex.SequentialPrimitiveDefect
