/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalNatDifferential
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# A compatible normal form for cycles in a chosen product total

The reflexive row inverses determine one primitive candidate recursively from
the original product projections. Each component uses only earlier input
components. Its remaining cycle has the same homology class and is annihilated
by every row inverse. The remaining cycle is not asserted to vanish.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

/-- The chosen reflexive inverse of the original same-resolution row differential. -/
def productTotalNatRowInverse (n : ℤ) (r : ℕ) :
    productTotalNatFamily M (n + 1) r ⟶ productTotalNatFamily M n r :=
  ((s r).reflexive.hom (n - (r : ℤ)) (n + 1 - (r : ℤ))).unop

/-- Reflexivity is retained by unop in the actual total-degree coordinates. -/
theorem productTotalNatRowInverse_horizontal_inverse (n : ℤ) (r : ℕ) :
    productTotalNatRowInverse M s n r ≫ productTotalNatHorizontal M n r ≫
        productTotalNatRowInverse M s n r = productTotalNatRowInverse M s n r := by
  simpa only [productTotalNatRowInverse, productTotalNatHorizontal, unop_comp,
    Category.assoc] using congrArg Quiver.Hom.unop
      ((s r).reflexive_h_d_h (n - (r : ℤ)) (n + 1 - (r : ℤ)))

variable {U : C}

/-- A single recursive family, determined by the whole given input. -/
def productTotalCanonicalPrimitiveComponent (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) :
    ∀ r : ℕ, U ⟶ productTotalNatFamily M n r :=
  Nat.rec (motive := fun r => U ⟶ productTotalNatFamily M n r)
    ((x ≫ productTotalNatProjection M (n + 1) 0) ≫ productTotalNatRowInverse M s n 0)
    (fun r y => (x ≫ productTotalNatProjection M (n + 1) (r + 1) -
      y ≫ productTotalNatVertical M n r) ≫ productTotalNatRowInverse M s n (r + 1))

/-- The original total descender assembles this one compatible family. -/
def productTotalCanonicalPrimitive (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) :
    U ⟶ ((M.total (.down ℤ)).unop).X n :=
  productTotalNatLift M n (Fan.mk U (productTotalCanonicalPrimitiveComponent M s n x))

@[reassoc]
theorem productTotalCanonicalPrimitive_projection (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ) :
    productTotalCanonicalPrimitive M s n x ≫ productTotalNatProjection M n r =
      productTotalCanonicalPrimitiveComponent M s n x r :=
  productTotalNatLift_projection M n
    (Fan.mk U (productTotalCanonicalPrimitiveComponent M s n x)) r

/-- The component in resolution degree `r` depends only on input degrees at most `r`. -/
theorem productTotalCanonicalPrimitiveComponent_congr (n : ℤ)
    (x y : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ)
    (h : ∀ i ≤ r, x ≫ productTotalNatProjection M (n + 1) i =
      y ≫ productTotalNatProjection M (n + 1) i) :
    productTotalCanonicalPrimitiveComponent M s n x r =
      productTotalCanonicalPrimitiveComponent M s n y r := by
  revert h
  induction r with
  | zero =>
      intro h
      change (x ≫ productTotalNatProjection M (n + 1) 0) ≫ _ =
        (y ≫ productTotalNatProjection M (n + 1) 0) ≫ _
      rw [h 0 (Nat.le_refl 0)]
  | succ r ih =>
      intro h
      change (x ≫ productTotalNatProjection M (n + 1) (r + 1) -
          productTotalCanonicalPrimitiveComponent M s n x r ≫ _) ≫ _ =
        (y ≫ productTotalNatProjection M (n + 1) (r + 1) -
          productTotalCanonicalPrimitiveComponent M s n y r ≫ _) ≫ _
      rw [h (r + 1) (Nat.le_refl _),
        ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ r)))]

/-- Zero lower coordinates remain zero in the primitive candidate. -/
theorem productTotalCanonicalPrimitiveComponent_eq_zero (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ)
    (h : ∀ i ≤ r, x ≫ productTotalNatProjection M (n + 1) i = 0) :
    productTotalCanonicalPrimitiveComponent M s n x r = 0 := by
  revert h
  induction r with
  | zero =>
      intro h
      simp only [productTotalCanonicalPrimitiveComponent, h 0 (Nat.le_refl 0), zero_comp]
  | succ r ih =>
      intro h
      change (x ≫ productTotalNatProjection M (n + 1) (r + 1) -
        productTotalCanonicalPrimitiveComponent M s n x r ≫ _) ≫ _ = 0
      rw [h (r + 1) (Nat.le_refl _),
        ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ r)))]
      simp only [zero_comp, sub_self]

/-- The residual before the same-resolution differential is removed. -/
def productTotalCanonicalResidual (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) :
    ∀ r : ℕ, U ⟶ productTotalNatFamily M (n + 1) r
  | 0 => x ≫ productTotalNatProjection M (n + 1) 0
  | r + 1 => x ≫ productTotalNatProjection M (n + 1) (r + 1) -
      productTotalCanonicalPrimitiveComponent M s n x r ≫ productTotalNatVertical M n r

/-- The remaining full-total vector after subtracting the candidate boundary. -/
def productTotalCanonicalError (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) :
    U ⟶ ((M.total (.down ℤ)).unop).X (n + 1) :=
  x - productTotalCanonicalPrimitive M s n x ≫ ((M.total (.down ℤ)).unop).d n (n + 1)

theorem productTotalCanonicalError_projection_zero
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) :
    productTotalCanonicalError M s n x ≫ productTotalNatProjection M (n + 1) 0 =
      x ≫ productTotalNatProjection M (n + 1) 0 -
        productTotalCanonicalPrimitiveComponent M s n x 0 ≫
          productTotalNatHorizontal M n 0 := by
  simp only [productTotalCanonicalError, Preadditive.sub_comp, Category.assoc,
    productTotalNatProjection_d_zero M hneg n,
    productTotalCanonicalPrimitive_projection_assoc]

theorem productTotalCanonicalError_projection_succ (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ) :
    productTotalCanonicalError M s n x ≫ productTotalNatProjection M (n + 1) (r + 1) =
      x ≫ productTotalNatProjection M (n + 1) (r + 1) -
        (productTotalCanonicalPrimitiveComponent M s n x (r + 1) ≫
            productTotalNatHorizontal M n (r + 1) +
          productTotalCanonicalPrimitiveComponent M s n x r ≫
            productTotalNatVertical M n r) := by
  simp only [productTotalCanonicalError, Preadditive.sub_comp, Category.assoc,
    productTotalNatProjection_d_succ M n r, Preadditive.comp_add,
    productTotalCanonicalPrimitive_projection_assoc]

/-- The exact defect equation, retaining the native signed transition in the residual. -/
theorem productTotalCanonicalError_projection
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ) :
    productTotalCanonicalError M s n x ≫ productTotalNatProjection M (n + 1) r =
      productTotalCanonicalResidual M s n x r -
        (productTotalCanonicalResidual M s n x r ≫ productTotalNatRowInverse M s n r) ≫
          productTotalNatHorizontal M n r := by
  cases r with
  | zero =>
      simpa only [productTotalCanonicalResidual, productTotalCanonicalPrimitiveComponent] using
        productTotalCanonicalError_projection_zero M s hneg n x
  | succ r =>
      rw [productTotalCanonicalError_projection_succ]
      let a := x ≫ productTotalNatProjection M (n + 1) (r + 1)
      let b := productTotalCanonicalPrimitiveComponent M s n x r ≫
        productTotalNatVertical M n r
      let c := ((a - b) ≫ productTotalNatRowInverse M s n (r + 1)) ≫
        productTotalNatHorizontal M n (r + 1)
      change a - (c + b) = (a - b) - c
      exact (congrArg (fun k => a - k) (add_comm c b)).trans (sub_add_eq_sub_sub a b c)

/-- Every remaining coordinate is annihilated by the chosen row inverse. -/
theorem productTotalCanonicalError_rowInverse
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1)) (r : ℕ) :
    productTotalCanonicalError M s n x ≫ productTotalNatProjection M (n + 1) r ≫
      productTotalNatRowInverse M s n r = 0 := by
  rw [← Category.assoc, productTotalCanonicalError_projection M s hneg n x r]
  simp only [Preadditive.sub_comp, Category.assoc,
    productTotalNatRowInverse_horizontal_inverse, sub_self]

/-- A closed input leaves a closed full-total error. -/
theorem productTotalCanonicalError_closed (n : ℤ)
    (x : U ⟶ ((M.total (.down ℤ)).unop).X (n + 1))
    (hx : x ≫ ((M.total (.down ℤ)).unop).d (n + 1) (n + 2) = 0) :
    productTotalCanonicalError M s n x ≫
      ((M.total (.down ℤ)).unop).d (n + 1) (n + 2) = 0 := by
  simp only [productTotalCanonicalError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, hx, sub_zero]

/-- The residual cycle is obtained by subtracting an actual native boundary. -/
def productTotalCanonicalCycleError (n : ℤ)
    (z : U ⟶ ((M.total (.down ℤ)).unop).cycles (n + 1)) :
    U ⟶ ((M.total (.down ℤ)).unop).cycles (n + 1) :=
  z - productTotalCanonicalPrimitive M s n (z ≫ ((M.total (.down ℤ)).unop).iCycles (n + 1)) ≫
    ((M.total (.down ℤ)).unop).toCycles n (n + 1)

theorem productTotalCanonicalCycleError_iCycles (n : ℤ)
    (z : U ⟶ ((M.total (.down ℤ)).unop).cycles (n + 1)) :
    productTotalCanonicalCycleError M s n z ≫ ((M.total (.down ℤ)).unop).iCycles (n + 1) =
      productTotalCanonicalError M s n (z ≫ ((M.total (.down ℤ)).unop).iCycles (n + 1)) := by
  simp only [productTotalCanonicalCycleError, productTotalCanonicalError,
    Preadditive.sub_comp, Category.assoc, HomologicalComplex.toCycles_i]

/-- The original homology projection reads the same class after normalization. -/
@[reassoc]
theorem productTotalCanonicalCycleError_homologyπ (n : ℤ)
    (z : U ⟶ ((M.total (.down ℤ)).unop).cycles (n + 1)) :
    productTotalCanonicalCycleError M s n z ≫ ((M.total (.down ℤ)).unop).homologyπ (n + 1) =
      z ≫ ((M.total (.down ℤ)).unop).homologyπ (n + 1) := by
  simp only [productTotalCanonicalCycleError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, sub_zero]

end HomologicalComplex₂
