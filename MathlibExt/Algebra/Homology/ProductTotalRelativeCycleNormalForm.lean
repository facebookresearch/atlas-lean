/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalSplitCycleNormalForm
public import MathlibExt.Algebra.Homology.ProductTotalNativeTail
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit
public import MathlibExt.Algebra.Homology.RelativeConnectingCycle
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Relative cycle normalization in the original product tail

The compatible primitive candidate factors through the kernel of the original
finite-prefix projection. Subtracting its boundary inside that same kernel
preserves the tail homology class. The ambient projection identifies its error
with the previously constructed whole-product error.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (a : OrderDual ℤ)

local instance chosenNatProduct (n : ℤ) : HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "f" => (productTotalNativePrefixCone M hneg).π.app a
local notation "J" => (productTotalNativeTailFunctor M hneg).obj a

variable {U : C}

private theorem prefix_row_zero (n : ℤ) (x : U ⟶ K.X n)
    (hx : x ≫ f.f n = 0) (r : ℕ) (hr : r < (a : ℤ).toNat) :
    x ≫ productTotalNatProjection M n r = 0 := by
  change x ≫ ((χ n).hom ≫ Pi.finitePrefixProjection (a : ℤ).toNat (X n)) = 0 at hx
  have h := congrArg
    (fun k => k ≫ Pi.π (fun i : Fin (a : ℤ).toNat => X n i.val) ⟨r, hr⟩) hx
  simpa only [Category.assoc, Pi.finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, productTotalNatTermIso_hom_π, zero_comp] using h

variable (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ)))

private theorem primitive_prefix_zero (n : ℤ) (x : U ⟶ K.X (n + 1))
    (hx : x ≫ f.f (n + 1) = 0) :
    productTotalCanonicalPrimitive M s n x ≫ f.f n = 0 := by
  change productTotalCanonicalPrimitive M s n x ≫
    ((χ n).hom ≫ Pi.finitePrefixProjection (a : ℤ).toNat (X n)) = 0
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Pi.finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, productTotalNatTermIso_hom_π, zero_comp]
  rw [productTotalCanonicalPrimitive_projection]
  exact productTotalCanonicalPrimitiveComponent_eq_zero M s n x i.val
    (fun r hr => prefix_row_zero M hneg a (n + 1) x hx r
      (lt_of_le_of_lt hr i.isLt))

/-- The whole-family candidate factors into the actual original tail degree. -/
def productTotalRelativePrimitive (n : ℤ) (z : U ⟶ J.X (n + 1)) : U ⟶ J.X n := by
  let x : U ⟶ K.X (n + 1) := z ≫ (kernel.ι f).f (n + 1)
  have hx : x ≫ f.f (n + 1) = 0 := by
    have h := HomologicalComplex.congr_hom (kernel.condition f) (n + 1)
    change (kernel.ι f).f (n + 1) ≫ f.f (n + 1) = 0 at h
    simpa only [x, Category.assoc, comp_zero] using congrArg (fun k => z ≫ k) h
  have hy := primitive_prefix_zero M hneg a s n x hx
  change U ⟶ (kernel f).X n
  exact kernel.lift ((HomologicalComplex.eval C (ComplexShape.down ℤ).symm n).map f)
    (productTotalCanonicalPrimitive M s n x) hy ≫
      (PreservesKernel.iso (HomologicalComplex.eval C (ComplexShape.down ℤ).symm n) f).inv

/-- The factor retains the original ambient inclusion and full-product candidate. -/
@[reassoc]
theorem productTotalRelativePrimitive_projection (n : ℤ) (z : U ⟶ J.X (n + 1)) :
    productTotalRelativePrimitive M hneg a s n z ≫ (kernel.ι f).f n =
      productTotalCanonicalPrimitive M s n (z ≫ (kernel.ι f).f (n + 1)) := by
  dsimp only [productTotalRelativePrimitive]
  simp only [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- Subtract the actual boundary inside the same native tail. -/
def productTotalRelativeCycleError (n : ℤ) (z : U ⟶ J.cycles (n + 1)) :
    U ⟶ J.cycles (n + 1) :=
  z - productTotalRelativePrimitive M hneg a s n (z ≫ J.iCycles (n + 1)) ≫
    J.toCycles n (n + 1)

/-- This is the original tail-homology reader, with no ambient-homology substitution. -/
@[reassoc]
theorem productTotalRelativeCycleError_homologyπ (n : ℤ)
    (z : U ⟶ J.cycles (n + 1)) :
    productTotalRelativeCycleError M hneg a s n z ≫ J.homologyπ (n + 1) =
      z ≫ J.homologyπ (n + 1) := by
  simp only [productTotalRelativeCycleError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, sub_zero]

/-- The original inclusion identifies the relative error with the whole-product error. -/
@[reassoc]
theorem productTotalRelativeCycleError_ambient (n : ℤ)
    (z : U ⟶ J.cycles (n + 1)) :
    productTotalRelativeCycleError M hneg a s n z ≫ J.iCycles (n + 1) ≫
        (kernel.ι f).f (n + 1) =
      productTotalCanonicalError M s n
        (z ≫ J.iCycles (n + 1) ≫ (kernel.ι f).f (n + 1)) := by
  simp only [productTotalRelativeCycleError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.toCycles_i_assoc]
  rw [← (kernel.ι f).comm n (n + 1)]
  simp only [productTotalCanonicalError, Category.assoc,
    productTotalRelativePrimitive_projection_assoc]

/-- Every remaining tail coordinate is annihilated by the original row inverse. -/
theorem productTotalRelativeCycleError_rowInverse (n : ℤ)
    (z : U ⟶ J.cycles (n + 1)) (r : ℕ) :
    productTotalRelativeCycleError M hneg a s n z ≫ J.iCycles (n + 1) ≫
        (kernel.ι f).f (n + 1) ≫ productTotalNatProjection M (n + 1) r ≫
          productTotalNatRowInverse M s n r = 0 := by
  calc
    _ = productTotalCanonicalError M s n
        (z ≫ J.iCycles (n + 1) ≫ (kernel.ι f).f (n + 1)) ≫
          productTotalNatProjection M (n + 1) r ≫ productTotalNatRowInverse M s n r := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ productTotalNatProjection M (n + 1) r ≫
          productTotalNatRowInverse M s n r)
        (productTotalRelativeCycleError_ambient M hneg a s n z)
    _ = 0 := productTotalCanonicalError_rowInverse M s hneg n _ r

variable {L P : HomologicalComplex C (ComplexShape.down ℤ).symm} {V : C}

/-- Normalization retains the original restricted connecting morphism on its native cover. -/
@[reassoc]
theorem productTotalRelativeConnecting_homologyπ
    (l : J ⟶ L) (r : L ⟶ P) (w : l ≫ r = 0)
    (hS : (ShortComplex.mk l r w).ShortExact) (n : ℤ)
    (ρ : P.X n ⟶ L.X n) (hρ : ρ ≫ r.f n = 𝟙 _) (κ : V ⟶ P.homology n) :
    productTotalRelativeCycleError M hneg a s n
        (RelativeConnecting.classCycle (ShortComplex.mk l r w) hS n (n + 1) ρ hρ κ) ≫
          J.homologyπ (n + 1) =
      RelativeConnecting.classCoverMap (ShortComplex.mk l r w) n κ ≫ κ ≫
        hS.δ n (n + 1) (by change n + 1 = n + 1; rfl) := by
  rw [productTotalRelativeCycleError_homologyπ]
  exact RelativeConnecting.classCycle_homologyπ (ShortComplex.mk l r w) hS n (n + 1)
    (by change n + 1 = n + 1; rfl) ρ hρ κ

/-- The same-tail normalized class vanishes exactly when the original restricted boundary does. -/
theorem productTotalRelativeConnecting_zero_iff
    (l : J ⟶ L) (r : L ⟶ P) (w : l ≫ r = 0)
    (hS : (ShortComplex.mk l r w).ShortExact) (n : ℤ)
    (ρ : P.X n ⟶ L.X n) (hρ : ρ ≫ r.f n = 𝟙 _) (κ : V ⟶ P.homology n) :
    κ ≫ hS.δ n (n + 1) (by change n + 1 = n + 1; rfl) = 0 ↔
      productTotalRelativeCycleError M hneg a s n
          (RelativeConnecting.classCycle (ShortComplex.mk l r w) hS n (n + 1) ρ hρ κ) ≫
            J.homologyπ (n + 1) = 0 := by
  rw [productTotalRelativeConnecting_homologyπ]
  constructor
  · intro h
    rw [h, comp_zero]
  · intro h
    apply (cancel_epi (RelativeConnecting.classCoverMap (ShortComplex.mk l r w) n κ)).1
    simpa only [Category.assoc, comp_zero] using h

end HomologicalComplex₂
