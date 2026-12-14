/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalRelativeCycleNormalForm
public import MathlibExt.Algebra.Homology.ProductTotalTailModel

/-!
# The original resolution-tail connecting class in compatible normal form

The existing inclusion-preserving tail model isomorphism transports the
primitive candidate into the original truncation tail. Its boundary is
subtracted in that same complex. The resulting class retains the original
restricted connecting map, on the native epimorphic class cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
    (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q)) (a : OrderDual ℤ)
    (s : ∀ r : ℕ, Splitting ((M.flip).X (r : ℤ))) {U V : C}

local instance chosenNatProduct (n : ℤ) : HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

local notation "O" => M.dualResolutionTail (a : ℤ)
local notation "e" => productTotalTailModelIso M hneg (a : ℤ)
local notation "f" => (productTotalNativePrefixCone M hneg).π.app a

private theorem model_inv_inclusion :
    e.inv ≫ M.dualResolutionTailInclusion (a : ℤ) = kernel.ι f := by
  rw [← productTotalTailModelIso_hom_ι M hneg (a : ℤ), Iso.inv_hom_id_assoc]

/-- The candidate is transported into the actual original truncation tail. -/
def productTotalOriginalPrimitive (n : ℤ) (z : U ⟶ O.X (n + 1)) : U ⟶ O.X n :=
  productTotalRelativePrimitive M hneg a s n (z ≫ e.hom.f (n + 1)) ≫ e.inv.f n

/-- The original ambient inclusion reads precisely the whole-family candidate. -/
@[reassoc]
theorem productTotalOriginalPrimitive_inclusion (n : ℤ) (z : U ⟶ O.X (n + 1)) :
    productTotalOriginalPrimitive M hneg a s n z ≫
        (M.dualResolutionTailInclusion (a : ℤ)).f n =
      productTotalCanonicalPrimitive M s n
        (z ≫ (M.dualResolutionTailInclusion (a : ℤ)).f (n + 1)) := by
  have hi := HomologicalComplex.congr_hom (model_inv_inclusion M hneg a) n
  simp only [HomologicalComplex.comp_f] at hi
  have hh := HomologicalComplex.congr_hom
    (productTotalTailModelIso_hom_ι M hneg (a : ℤ)) (n + 1)
  simp only [HomologicalComplex.comp_f] at hh
  dsimp only [productTotalOriginalPrimitive]
  rw [Category.assoc, hi, productTotalRelativePrimitive_projection]
  congr 1
  exact (Category.assoc _ _ _).trans (congrArg (fun k => z ≫ k) hh)

/-- Subtract the candidate boundary inside the same original resolution tail. -/
def productTotalOriginalCycleError (n : ℤ) (z : U ⟶ O.cycles (n + 1)) :
    U ⟶ O.cycles (n + 1) :=
  z - productTotalOriginalPrimitive M hneg a s n (z ≫ O.iCycles (n + 1)) ≫
    O.toCycles n (n + 1)

/-- The original resolution-tail homology projection retains the given class. -/
@[reassoc]
theorem productTotalOriginalCycleError_homologyπ (n : ℤ)
    (z : U ⟶ O.cycles (n + 1)) :
    productTotalOriginalCycleError M hneg a s n z ≫ O.homologyπ (n + 1) =
      z ≫ O.homologyπ (n + 1) := by
  simp only [productTotalOriginalCycleError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, sub_zero]

/-- The original inclusion identifies this same-tail error with the full-family error. -/
@[reassoc]
theorem productTotalOriginalCycleError_ambient (n : ℤ)
    (z : U ⟶ O.cycles (n + 1)) :
    productTotalOriginalCycleError M hneg a s n z ≫ O.iCycles (n + 1) ≫
        (M.dualResolutionTailInclusion (a : ℤ)).f (n + 1) =
      productTotalCanonicalError M s n
        (z ≫ O.iCycles (n + 1) ≫ (M.dualResolutionTailInclusion (a : ℤ)).f (n + 1)) := by
  simp only [productTotalOriginalCycleError, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.toCycles_i_assoc]
  rw [← (M.dualResolutionTailInclusion (a : ℤ)).comm n (n + 1)]
  simp only [productTotalCanonicalError, Category.assoc,
    productTotalOriginalPrimitive_inclusion_assoc]

variable {L P : CochainComplex C ℤ}

/-- The normalized original-tail class is the original restricted connecting class. -/
@[reassoc]
theorem productTotalOriginalConnecting_homologyπ
    (l : O ⟶ L) (r : L ⟶ P) (w : l ≫ r = 0)
    (hS : (ShortComplex.mk l r w).ShortExact) (n : ℤ)
    (ρ : P.X n ⟶ L.X n) (hρ : ρ ≫ r.f n = 𝟙 _) (κ : V ⟶ P.homology n) :
    productTotalOriginalCycleError M hneg a s n
        (RelativeConnecting.classCycle (ShortComplex.mk l r w) hS n (n + 1) ρ hρ κ) ≫
          O.homologyπ (n + 1) =
      RelativeConnecting.classCoverMap (ShortComplex.mk l r w) n κ ≫ κ ≫
        hS.δ n (n + 1) (by change n + 1 = n + 1; rfl) := by
  rw [productTotalOriginalCycleError_homologyπ]
  exact RelativeConnecting.classCycle_homologyπ (ShortComplex.mk l r w) hS n (n + 1)
    (by change n + 1 = n + 1; rfl) ρ hρ κ

/-- The original restricted boundary is zero iff its same-original-tail class is zero. -/
theorem productTotalOriginalConnecting_zero_iff
    (l : O ⟶ L) (r : L ⟶ P) (w : l ≫ r = 0)
    (hS : (ShortComplex.mk l r w).ShortExact) (n : ℤ)
    (ρ : P.X n ⟶ L.X n) (hρ : ρ ≫ r.f n = 𝟙 _) (κ : V ⟶ P.homology n) :
    κ ≫ hS.δ n (n + 1) (by change n + 1 = n + 1; rfl) = 0 ↔
      productTotalOriginalCycleError M hneg a s n
          (RelativeConnecting.classCycle (ShortComplex.mk l r w) hS n (n + 1) ρ hρ κ) ≫
            O.homologyπ (n + 1) = 0 := by
  rw [productTotalOriginalConnecting_homologyπ]
  constructor
  · intro h
    rw [h, comp_zero]
  · intro h
    apply (cancel_epi (RelativeConnecting.classCoverMap (ShortComplex.mk l r w) n κ)).1
    simpa only [Category.assoc, comp_zero] using h

end HomologicalComplex₂
