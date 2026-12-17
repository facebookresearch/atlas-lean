/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalProductWindowModuleTermAssembly
public import MathlibExt.Algebra.Homology.OriginalProductWindowCycleLiftInterface
import Mathlib.Tactic

/-!
# Actual original product-total window cycles assemble through their original cuts

Let $M$ be the given double complex over opposite $R$-modules, indexed by the
two original integer axes. Assume its native total exists and its resolution
cells in negative second degree vanish. Fix the original tail cutoff $p$.
The native integer-window functor uses the original computed interval maps;
the original tail-to-window maps are unchanged.

For unchanged lower cutoff, the computed interval map equals the existing
finite-band restriction, by their original epic tail-projection characteristics.
The actual original tail-term and module-window assembly then applies to those
same native window maps. Every compatible family of their actual cycle
representatives lifts through all original cuts to an original tail cycle.
No cycle-lifting condition, model comparison or infinity target is an input.
Selecting compatible representatives of homology or image classes remains a
separate step.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {I : Type*} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C) [∀ i, HasProduct (X i)]
  (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

/-- **The original unchanged-lower-cutoff interval map is native restriction.**
Both cochain maps have the same characteristic after the original epic
projection from the cutoff-$p$ tail to the larger band $[p,P)$.

Source: derived here. -/
lemma originalWindowIntervalMap_eq_nativeRestriction
    (p N P : ℕ) (hpN : p ≤ N) (hpP : p ≤ P) (hNP : N ≤ P) :
    countableProductBandIntervalMap K X χ b a hrow p P hpP p N hpN (le_refl p) hNP =
      countableProductBandRestriction K X χ b a hrow p N P hNP := by
  apply (cancel_epi (countableProductBandProjection K X χ b a hrow p P)).1
  rw [countableProductBandIntervalMap_projection, countableProductTailMap_self,
    Category.id_comp, countableProductBandProjection_restriction]

end HomologicalComplex

namespace HomologicalComplex₂

variable {R : Type*} [Ring R]
  (M : HomologicalComplex₂ (ModuleCat R)ᵒᵖ (.down ℤ) (.down ℤ))
  [M.HasTotal (.down ℤ)]
  (hneg : ∀ i q : ℤ, q < 0 → IsZero ((M.X i).X q)) (p : ℕ) (n : ℤ)

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hrow" => productTotalNatDifferential_rows M hneg

/-- **Compatible actual original window cycles lift through every original cut.**
For the given $M$, the actual native total and negative-resolution vanishing
earn the original term charts. The same native interval maps and tail cuts
therefore satisfy the actual cycle-representative lifting property.

Source: derived here. -/
lemma productTotalOriginalWindowCycleRepresentatives_lift :
    HasOriginalWindowCycleRepresentativeLifts M hneg p n := by
  letI : ∀ i, HasProduct (X i) := fun i => productTotalNatHasProduct M hneg i
  intro w hw
  have hw' : ∀ r,
      (originalProductWindowBond K X χ b a hrow p r).f n (w (r + 1)).val = (w r).val := by
    intro r
    have h := congrArg
      (fun z : originalWindowModuleCycles M hneg p n r => z.val) (hw r)
    change (countableProductBandIntervalMap K X χ b a hrow
        p (p + (r + 1) + 1) (by omega) p (p + r + 1) (by omega)
        (le_refl p) (by omega)).f n (w (r + 1)).val = (w r).val at h
    rw [originalWindowIntervalMap_eq_nativeRestriction] at h
    exact h
  obtain ⟨z, hz⟩ := compatibleOriginalProductWindowCycles_lift K X χ b a hrow p n w hw'
  refine ⟨z, ?_⟩
  intro r
  apply Subtype.ext
  change (countableProductBandProjection K X χ b a hrow p (p + r + 1)).f n z.val =
    (w r).val
  exact hz r

end HomologicalComplex₂
