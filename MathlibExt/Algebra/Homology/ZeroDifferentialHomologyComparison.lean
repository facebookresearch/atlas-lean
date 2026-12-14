/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The native homology chart of a zero-differential integer complex

The chart is the native inverse cycle-class projection followed by the
native cycle inclusion isomorphism. It retains its projection formula
and every actual complex-map component. This is used on the actual row
homology complexes of a split CE resolution, without assuming exactness
of the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native comparison on an actual zero-differential chain complex. -/
def zeroDifferentialHomologyIso (K : ChainComplex C ℤ)
    (hd : ∀ i j : ℤ, K.d i j = 0) (p : ℤ) : K.homology p ≅ K.X p :=
  (K.isoHomologyπ (p + 1) p
    ((ComplexShape.down ℤ).prev_eq' (by rfl)) (hd _ _)).symm ≪≫
    K.iCyclesIso p (p - 1)
      ((ComplexShape.down ℤ).next_eq'
        (show p - 1 + 1 = p from sub_add_cancel p 1)) (hd _ _)

/-- The chart retains the actual cycle inclusion and class projection. -/
@[reassoc]
theorem zeroDifferentialHomologyIso_projection (K : ChainComplex C ℤ)
    (hd : ∀ i j : ℤ, K.d i j = 0) (p : ℤ) :
    K.homologyπ p ≫ (zeroDifferentialHomologyIso K hd p).hom = K.iCycles p := by
  simp only [zeroDifferentialHomologyIso, Iso.trans_hom, Iso.symm_hom,
    isoHomologyπ_hom_inv_id_assoc, iCyclesIso_hom]

/-- The same native chart commutes with the component of every actual
map of zero-differential complexes. -/
@[reassoc]
theorem zeroDifferentialHomologyIso_naturality {K L : ChainComplex C ℤ}
    (hdK : ∀ i j : ℤ, K.d i j = 0) (hdL : ∀ i j : ℤ, L.d i j = 0)
    (a : K ⟶ L) (p : ℤ) :
    HomologicalComplex.homologyMap a p ≫ (zeroDifferentialHomologyIso L hdL p).hom =
      (zeroDifferentialHomologyIso K hdK p).hom ≫ a.f p := by
  letI : IsIso (K.homologyπ p) :=
    K.isIso_homologyπ (p + 1) p
      ((ComplexShape.down ℤ).prev_eq' (by rfl)) (hdK _ _)
  apply (cancel_epi (K.homologyπ p)).1
  rw [← Category.assoc, homologyπ_naturality, Category.assoc,
    zeroDifferentialHomologyIso_projection, cyclesMap_i,
    ← zeroDifferentialHomologyIso_projection, Category.assoc]

end HomologicalComplex
