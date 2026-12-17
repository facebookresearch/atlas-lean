/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalTriangleQuotientReadout
public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Distinguishedness of the actual original column triangle

The original B-cone triangle is a native mapping-cone triangle. Shifting
it by $-1$ preserves distinguishedness in the homotopy category. Native
compatibility of triangle mapping with shifts, followed by the actual
original triangle isomorphism, transports distinguishedness to the
original column triangle.

No distinguished-triangle premise is imposed on the original column
maps; the proof starts from the actual native cone triangle.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "πh" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- **Actual original column triangle in the homotopy category.**

For the original completed column sequence $S_p=(A\to M\to Q)$,
the actual transported triangle maps to
$\overline{Q[-1]}\to\overline A\to\overline M\to\overline{Q[-1]}[1]$
under the native quotient functor.

Source: derived here. -/
def originalColumnTriangleh : Triangle (HomotopyCategory C (ComplexShape.up ℤ)) :=
  πh.mapTriangle.obj (originalColumnTriangle K p ε hc hs)

/-- **Actual shift-compatible native comparison of the original cone triangles.**

For the original B-cone triangle, the native quotient functor gives an
actual isomorphism from the image of its shifted cochain triangle to
the $-1$ shift of its homotopy-category triangle.

Source: derived here. -/
def originalShiftedConeTrianglehIso :
    πh.mapTriangle.obj (originalShiftedConeTriangle K p ε hc hs) ≅
      (Triangle.shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (-1 : ℤ)).obj
        (CochainComplex.mappingCone.triangleh B) :=
  (πh.mapTriangleCommShiftIso (-1 : ℤ)).app (CochainComplex.mappingCone.triangle B)

/-- **Earned distinguishedness of the actual original column triangle.**

For original closed square-zero mixed cochains over an Abelian category
with countable products, the actual original column triangle is
distinguished in the homotopy category. The proof uses the native cone,
its native shift, and the actual original cone–triangle comparison.

Source: derived here. -/
theorem originalColumnTriangleh_distinguished :
    originalColumnTriangleh K p ε hc hs ∈
      distTriang (HomotopyCategory C (ComplexShape.up ℤ)) := by
  have hcone := HomotopyCategory.mappingCone_triangleh_distinguished B
  have hshift := HomotopyCategory.Pretriangulated.shift_distinguished_triangle
    (CochainComplex.mappingCone.triangleh B) hcone (-1 : ℤ)
  have himage := (distinguished_iff_of_iso
    (originalShiftedConeTrianglehIso K p ε hc hs)).2 hshift
  exact (distinguished_iff_of_iso
    (πh.mapTriangle.mapIso (originalColumnTriangleIso K p ε hc hs))).1 himage

end CochainComplex.NegativeCyclic
