/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeMiddleReaders
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# The actual original triangle of the shifted B cone

Start with the native mapping-cone triangle of the actual morphism
$B:Q\to A[1]$, then shift by $-1$. Native shift cancellation identifies
its second object with $A$, and the original signed cone–middle comparison
identifies its third object with $M$. Transporting the three actual
triangle maps gives an original triangle $Q[-1]\to A\to M\to Q$.

This construction supplies the maps and an explicit isomorphism of
triangles. It does not take a triangle or cone comparison as a premise.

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

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "A" => S.X₁
local notation "Q" => S.X₃
local notation "M" => S.X₂
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "I" => originalConnectingConeMiddleIso K p ε hc hs
local notation "F₋" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)

/-- **Actual shifted native B-cone triangle.**

For the original completed column sequence $S_p=(A\to M\to Q)$,
the native triangle of its actual morphism $B:Q\to A[1]$ is shifted by
$-1$, yielding $Q[-1]\to A[1][-1]\to C_B[-1]\to Q[-1][1]$.

Source: derived here. -/
def originalShiftedConeTriangle : Triangle (CochainComplex C ℤ) :=
  (Triangle.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).obj
    (CochainComplex.mappingCone.triangle B)

/-- **Actual shift cancellation on the original second triangle object.**

For the original first term $A$ of $S_p$, native shift addition gives
$e_A:A[1][-1]\cong A$, using $1+(-1)=0$ and the native zero-shift Iso.

Source: derived here. -/
def originalTriangleSecondIso :
    (originalShiftedConeTriangle K p ε hc hs).obj₂ ≅ A :=
  (CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) 1 (-1) (by omega)).app A

/-- **Actual object transport of the original cone triangle.**

For the actual shifted native B-cone triangle $T$, use identity on
$Q[-1]$, native $e_A:T_2\cong A$ and original $I:T_3\cong M$.
The transported triangle maps are the conjugates of the three native maps.

Source: derived here. -/
def originalColumnTriangle : Triangle (CochainComplex C ℤ) :=
  let T := originalShiftedConeTriangle K p ε hc hs
  let eA := originalTriangleSecondIso K p ε hc hs
  Triangle.mk (T.mor₁ ≫ eA.hom) (eA.inv ≫ T.mor₂ ≫ I.hom)
    (I.inv ≫ T.mor₃)

/-- **Explicit actual native-to-original triangle isomorphism.**

For the shifted native B-cone triangle $T$ and original transported
triangle, the object maps $(1,e_A,I)$ form an actual triangle Iso.
Each commutative square follows from the displayed conjugation and
the actual inverse identities of the native shift and cone comparisons.

Source: derived here. -/
def originalColumnTriangleIso :
    originalShiftedConeTriangle K p ε hc hs ≅ originalColumnTriangle K p ε hc hs := by
  let T := originalShiftedConeTriangle K p ε hc hs
  let eA := originalTriangleSecondIso K p ε hc hs
  refine Triangle.isoMk _ _ (Iso.refl _) eA I ?_ ?_ ?_
  · simp only [originalColumnTriangle, Iso.refl_hom, Category.id_comp]
  · simp only [originalColumnTriangle, Category.assoc, Iso.hom_inv_id_assoc]
  · simp only [originalColumnTriangle, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Functor.map_id, Category.comp_id]

/-- **Actual middle-map formula of the original transported triangle.**

For the original transported triangle, its second map is exactly
$A\xrightarrow{e_A^{-1}}T_2\xrightarrow{T_2\to T_3}T_3\xrightarrow{I}M$.
The formula retains the actual native triangle map and original cone comparison.

Source: derived here. -/
theorem originalColumnTriangle_mor₂ :
    (originalColumnTriangle K p ε hc hs).mor₂ =
      (originalTriangleSecondIso K p ε hc hs).inv ≫
        (originalShiftedConeTriangle K p ε hc hs).mor₂ ≫ I.hom :=
  rfl

/-- **Actual final-map formula of the original transported triangle.**

For the original transported triangle, its final map is exactly
$M\xrightarrow{I^{-1}}C_B[-1]\xrightarrow{T_3\to T_1[1]}Q[-1][1]$,
using the original native cone triangle and actual comparison inverse.

Source: derived here. -/
theorem originalColumnTriangle_mor₃ :
    (originalColumnTriangle K p ε hc hs).mor₃ =
      I.inv ≫ (originalShiftedConeTriangle K p ε hc hs).mor₃ :=
  rfl

end CochainComplex.NegativeCyclic
