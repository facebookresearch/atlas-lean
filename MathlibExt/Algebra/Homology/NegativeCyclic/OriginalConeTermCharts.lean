/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalExtensionMatrix
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Actual native cone terms of the original shifted B morphism

For the original column sequence $A\to M\to Q$, the actual shifted
connecting morphism $B:Q\to A[1]$ has cone terms
$\operatorname{Cone}(B)^j\cong Q^{j+1}\oplus A[1]^j$.
After shifting the cone by $-1$, its terms identify with
$Q^n\oplus A^n$. The term charts are actual native cone and shift
isomorphisms, before imposing the differential comparison with the
original extension matrix.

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
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "A₁" => (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj A

/-- **Actual native mapping cone of the original B morphism.**

For the actual completed column sequence $S_p=(A\to M\to Q)$ over an
Abelian category with countable products, let $B:Q\to A[1]$ be its
constructed original connecting morphism. The actual cone is
$C_B=\operatorname{Cone}(B)$, using the native mapping-cone construction.

Source: derived here. -/
def originalConnectingCone : CochainComplex C ℤ :=
  CochainComplex.mappingCone B

/-- **Actual binary-biproduct chart of an original native cone term.**

For $C_B=\operatorname{Cone}(B)$ of the actual original morphism
$B:Q\to A[1]$, the native term chart is
$C_B^j\cong Q^{j+1}\oplus A[1]^j$ in every integer degree $j$.

Source: derived here. -/
def originalConnectingConeTermIso (j : ℤ) :
    (originalConnectingCone K p ε hc hs).X j ≅ Q.X (j + 1) ⊞ A₁.X j :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod B j (j + 1)
    (ComplexShape.up_mk j (j + 1) rfl)

/-- **Actual negative-one shift of the original native cone.**

For the actual original connecting morphism $B:Q\to A[1]$, define
$C_B[-1]$ by the native cochain shift. Its terms will be read in the
original unshifted degrees of $A$ and $Q$.

Source: derived here. -/
def originalConnectingConeShift : CochainComplex C ℤ :=
  (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).obj
    (originalConnectingCone K p ε hc hs)

/-- **Actual unshifted-term chart of the shifted original cone.**

For the original $B:Q\to A[1]$ and native cone $C_B$, the exact degree
and binary-biproduct charts give $C_B[-1]^n\cong Q^n\oplus A^n$.
No cone or middle-complex comparison is supplied as a hypothesis.

Source: derived here. -/
def originalConnectingConeShiftTermIso (n : ℤ) :
    (originalConnectingConeShift K p ε hc hs).X n ≅ Q.X n ⊞ A.X n :=
  (originalConnectingCone K p ε hc hs).shiftFunctorObjXIso (-1) n (n - 1) (by omega) ≪≫
    originalConnectingConeTermIso K p ε hc hs (n - 1) ≪≫
    biprod.mapIso (Q.XIsoOfEq (by omega : (n - 1) + 1 = n))
      (A.shiftFunctorObjXIso 1 (n - 1) n (by omega))

end CochainComplex.NegativeCyclic
