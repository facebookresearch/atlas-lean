/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeTermCharts

/-!
# Original signed coordinate charts of the shifted B cone

The actual native cone of $B:Q\to A[1]$, shifted by $-1$, has terms
$Q^n\oplus A^n$. Its differential has the original diagonal differentials
and negative connecting component. Swapping the two coordinates and
negating the $A$ coordinate gives the original extension order
$A^n\oplus Q^n$ and the positive connecting component.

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
local notation "C₋" => originalConnectingConeShift K p ε hc hs
local notation "e" n => originalConnectingConeShiftTermIso K p ε hc hs n

/-- **Actual signed swap of original split coordinates.**

For the original column sequence $A\to M\to Q$, the signed swap in
degree $n$ is $\sigma_n:Q^n\oplus A^n\cong A^n\oplus Q^n$,
given by $(q,a)\mapsto(-a,q)$. Its inverse is $(a,q)\mapsto(q,-a)$.

Source: derived here. -/
def originalConeSignedSwap (n : ℤ) : Q.X n ⊞ A.X n ≅ A.X n ⊞ Q.X n :=
  biprod.braiding (Q.X n) (A.X n) ≪≫
    biprod.mapIso (-(Iso.refl (A.X n))) (Iso.refl (Q.X n))

/-- **Actual signed native cone term chart.**

For the original connecting morphism $B:Q\to A[1]$ and native cone
$C_B[-1]$, the signed chart $c_n:C_B[-1]^n\cong A^n\oplus Q^n$
is the original native cone/shift chart followed by $(q,a)\mapsto(-a,q)$.

Source: derived here. -/
def originalConeSignedTermIso (n : ℤ) : C₋.X n ≅ originalExtensionTerm K p ε hc hs n :=
  e n ≪≫ originalConeSignedSwap K p ε hc hs n

/-- **Original first-coordinate readout of the signed chart.**

For the actual signed chart $c_n:C_B[-1]^n\cong A^n\oplus Q^n$,
the first projection is $\pi_Ac_n=-\pi_Ae_n$, where
$e_n:C_B[-1]^n\cong Q^n\oplus A^n$ is the native unsigned chart.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalConeSignedTermIso_fst (n : ℤ) :
    (originalConeSignedTermIso K p ε hc hs n).hom ≫ biprod.fst =
      -((e n).hom ≫ biprod.snd) := by
  simp [originalConeSignedTermIso, originalConeSignedSwap, Category.assoc,
    Preadditive.neg_iso_hom]

/-- **Original second-coordinate readout of the signed chart.**

For the same signed chart $c_n$ and original unsigned chart $e_n$,
the second projection is $\pi_Qc_n=\pi_Qe_n$.
The original quotient coordinate is unchanged.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalConeSignedTermIso_snd (n : ℤ) :
    (originalConeSignedTermIso K p ε hc hs n).hom ≫ biprod.snd =
      (e n).hom ≫ biprod.fst := by
  simp [originalConeSignedTermIso, originalConeSignedSwap, Category.assoc,
    Preadditive.neg_iso_hom]

end CochainComplex.NegativeCyclic
