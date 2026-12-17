/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeSignedCharts

/-!
# Original differential of the signed native B cone

The actual native cone of $B:Q\to A[1]$, shifted by $-1$, has unsigned
matrix $\left(\begin{smallmatrix}d_Q&0\\-B&d_A\end{smallmatrix}\right)$.
The original signed coordinate chart $(q,a)\mapsto(-a,q)$ therefore
identifies its differential with the original extension matrix on
$A^n\oplus Q^n$.

Both coordinate equations use the original B component and the native
cone/shift projection formulas. No differential comparison is a premise.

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
local notation "C₋" => originalConnectingConeShift K p ε hc hs
local notation "e" n => originalConnectingConeShiftTermIso K p ε hc hs n
local notation "c" n => originalConeSignedTermIso K p ε hc hs n

/-- **Actual unsigned quotient-coordinate differential of the shifted cone.**

For the original $B:Q\to A[1]$ and actual native cone $C_B[-1]$, let
$e_n:C_B[-1]^n\cong Q^n\oplus A^n$ be the native term chart.
Its quotient-coordinate row is $\pi_Qe_{n+1}d=d_Q^n\pi_Qe_n$.

Source: derived here. -/
theorem originalConeUnsigned_d_fst (n : ℤ) :
    C₋.d n (n + 1) ≫ (e (n + 1)).hom ≫ biprod.fst =
      (e n).hom ≫ biprod.fst ≫ Q.d n (n + 1) := by
  have hsign : (-1 : ℤ).negOnePow = -1 := by decide
  have h := CochainComplex.mappingCone.d_fst_v B (n - 1) n (n + 1)
    (by omega) rfl
  simpa [originalConnectingConeShift, originalConnectingConeShiftTermIso,
    originalConnectingConeTermIso, originalConnectingCone,
    CochainComplex.shiftFunctor_obj_d', hsign, smul_smul,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    HomologicalComplex.homotopyCofiber.XIsoBiprod, Category.assoc] using congrArg (fun f => -f) h

/-- **Actual unsigned tail-coordinate differential of the shifted cone.**

For the original native cone and term charts $e_n$, let $B_n$ be the
original graded connecting component. The actual tail-coordinate row is
$\pi_Ae_{n+1}d=-B_n\pi_Qe_n+d_A^n\pi_Ae_n$.

Source: derived here. -/
theorem originalConeUnsigned_d_snd (n : ℤ) :
    C₋.d n (n + 1) ≫ (e (n + 1)).hom ≫ biprod.snd =
      -((e n).hom ≫ biprod.fst ≫ originalConnectingComponent K p ε hc hs n) +
        (e n).hom ≫ biprod.snd ≫ A.d n (n + 1) := by
  have hsign : (-1 : ℤ).negOnePow = -1 := by decide
  have h := CochainComplex.mappingCone.d_snd_v B (n - 1) n (by omega)
  have hB := originalConnectingMorphism_component K p ε hc hs n
  simpa [originalConnectingConeShift, originalConnectingConeShiftTermIso,
    originalConnectingConeTermIso, originalConnectingCone,
    CochainComplex.shiftFunctor_obj_d', hsign, smul_smul,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    HomologicalComplex.homotopyCofiber.XIsoBiprod, Category.assoc,
    Preadditive.comp_add, Preadditive.add_comp, hB] using congrArg (fun f => -f) h

/-- **Actual signed-chart differential square of the original extension.**

For the original column sequence and its actual native B cone, the
signed charts $c_n:C_B[-1]^n\cong A^n\oplus Q^n$ satisfy
$D_nc_n=c_{n+1}d_{C_B[-1]}^n$, where $D_n$ is the original extension matrix.

Source: derived here. -/
theorem originalConeSignedTermIso_comm (n : ℤ) :
    (c n).hom ≫ originalExtensionDifferential K p ε hc hs n =
      C₋.d n (n + 1) ≫ (c (n + 1)).hom := by
  apply biprod.hom_ext
  · simp only [Category.assoc, originalExtensionDifferential_fst,
      Preadditive.comp_add, originalConeSignedTermIso_fst,
      originalConeSignedTermIso_snd, Preadditive.neg_comp,
      Preadditive.comp_neg, originalConeUnsigned_d_snd, neg_add_rev,
      neg_neg, add_comm]
  · simp only [Category.assoc, originalExtensionDifferential_snd,
      originalConeSignedTermIso_snd, originalConeUnsigned_d_fst]

/-- **Earned actual signed native cone–extension isomorphism.**

For the original completed column sequence, the actual native cone
$C_B[-1]$ is isomorphic to its original split-coordinate extension $E$.
The isomorphism uses the actual signed charts and their proven
differential square, not a supplied cone comparison.

Source: derived here. -/
def originalConnectingConeExtensionIso :
    C₋ ≅ originalExtensionComplex K p ε hc hs :=
  HomologicalComplex.Hom.isoOfComponents (originalConeSignedTermIso K p ε hc hs)
    (fun n m hnm => by
      change n + 1 = m at hnm
      subst m
      exact originalConeSignedTermIso_comm K p ε hc hs n)

/-- **Earned actual native cone–middle comparison.**

For the original completed column sequence $A\to M\to Q$, its actual
native shifted cone satisfies $C_B[-1]\cong M$, using the signed native
cone charts followed by the original graded head-and-tail reconstruction.

Source: derived here. -/
def originalConnectingConeMiddleIso : C₋ ≅ S.X₂ :=
  originalConnectingConeExtensionIso K p ε hc hs ≪≫ originalExtensionIso K p ε hc hs

end CochainComplex.NegativeCyclic
