/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeDifferential

/-!
# Original column and quotient readers of the actual cone comparison

The actual cone–middle comparison is the signed native cone term chart
followed by the original reconstruction $t_n=u_n\pi_A+s_n\pi_Q$.
Its quotient readout is exactly the original $Q$ coordinate of the
native cone; its inverse tail readout is the negative original $A$
coordinate. These are the original short-sequence maps underlying SBI.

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
local notation "spl" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "C₋" => originalConnectingConeShift K p ε hc hs
local notation "e" n => originalConnectingConeShiftTermIso K p ε hc hs n
local notation "c" n => originalConeSignedTermIso K p ε hc hs n
local notation "I" => originalConnectingConeMiddleIso K p ε hc hs

/-- **Original component formula of the cone–middle comparison.**

For the actual column sequence $S_p=(A\to M\to Q)$ and shifted native
B cone $C_B[-1]$, the comparison component is exactly
$I_n=t_nc_n$, the signed native chart followed by the original reconstruction.

Source: derived here. -/
theorem originalConeMiddleIso_hom_f (n : ℤ) :
    I.hom.f n = (c n).hom ≫ originalExtensionToMiddleTerm K p ε hc hs n :=
  rfl

/-- **Original quotient readout of the cone comparison.**

For the original column sequence and its actual cone comparison
$I:C_B[-1]\cong M$, the original quotient satisfies
$q_nI_n=\pi_Qe_n$, with no new quotient object or map.

Source: derived here. -/
@[reassoc]
theorem originalConeMiddleIso_quotient (n : ℤ) :
    I.hom.f n ≫ S.g.f n = (e n).hom ≫ biprod.fst := by
  have hzero : S.f.f n ≫ S.g.f n = 0 := by
    exact congrArg (fun f => f.f n) S.zero
  rw [originalConeMiddleIso_hom_f, originalExtensionToMiddleTerm]
  have h : biprod.desc (S.f.f n) (spl n).s ≫ S.g.f n = biprod.snd := by
    apply biprod.hom_ext'
    · simp only [Category.assoc, biprod.inl_desc_assoc, hzero, biprod.inl_snd]
    · simp only [Category.assoc, biprod.inr_desc_assoc, (spl n).s_g, biprod.inr_snd]
  rw [Category.assoc, h, originalConeSignedTermIso_snd]

/-- **Original tail-retraction readout of the cone comparison.**

For the actual cone comparison and original graded tail retraction
$r_n:M^n\to A^n$, the readout is $r_nI_n=-\pi_Ae_n$.
The sign is the actual negative $A$ coordinate in the native signed chart.

Source: derived here. -/
@[reassoc]
theorem originalConeMiddleIso_tail (n : ℤ) :
    I.hom.f n ≫ (spl n).r = -((e n).hom ≫ biprod.snd) := by
  rw [originalConeMiddleIso_hom_f, originalExtensionToMiddleTerm]
  have h : biprod.desc (S.f.f n) (spl n).s ≫ (spl n).r = biprod.fst := by
    apply biprod.hom_ext'
    · simp only [Category.assoc, biprod.inl_desc_assoc, (spl n).f_r, biprod.inl_fst]
    · simp only [Category.assoc, biprod.inr_desc_assoc, (spl n).s_r, biprod.inr_fst]
  rw [Category.assoc, h, originalConeSignedTermIso_fst]

/-- **Original middle component recovered by its cone coordinates.**

For the actual original sequence $S_p$ and cone comparison $I$, the
two original coordinate maps reconstruct $I_n$:
$I_n=-u_n\pi_Ae_n+s_n\pi_Qe_n$.

Source: derived here. -/
theorem originalConeMiddleIso_reconstruct (n : ℤ) :
    I.hom.f n = -((e n).hom ≫ biprod.snd ≫ S.f.f n) +
      (e n).hom ≫ biprod.fst ≫ (spl n).s := by
  rw [originalConeMiddleIso_hom_f, originalExtensionToMiddleTerm, biprod.desc_eq]
  simp only [Preadditive.comp_add, Category.assoc, originalConeSignedTermIso_fst_assoc,
    originalConeSignedTermIso_snd_assoc, Preadditive.neg_comp]

end CochainComplex.NegativeCyclic
