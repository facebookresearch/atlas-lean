/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalTriangleColumnReadout

/-!
# Original quotient readout of the transported native B triangle

The last map of the transported triangle lands in $Q[-1][1]$. Native
shift cancellation identifies this target with the original quotient
$Q$. Its cone-coordinate readout is the original quotient projection;
the negative native cone boundary and negative triangle shift cancel.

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
local notation "Q" => S.X₃
local notation "T" => originalShiftedConeTriangle K p ε hc hs
local notation "I" => originalConnectingConeMiddleIso K p ε hc hs

/-- **Actual final-target shift cancellation of the original triangle.**

For the original completed column sequence with quotient $Q$, native
shift addition gives $e_Q:Q[-1][1]\cong Q$, using $(-1)+1=0$.
This is the actual target comparison of the transported native triangle.

Source: derived here. -/
def originalTriangleFinalIso :
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj
      ((originalColumnTriangle K p ε hc hs).obj₁) ≅ Q :=
  (CategoryTheory.shiftFunctorCompIsoId (CochainComplex C ℤ) (-1) 1 (by omega)).app Q

/-- **Original native-cone final-arrow quotient readout.**

For the original shifted native B-cone triangle $T$ and actual cone
comparison $I:T_3\cong M$, the final map satisfies
$e_QT_3= q I$, with $q:M\to Q$ the original quotient projection.

Source: derived here. -/
theorem originalTriangleFinal_cone_readout (n : ℤ) :
    T.mor₃.f n ≫ (originalTriangleFinalIso K p ε hc hs).hom.f n =
      I.hom.f n ≫ S.g.f n := by
  rw [originalConeMiddleIso_quotient]
  have hsign : (-1 : ℤ).negOnePow = -1 := by decide
  simp [originalShiftedConeTriangle, originalTriangleFinalIso,
    originalColumnTriangle, CochainComplex.mappingCone.triangle,
    Triangle.shiftFunctor_obj_mor₃, hsign,
    CochainComplex.shiftFunctor_map_f', Cocycle.homOf,
    Cochain.rightShift_v, CochainComplex.mappingCone.fst,
    originalConnectingConeShiftTermIso, originalConnectingConeTermIso,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    CategoryTheory.shiftFunctorCompIsoId, Category.assoc,
    Preadditive.comp_neg, Preadditive.neg_comp]

/-- **Identification of the actual transported final map with the original quotient.**

For the actual original completed column sequence, the transported native
triangle satisfies $e_Q\,\mathrm{mor}_3=q:M\to Q$.
Thus the same original quotient, rather than a separately chosen map,
is the final-arrow readout after native shift cancellation.

Source: derived here. -/
theorem originalColumnTriangle_mor₃_eq_quotient :
    (originalColumnTriangle K p ε hc hs).mor₃ ≫
      (originalTriangleFinalIso K p ε hc hs).hom = S.g := by
  apply HomologicalComplex.hom_ext
  intro n
  change I.inv.f n ≫ T.mor₃.f n ≫
    (originalTriangleFinalIso K p ε hc hs).hom.f n = S.g.f n
  rw [originalTriangleFinal_cone_readout, ← Category.assoc]
  have h := congrArg (fun f => f.f n) I.inv_hom_id
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.id_comp] using congrArg (fun f => f ≫ S.g.f n) h

end CochainComplex.NegativeCyclic
