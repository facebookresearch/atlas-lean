/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeTriangle

/-!
# Original column readout of the transported native triangle

The native cone triangle of $B:Q\to A[1]$ is shifted by $-1$ and then
transported to $Q[-1]\to A\to M\to Q[-1][1]$. The shifted middle
inclusion has a minus sign. The actual signed cone chart also negates
the original $A$ coordinate; their two negatives cancel, yielding the
original column map $A\to M$.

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
local notation "M" => S.X₂
local notation "Q" => S.X₃
local notation "B" => originalConnectingMorphism K p ε hc hs
local notation "T" => originalShiftedConeTriangle K p ε hc hs
local notation "eA" => originalTriangleSecondIso K p ε hc hs
local notation "I" => originalConnectingConeMiddleIso K p ε hc hs

/-- **Actual original component of the transported middle triangle map.**

For the original completed column sequence $S_p=(A\xrightarrow{u}M\to Q)$,
the native shifted triangle and actual cone comparison satisfy
$I_nT_2^n(e_A^{-1})_n=u_n$. The native shift and signed cone-chart
negatives cancel on the original $A$ coordinate.

Source: derived here. -/
theorem originalTriangleColumn_component (n : ℤ) :
    eA.inv.f n ≫ T.mor₂.f n ≫ I.hom.f n = S.f.f n := by
  have hsign : (-1 : ℤ).negOnePow = -1 := by decide
  simp only [originalShiftedConeTriangle, Triangle.shiftFunctor_obj_mor₂,
    CochainComplex.mappingCone.triangle, HomologicalComplex.units_smul_f,
    CochainComplex.shiftFunctor_map_f', hsign, originalConeMiddleIso_hom_f]
  simp [originalTriangleSecondIso, originalConeSignedTermIso, originalConeSignedSwap,
    originalConnectingConeShiftTermIso, originalConnectingConeTermIso,
    originalExtensionToMiddleTerm, CochainComplex.mappingCone.inr,
    HomologicalComplex.homotopyCofiber.inrX,
    HomologicalComplex.homotopyCofiber.XIsoBiprod,
    CategoryTheory.shiftFunctorCompIsoId, CochainComplex.shiftFunctorAdd'_eq,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp]

/-- **Identification of the transported native triangle map with the original column.**

For the actual original column sequence $S_p$, the middle map of the
transported native B-cone triangle is exactly $u:A\to M$.
The equality is determined by its original signed coordinate components.

Source: derived here. -/
theorem originalColumnTriangle_mor₂_eq_column :
    (originalColumnTriangle K p ε hc hs).mor₂ = S.f := by
  apply HomologicalComplex.hom_ext
  intro n
  change eA.inv.f n ≫ T.mor₂.f n ≫ I.hom.f n = S.f.f n
  exact originalTriangleColumn_component K p ε hc hs n

end CochainComplex.NegativeCyclic
