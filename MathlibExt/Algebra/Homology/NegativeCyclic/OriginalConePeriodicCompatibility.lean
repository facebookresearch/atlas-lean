/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConeMiddleReaders
public import MathlibExt.Algebra.Homology.NegativeCyclic.PeriodicLocalization

/-!
# Original cone comparison and periodic column localization

The original middle term of the completed column sequence is $N_p[2]$.
Its actual negative-to-periodic map is $j_p[2]:N_p[2]\to\operatorname{Per}_p[2]$.
Composing the actual native cone–middle comparison with this original map
gives a concrete map from the original shifted B cone into the periodic
object. The original column square identifies its first-term map with
the earned invertible periodic column map.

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
  [HasColimit (periodicTower K ε p hc hs)]
  [HasColimit (periodicTower K ε (p + 1) hc hs)]

local notation "S₂" => CochainComplex.shiftFunctor C (2 : ℤ)
local notation "N" q => weightedProductComplex K ε hc hs q
local notation "P" q => periodicComplex K ε q hc hs
local notation "C₋" => originalConnectingConeShift K p ε hc hs
local notation "I" => originalConnectingConeMiddleIso K p ε hc hs

/-- **Original native cone map into the periodic completed middle term.**

For original mixed cochains over an Abelian category with countable
products, assume the indicated actual periodic colimits exist. The map
$C_B[-1]\to\operatorname{Per}_p[2]$ is the actual cone–middle comparison
followed by the original shifted map $j_p[2]:N_p[2]\to\operatorname{Per}_p[2]$.

Source: derived here. -/
def originalConeToPeriodic : C₋ ⟶ S₂.obj (P p) :=
  I.hom ≫ S₂.map (negativeToPeriodic K ε p hc hs)

/-- **Original degree readout of the cone-to-periodic map.**

For the actual cone-to-periodic map and original signed cone chart $e_n$,
its degree-$n$ formula is the original middle reconstruction followed by
$j_p^{n+2}$. It retains the original column and graded head-section maps.

Source: derived here. -/
theorem originalConeToPeriodic_f (n : ℤ) :
    (originalConeToPeriodic K p ε hc hs).f n =
      I.hom.f n ≫ (negativeToPeriodic K ε p hc hs).f (n + 2) :=
  rfl

/-- **Original completed column square in the periodic target.**

For the original completed column sequence and actual periodic colimits,
the original maps satisfy $j_p[2]u_p=U_pj_{p+1}$, where
$U_p:\operatorname{Per}_{p+1}\to\operatorname{Per}_p[2]$ is the actual invertible
periodic column map, constructed from original finite-pole transitions.

Source: derived here. -/
@[reassoc]
theorem originalColumnToPeriodic_square :
    weightedColumnShiftHom K ε hc hs p ≫ S₂.map (negativeToPeriodic K ε p hc hs) =
      negativeToPeriodic K ε (p + 1) hc hs ≫ periodicColumnMap K ε p hc hs :=
  (negativeToPeriodic_column K ε p hc hs).symm

/-- **Original periodic first-term readout through the cone comparison.**

For the actual cone comparison $I:C_B[-1]\cong N_p[2]$, its inverse maps
the original first term into the cone. The original periodic map then
satisfies $j_p[2]II^{-1}u_p=U_pj_{p+1}$, with only the two actual inverse
cone comparisons inserted in the original column square.

Source: derived here. -/
@[reassoc]
theorem originalConeFirstTerm_toPeriodic :
    weightedColumnShiftHom K ε hc hs p ≫ I.inv ≫
        originalConeToPeriodic K p ε hc hs =
      negativeToPeriodic K ε (p + 1) hc hs ≫ periodicColumnMap K ε p hc hs := by
  simp only [originalConeToPeriodic, Category.assoc, Iso.inv_hom_id_assoc]
  exact originalColumnToPeriodic_square K p ε hc hs

/-- **Original periodic first-term inverse readout.**

For the same actual cone and periodic maps, the original first-term map
followed by the inverse earned periodic column Iso is exactly
$j_{p+1}:N_{p+1}\to\operatorname{Per}_{p+1}$.

Source: derived here. -/
@[reassoc]
theorem originalConeFirstTerm_toPeriodic_inverse :
    weightedColumnShiftHom K ε hc hs p ≫ I.inv ≫
        originalConeToPeriodic K p ε hc hs ≫ (periodicColumnIso K ε p hc hs).inv =
      negativeToPeriodic K ε (p + 1) hc hs := by
  rw [originalConeFirstTerm_toPeriodic_assoc]
  rw [periodicColumnMap_eq_iso, Iso.hom_inv_id, Category.comp_id]

end CochainComplex.NegativeCyclic
