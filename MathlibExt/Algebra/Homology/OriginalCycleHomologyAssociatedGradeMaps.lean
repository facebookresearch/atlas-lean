/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalAssociatedStepCoefficientMaps
public import MathlibExt.Algebra.Homology.OriginalCycleHomologyImageFiltration

/-!
# Associated-step coefficient maps for original homology image filtrations

The filtration is the actual image of supplied original cycles in their original
boundary quotient. Each actual cochain map preserving two supplied cycle steps
induces a map of their associated-step quotients. The native original homology
comparison is compatible with these quotient maps, so the same original maps are
retained. No spectral-sequence page or expected graded isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (n : ℤ)

/-- **Actual associated step of two original cycle-image filtrations.**

For supplied \(P,Q\subseteq Z^nK\), use the actual quotient
\(P_H/(Q_H\cap P_H)\) inside the original cycle-boundary homology.

Source: derived here.
-/
abbrev OriginalCycleHomologyAssociatedStep
    (P Q : Submodule R (originalModuleCycles K n)) :=
  originalCycleHomologyFiltration n P ⧸ Submodule.originalStepSubmodule
    (originalCycleHomologyFiltration n P) (originalCycleHomologyFiltration n Q)

/-- **Actual coefficient map on the original homology associated step.**

For \(f:K\to L\) preserving supplied cycle steps \(P\to P'\), \(Q\to Q'\),
the actual original homology map induces
\(P_H/(Q_H\cap P_H)\to P'_H/(Q'_H\cap P'_H)\).

Source: derived here.
-/
def originalCycleHomologyAssociatedStepMap (f : K ⟶ L)
    (P Q : Submodule R (originalModuleCycles K n))
    (P' Q' : Submodule R (originalModuleCycles L n))
    (hP : P ≤ P'.comap (originalModuleCycleMap n f))
    (hQ : Q ≤ Q'.comap (originalModuleCycleMap n f)) :
    OriginalCycleHomologyAssociatedStep n P Q →ₗ[R] OriginalCycleHomologyAssociatedStep n P' Q' :=
  Submodule.originalAssociatedStepMap (originalModuleCycleHomologyMap n f)
    (originalCycleHomologyFiltration n P) (originalCycleHomologyFiltration n Q)
    (originalCycleHomologyFiltration n P') (originalCycleHomologyFiltration n Q')
    (originalCycleHomologyMap_filtration_le n f P P' hP)
    (originalCycleHomologyMap_filtration_le n f Q Q' hQ)

/-- **Actual original associated-step map retains its homology representative.**

For an actual \(x\in P_H\), its original associated class maps to the class
of \(H_Z^n(f)(x)\) in the actual target upper step.

Source: derived here.
-/
@[simp]
theorem originalCycleHomologyAssociatedStepMap_mk (f : K ⟶ L)
    (P Q : Submodule R (originalModuleCycles K n))
    (P' Q' : Submodule R (originalModuleCycles L n))
    (hP : P ≤ P'.comap (originalModuleCycleMap n f))
    (hQ : Q ≤ Q'.comap (originalModuleCycleMap n f))
    (x : originalCycleHomologyFiltration n P) :
    originalCycleHomologyAssociatedStepMap n f P Q P' Q' hP hQ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (Submodule.originalStepMap (originalModuleCycleHomologyMap n f)
          (originalCycleHomologyFiltration n P) (originalCycleHomologyFiltration n P')
          (originalCycleHomologyMap_filtration_le n f P P' hP) x) := rfl

/-- **Native original homology comparison retains filtration-image values.**

For an actual cycle \(z\in P\), native homology of the original cochain map
has the same target quotient value as the original coefficient cycle map.

Source: derived here.
-/
theorem nativeHomology_originalCycleFiltration_value (f : K ⟶ L)
    (z : originalModuleCycles K n) :
    ((originalModuleCycleHomologyIso K n).inv ≫ homologyMap f n ≫
      (originalModuleCycleHomologyIso L n).hom).hom
        (Submodule.Quotient.mk z) = Submodule.Quotient.mk (originalModuleCycleMap n f z) := by
  have h := originalModuleCycleHomologyMap_native n f
  have hh := congrArg (fun a => (originalModuleCycleHomologyIso K n).inv ≫ a) h
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hh
  have he := congrArg (fun a => a.hom (Submodule.Quotient.mk z)) hh
  exact he

end HomologicalComplex
