/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalModuleCycleHomologyMapComparison

/-!
# Actual image filtrations on original cycle-boundary quotients

A supplied original cycle submodule defines its image in the original homology
quotient by the actual cycle projection. A cochain map preserving those supplied
submodules maps the original filtration image to its actual target image. Native
quotient maps then give the induced successive-quotient map. The conditions refer
to original cycles and boundaries, not an expected spectral-sequence target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (n : ℤ)

/-- **Original homology image of an actual cycle filtration step.**

For \(P\subseteq Z^nK\), use the actual image
\(P_H=P.map(Z^nK\to Z^nK/B^nK)\).

Source: derived here.
-/
def originalCycleHomologyFiltration (P : Submodule R (originalModuleCycles K n)) :
    Submodule R (originalModuleCycleHomology K n) :=
  P.map (originalModuleCycleHomologyProjection K n)

/-- **Original cochain maps preserve supplied filtration images.**

If the actual cycle restriction \(Z^n(f)\) sends \(P\) into \(Q\),
then the actual original quotient map sends \(P_H\) into \(Q_H\).

Source: derived here.
-/
theorem originalCycleHomologyMap_filtration_le (f : K ⟶ L)
    (P : Submodule R (originalModuleCycles K n)) (Q : Submodule R (originalModuleCycles L n))
    (hPQ : P ≤ Q.comap (originalModuleCycleMap n f)) :
    originalCycleHomologyFiltration n P ≤
      (originalCycleHomologyFiltration n Q).comap (originalModuleCycleHomologyMap n f) := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨originalModuleCycleMap n f z, hPQ hz, rfl⟩

/-- **Actual map of original filtered homology quotients.**

The supplied original filtration condition gives a native map
\(H_Z^n(K)/P_H\to H_Z^n(L)/Q_H\) induced by the actual cochain map.

Source: derived here.
-/
def originalFilteredCycleHomologyMap (f : K ⟶ L)
    (P : Submodule R (originalModuleCycles K n)) (Q : Submodule R (originalModuleCycles L n))
    (hPQ : P ≤ Q.comap (originalModuleCycleMap n f)) :
    originalModuleCycleHomology K n ⧸ originalCycleHomologyFiltration n P →ₗ[R]
      originalModuleCycleHomology L n ⧸ originalCycleHomologyFiltration n Q :=
  Submodule.mapQ (originalCycleHomologyFiltration n P) (originalCycleHomologyFiltration n Q)
    (originalModuleCycleHomologyMap n f) (originalCycleHomologyMap_filtration_le n f P Q hPQ)

/-- **Actual filtered quotient map retains each original cycle value.**

The actual map sends the double quotient class of \(z\in Z^nK\) to the
original double quotient class of \(f^n(z)\).

Source: derived here.
-/
@[simp]
theorem originalFilteredCycleHomologyMap_mk_cycle (f : K ⟶ L)
    (P : Submodule R (originalModuleCycles K n)) (Q : Submodule R (originalModuleCycles L n))
    (hPQ : P ≤ Q.comap (originalModuleCycleMap n f)) (z : originalModuleCycles K n) :
    originalFilteredCycleHomologyMap n f P Q hPQ
      (Submodule.Quotient.mk (Submodule.Quotient.mk z)) =
        Submodule.Quotient.mk (Submodule.Quotient.mk (originalModuleCycleMap n f z)) := rfl

/-- **Original filtration-image condition composes through actual cycle maps.**

For actual \(K\xrightarrow fL\xrightarrow gM\), preserving \(P\to Q\)
and \(Q\to U\) gives preservation of \(P\to U\) by \(f\,;\,g\).

Source: derived here.
-/
theorem originalCycleFiltration_comp_le (f : K ⟶ L) (g : L ⟶ M)
    (P : Submodule R (originalModuleCycles K n)) (Q : Submodule R (originalModuleCycles L n))
    (U : Submodule R (originalModuleCycles M n))
    (hPQ : P ≤ Q.comap (originalModuleCycleMap n f))
    (hQU : Q ≤ U.comap (originalModuleCycleMap n g)) :
    P ≤ U.comap (originalModuleCycleMap n (f ≫ g)) := by
  intro z hz
  rw [originalModuleCycleMap_comp]
  exact hQU (hPQ hz)

/-- **Actual original filtered quotient maps compose.**

The quotient map of \(f\,;\,g\) equals the actual quotient map of \(g\)
composed with that of \(f\), retaining original cycle representatives.

Source: derived here.
-/
theorem originalFilteredCycleHomologyMap_comp (f : K ⟶ L) (g : L ⟶ M)
    (P : Submodule R (originalModuleCycles K n)) (Q : Submodule R (originalModuleCycles L n))
    (U : Submodule R (originalModuleCycles M n))
    (hPQ : P ≤ Q.comap (originalModuleCycleMap n f))
    (hQU : Q ≤ U.comap (originalModuleCycleMap n g)) :
    originalFilteredCycleHomologyMap n (f ≫ g) P U
      (originalCycleFiltration_comp_le n f g P Q U hPQ hQU) =
        (originalFilteredCycleHomologyMap n g Q U hQU).comp
          (originalFilteredCycleHomologyMap n f P Q hPQ) := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective x
  rfl

end HomologicalComplex
