/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientReindex

/-!
# Original shifted identity classes detect homotopy coefficients

Let \(C\) be preadditive, let \(L\) be a cochain complex, and let
\(n\in\mathbb Z\). The native cocycle corresponding to
\(1:L[n]\to L[n]\) gives an original class
\(\epsilon_n\in H^n\operatorname{Hom}^{\bullet}(L[n],L)\). Its native
homotopy chart is \(1_{Q(L[n])}\).

For any actual coefficient map \(\rho:A\to\operatorname{End}(Q(L[n]))\),
the chart of \(a\epsilon_n\) is exactly \(\rho(a)\). This detects equality
and zero of coefficients in the actual endomorphism ring. It places no
faithfulness requirement on the action for a separately fixed source complex.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (L : CochainComplex C ℤ) (n : ℤ)

/-- **The original shifted identity cocycle class.**
For \(n\in\mathbb Z\), the native shifted-Hom equivalence sends
\(1:L[n]\to L[n]\) to a cocycle of degree \(n\) from \(L[n]\) to \(L\).
Its class lies in the original native Hom-complex quotient.

Source: derived here.
-/
def shiftedIdentityClass : CohomologyClass (L⟦n⟧) L n :=
  CohomologyClass.mk (Cocycle.equivHomShift (𝟙 (L⟦n⟧)))

/-- **The shifted identity class has its native identity reader.**
The original class \(\epsilon_n\in H^n\operatorname{Hom}^{\bullet}(L[n],L)\)
maps to \(1_{Q(L[n])}\) under the native class-to-homotopy additive chart.

Source: derived here.
-/
theorem homAddEquiv_shiftedIdentityClass :
    CohomologyClass.homAddEquiv (L⟦n⟧) L n (shiftedIdentityClass L n) =
      𝟙 ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) := by
  change CohomologyClass.toHom
      (CohomologyClass.mk (Cocycle.equivHomShift (𝟙 (L⟦n⟧)))) = _
  rw [CohomologyClass.toHom_mk, AddEquiv.symm_apply_apply, Functor.map_id]

variable {A : Type uA} [Ring A]
  (ρ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))

/-- **The identity class reads an actual homotopy coefficient.**
For \(\rho:A\to\operatorname{End}(Q(L[n]))\), the native chart of
\(a\epsilon_n\) is exactly the underlying homotopy morphism of \(\rho(a)\).
The coefficient module is the native transported class module.

Source: derived here.
-/
theorem homAddEquiv_smul_shiftedIdentityClass (a : A) :
    letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
    CohomologyClass.homAddEquiv (L⟦n⟧) L n (a • shiftedIdentityClass L n) =
      (ρ a).asHom := by
  letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
  rw [homAddEquiv_homotopyCoefficients, homAddEquiv_shiftedIdentityClass,
    Category.id_comp]

/-- **The identity class detects equality of actual coefficients.**
For the actual map \(\rho\), equality \(a\epsilon_n=b\epsilon_n\) is
equivalent to \(\rho(a)=\rho(b)\). The statement concerns the actual
homotopy-endomorphism images, not injectivity of an arbitrary coefficient map.

Source: derived here.
-/
theorem smul_shiftedIdentityClass_eq_iff (a b : A) :
    letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
    a • shiftedIdentityClass L n = b • shiftedIdentityClass L n ↔ ρ a = ρ b := by
  letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
  constructor
  · intro h
    have h' := congrArg (CohomologyClass.homAddEquiv (L⟦n⟧) L n) h
    rw [homAddEquiv_smul_shiftedIdentityClass, homAddEquiv_smul_shiftedIdentityClass] at h'
    exact End.ext h'
  · intro h
    exact homotopyCoefficients_eq (L⟦n⟧) L n ρ a b h (shiftedIdentityClass L n)

/-- **The identity class has the exact coefficient-kernel criterion.**
For \(\rho:A\to\operatorname{End}(Q(L[n]))\), the original shifted identity
class is killed by \(a\) exactly when \(\rho(a)=0\).

Source: derived here.
-/
theorem smul_shiftedIdentityClass_eq_zero_iff (a : A) :
    letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
    a • shiftedIdentityClass L n = 0 ↔ ρ a = 0 := by
  letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
  have h := smul_shiftedIdentityClass_eq_iff L n ρ a 0
  simpa only [zero_smul, map_zero] using h

/-- **A nonzero actual homotopy coefficient has a nonzero original class image.**
If \(\rho(a)\ne0\), then \(a\epsilon_n\ne0\) in the original degree-\(n\)
Hom-complex class group. No nonzero-homology premise is needed.

Source: derived here.
-/
theorem smul_shiftedIdentityClass_ne_zero (a : A) (ha : ρ a ≠ 0) :
    letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
    a • shiftedIdentityClass L n ≠ 0 := by
  letI := moduleOfHomotopyCoefficients (L⟦n⟧) L n ρ
  exact fun h => ha ((smul_shiftedIdentityClass_eq_zero_iff L n ρ a).1 h)

/-- **All original source-complex actions detect zero of the actual coefficient.**
For fixed \(L,n,\rho\), the coefficient \(a\) kills every class from every
cochain source \(K\) exactly when \(\rho(a)=0\). The shifted identity source
supplies the reverse implication; no fixed-source action is declared faithful.

Source: derived here.
-/
theorem all_source_homotopyCoefficients_eq_zero_iff (a : A) :
    (∀ (K : CochainComplex C ℤ) (x : CohomologyClass K L n),
      letI := moduleOfHomotopyCoefficients K L n ρ
      a • x = 0) ↔ ρ a = 0 := by
  constructor
  · intro h
    exact (smul_shiftedIdentityClass_eq_zero_iff L n ρ a).1
      (h (L⟦n⟧) (shiftedIdentityClass L n))
  · intro h K x
    letI := moduleOfHomotopyCoefficients K L n ρ
    apply (CohomologyClass.homAddEquiv K L n).injective
    rw [homAddEquiv_homotopyCoefficients, h]
    simp

end CochainComplex.HomComplex
