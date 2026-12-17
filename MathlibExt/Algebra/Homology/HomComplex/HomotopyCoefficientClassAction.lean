/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Homotopy endomorphism coefficients on original Hom-complex classes

Let \(C\) be preadditive, let \(K,L\) be cochain complexes in \(C\), and let
\(n\in\mathbb Z\). Write \(Q\) for the native homotopy quotient. A ring map
\(\rho:A\to\operatorname{End}(Q(L[n]))\) gives an action on the original
\(H^n\operatorname{Hom}^{\bullet}(K,L)\). Under the native class chart, the
action is \(\xi\mapsto\rho(a)\circ\xi\), written \(\xi\gg\rho(a)\) in Lean.

The module is transported from the native endomorphism action on hom groups.
The class quotient, its original Hom complex, and its native homology remain
the existing objects. Endomorphism multiplication uses reversed categorical
composition, so this is a left module over the possibly noncommutative ring
\(A\). The ring and hom universes are independent, and every integer degree
is allowed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L : CochainComplex C ℤ) (n : ℤ)
  {A : Type uA} [Ring A]
  (ρ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))

/-- **Coefficients from actual homotopy endomorphisms.**
For preadditive \(C\), cochain complexes \(K,L\), and \(n\in\mathbb Z\), a
ring map \(\rho:A\to\operatorname{End}(Q(L[n]))\) makes the original Hom-complex
class group an \(A\)-module. The action transports native postcomposition on
\(\operatorname{Hom}(QK,Q(L[n]))\) through the native additive class chart.

Source: derived here.
-/
def moduleOfHomotopyCoefficients : Module A (CohomologyClass K L n) := by
  letI : Module A ((HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) := Module.compHom _ ρ
  exact (CohomologyClass.homAddEquiv K L n).module A

/-- **The original class chart is coefficient linear.**
For \(\rho:A\to\operatorname{End}(Q(L[n]))\), the native chart sends
\(a\xi\) to \(\operatorname{chart}(\xi)\gg\rho(a)\). The scalar structure is
the module transported from native homotopy endomorphisms.

Source: derived here.
-/
theorem homAddEquiv_homotopyCoefficients (a : A) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    CohomologyClass.homAddEquiv K L n (a • x) =
      CohomologyClass.homAddEquiv K L n x ≫ (ρ a).asHom := by
  letI : Module A ((HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) := Module.compHom _ ρ
  letI := moduleOfHomotopyCoefficients K L n ρ
  change CohomologyClass.homAddEquiv K L n
      ((CohomologyClass.homAddEquiv K L n).symm
        (CohomologyClass.homAddEquiv K L n x ≫ (ρ a).asHom)) = _
  exact (CohomologyClass.homAddEquiv K L n).apply_symm_apply _

/-- **A cocycle class has its original coefficient reader.**
For a degree-\(n\) native cocycle \(z\), the homotopy morphism of
\(a[z]\) is \(Q(\operatorname{equivHomShift}^{-1}z)\gg\rho(a)\).
Thus the coefficient acts on the original cocycle class and original shift.

Source: derived here.
-/
theorem mk_homotopyCoefficients_toHom (a : A) (z : Cocycle K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    CohomologyClass.toHom (a • CohomologyClass.mk z) =
      (HomotopyCategory.quotient C (.up ℤ)).map (Cocycle.equivHomShift.symm z) ≫
        (ρ a).asHom := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  have h := homAddEquiv_homotopyCoefficients K L n ρ a (CohomologyClass.mk z)
  simpa only [CohomologyClass.homAddEquiv, CohomologyClass.toHom_mk] using h

/-- **Equality of coefficients is detected at actual homotopy endomorphisms.**
For the transported \(A\)-module on the original degree-\(n\) class group,
\(\rho(a)=\rho(b)\) implies \(a\xi=b\xi\) for every class \(\xi\).

Source: derived here.
-/
theorem homotopyCoefficients_eq (a b : A) (h : ρ a = ρ b)
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    a • x = b • x := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [homAddEquiv_homotopyCoefficients, homAddEquiv_homotopyCoefficients, h]

/-- **The annihilator has the original homotopy-morphism criterion.**
For \(\rho:A\to\operatorname{End}(Q(L[n]))\), a class \(\xi\) is killed by
\(a\) exactly when \(\operatorname{chart}(\xi)\gg\rho(a)=0\).

Source: derived here.
-/
theorem homotopyCoefficients_smul_eq_zero_iff (a : A) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    a • x = 0 ↔ CohomologyClass.homAddEquiv K L n x ≫ (ρ a).asHom = 0 := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  rw [← (CohomologyClass.homAddEquiv K L n).map_eq_zero_iff,
    homAddEquiv_homotopyCoefficients]

/-- **Coefficients act on the native Hom-complex homology object.**
The same map \(\rho:A\to\operatorname{End}(Q(L[n]))\) acts on the original
native homology \(H^n\operatorname{Hom}^{\bullet}(K,L)\), through the existing
homology-to-class additive equivalence.

Source: derived here.
-/
def homologyModuleOfHomotopyCoefficients : Module A ((HomComplex K L).homology n) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  exact (homologyAddEquiv K L n).module A

/-- **The native homology chart preserves these coefficients.**
For the original Hom-complex homology and the coefficient map \(\rho\),
\(\operatorname{homologyChart}(a\eta)=a\operatorname{homologyChart}(\eta)\).
Both module structures are the native transported structures specified here.

Source: derived here.
-/
theorem homologyAddEquiv_homotopyCoefficients (a : A)
    (x : (HomComplex K L).homology n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    homologyAddEquiv K L n (a • x) = a • homologyAddEquiv K L n x := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := homologyModuleOfHomotopyCoefficients K L n ρ
  change homologyAddEquiv K L n
      ((homologyAddEquiv K L n).symm (a • homologyAddEquiv K L n x)) = _
  exact (homologyAddEquiv K L n).apply_symm_apply _

end CochainComplex.HomComplex
