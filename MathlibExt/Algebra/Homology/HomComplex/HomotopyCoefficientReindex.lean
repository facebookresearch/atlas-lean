/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientIntertwiner

/-!
# Scalar reindexing of actual homotopy-endomorphism coefficients

For cochain complexes \(K,L\) in a preadditive category, an integer \(n\),
and an actual ring map \(\rho:A\to\operatorname{End}(Q(L[n]))\), the original
Hom-complex class and homology groups have their transported \(A\)-modules.
An arbitrary ring map \(\phi:B\to A\) reindexes them by \(\rho\phi\).

The reindexed models are exactly the native restrictions of scalars of the
original models. Their actions and original homotopy readers agree, and an
actual coefficient intertwiner retains the same additive class and homology
maps. Neither coefficient ring is required to be commutative, and no
central-image, flatness or invertibility condition is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L : CochainComplex C ℤ) (n : ℤ)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))
  (φ : B →+* A)

/-- **The original class module reindexes by native restriction of scalars.**
For actual maps \(\rho:A\to\operatorname{End}(Q(L[n]))\) and \(\phi:B\to A\),
the module of the original degree-\(n\) class group associated to \(\rho\phi\)
is the native \(B\)-module obtained by restricting its original \(A\)-module.

Source: derived here.
-/
theorem moduleOfHomotopyCoefficients_comp :
    moduleOfHomotopyCoefficients K L n (ρ.comp φ) =
      letI := moduleOfHomotopyCoefficients K L n ρ
      Module.compHom (CohomologyClass K L n) φ := rfl

/-- **The reindexed class action is the actual original coefficient action.**
For \(b\in B\), reindexing \(\rho\) through \(\phi\) sends the scalar action
to \(b\xi=\phi(b)\xi\), on the same original degree-\(n\) class group.

Source: derived here.
-/
theorem homotopyCoefficients_reindex_smul (b : B) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K L n (ρ.comp φ)
    b • x = (φ b) • x := rfl

/-- **The reindexed class has its original homotopy-morphism reader.**
For actual \(\rho\) and \(\phi\), the native chart of \(b\xi\) is
\(\operatorname{chart}(\xi)\gg\rho(\phi(b))\). This uses the unchanged
original class quotient and native shifted homotopy target.

Source: derived here.
-/
theorem homAddEquiv_reindex_smul (b : B) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (ρ.comp φ)
    CohomologyClass.homAddEquiv K L n (b • x) =
      CohomologyClass.homAddEquiv K L n x ≫ (ρ (φ b)).asHom := by
  letI := moduleOfHomotopyCoefficients K L n (ρ.comp φ)
  exact homAddEquiv_homotopyCoefficients K L n (ρ.comp φ) b x

/-- **The original native homology module reindexes by restriction of scalars.**
For \(\phi:B\to A\), the transported module on the original native
Hom-complex homology associated to \(\rho\phi\) is the native restriction
of its transported \(A\)-module, with the homology object unchanged.

Source: derived here.
-/
theorem homologyModuleOfHomotopyCoefficients_comp :
    homologyModuleOfHomotopyCoefficients K L n (ρ.comp φ) =
      letI := homologyModuleOfHomotopyCoefficients K L n ρ
      Module.compHom ((HomComplex K L).homology n) φ := rfl

/-- **The reindexed native homology action retains the original coefficient.**
For the same original Hom-complex homology and actual maps \(\rho,\phi\),
the reindexed action satisfies \(b\eta=\phi(b)\eta\).

Source: derived here.
-/
theorem homologyCoefficients_reindex_smul (b : B) (x : (HomComplex K L).homology n) :
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K L n (ρ.comp φ)
    b • x = (φ b) • x := rfl

variable {M : CochainComplex C ℤ}
  (σ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧)))
  (f : (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧) ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧))
  (hf : ∀ a : A, (ρ a).asHom ≫ f = f ≫ (σ a).asHom)

/-- **Scalar reindexing keeps the actual coefficient class map.**
For an actual intertwiner \(f\) between \(\rho\) and \(\sigma\), reindexing
both actions through an arbitrary \(\phi:B\to A\) leaves its additive map
on the original degree-\(n\) class groups unchanged.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_reindex :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := moduleOfHomotopyCoefficients K L n (ρ.comp φ)
    letI := moduleOfHomotopyCoefficients K M n (σ.comp φ)
    (homotopyCoefficientIntertwiner K L M n (ρ.comp φ) (σ.comp φ) f
        (fun b => hf (φ b))).toAddMonoidHom =
      (homotopyCoefficientIntertwiner K L M n ρ σ f hf).toAddMonoidHom := rfl

/-- **Scalar reindexing also keeps the original homology coefficient map.**
For actual \(\rho,\sigma,f\) and arbitrary \(\phi:B\to A\), the reindexed
homology intertwiner is the same additive map on the two original native
Hom-complex homology objects.

Source: derived here.
-/
theorem homologyCoefficientIntertwiner_reindex :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K M n σ
    letI := moduleOfHomotopyCoefficients K L n (ρ.comp φ)
    letI := moduleOfHomotopyCoefficients K M n (σ.comp φ)
    letI := homologyModuleOfHomotopyCoefficients K L n (ρ.comp φ)
    letI := homologyModuleOfHomotopyCoefficients K M n (σ.comp φ)
    (homologyCoefficientIntertwiner K L M n (ρ.comp φ) (σ.comp φ) f
        (fun b => hf (φ b))).toAddMonoidHom =
      (homologyCoefficientIntertwiner K L M n ρ σ f hf).toAddMonoidHom := rfl

end CochainComplex.HomComplex
