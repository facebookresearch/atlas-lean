/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientIntertwiner
public import Mathlib.CategoryTheory.Retract

/-!
# Native homotopy retracts on original coefficient class groups

Let \(r:Q(L[n])\leftrightarrows Q(M[n])\) be a native retract, so
\(r.i\gg r.r=1\). Actual coefficient actions \(\rho\) and \(\sigma\) that
intertwine these two arrows induce split linear maps on the original
degree-\(n\) Hom-complex class groups. The same maps split the original native
Hom-complex homology groups through their native class charts.

This consumes the native retract and genuine coefficient-commutation data.
It constructs no endomorphism compression ring homomorphism. In the
centralizer case, the coefficient data are supplied by the canonical
centralizer compression and its actual inclusion and projection equations.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L M : CochainComplex C ℤ) (n : ℤ) {A : Type uA} [Ring A]
  (ρ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))
  (σ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧)))
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧))
    ((HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧)))
  (hi : ∀ a : A, (ρ a).asHom ≫ r.i = r.i ≫ (σ a).asHom)
  (hr : ∀ a : A, (σ a).asHom ≫ r.r = r.r ≫ (ρ a).asHom)

/-- **A native homotopy retract splits the original coefficient class maps.**
For \(r.i\gg r.r=1\) and actual actions \(\rho,\sigma\) intertwining both
arrows, the induced maps \(I\) and \(R\) on original degree-\(n\) classes
satisfy \(R\circ I=1\), as linear maps over the coefficient ring.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_retract :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr).comp
        (homotopyCoefficientIntertwiner K L M n ρ σ r.i hi) = LinearMap.id := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  ext x
  apply (CohomologyClass.homAddEquiv K L n).injective
  simp only [LinearMap.comp_apply, homotopyCoefficientIntertwiner_chart,
    LinearMap.id_apply, Category.assoc, r.retract, Category.comp_id]

/-- **The inclusion on original coefficient classes is injective.**
For a native homotopy retract and coefficient actions intertwining both
arrows, the class map induced by \(r.i\) is injective because its actual
class projection is a left inverse.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_retract_injective :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    Function.Injective (homotopyCoefficientIntertwiner K L M n ρ σ r.i hi) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  intro x y h
  have h' := congrArg (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr) h
  change ((homotopyCoefficientIntertwiner K M L n σ ρ r.r hr).comp
      (homotopyCoefficientIntertwiner K L M n ρ σ r.i hi)) x =
    ((homotopyCoefficientIntertwiner K M L n σ ρ r.r hr).comp
      (homotopyCoefficientIntertwiner K L M n ρ σ r.i hi)) y at h'
  rw [homotopyCoefficientIntertwiner_retract] at h'
  exact h'

/-- **The original coefficient projection is surjective.**
For a native homotopy retract and the actual intertwining actions, every
original degree-\(n\) class is the projection of its class inclusion.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_retract_surjective :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    Function.Surjective (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  intro x
  refine ⟨homotopyCoefficientIntertwiner K L M n ρ σ r.i hi x, ?_⟩
  have h := congrArg (fun f : CohomologyClass K L n →ₗ[A] CohomologyClass K L n => f x)
    (homotopyCoefficientIntertwiner_retract K L M n ρ σ r hi hr)
  exact h

/-- **The class projection kernel is the projector kernel.**
For the class maps \(I,R\) induced by a native retract with actual
intertwining actions, \(\ker R=\ker(I\circ R)\), as native submodules of the
original degree-\(n\) class group of \(\operatorname{Hom}^{\bullet}(K,M)\).

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_retract_ker :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr).ker =
      ((homotopyCoefficientIntertwiner K L M n ρ σ r.i hi).comp
        (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr)).ker := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply homotopyCoefficientIntertwiner_retract_injective K L M n ρ σ r hi hr
    simpa only [map_zero] using h

/-- **The actual class projector is idempotent.**
For a native homotopy retract and its two actual coefficient class maps,
\((I\circ R)^2=I\circ R\). This is the projector of the original class
inclusion and projection, with the coefficient modules retained.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_retract_projector :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    let P := (homotopyCoefficientIntertwiner K L M n ρ σ r.i hi).comp
      (homotopyCoefficientIntertwiner K M L n σ ρ r.r hr)
    P.comp P = P := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  let I := homotopyCoefficientIntertwiner K L M n ρ σ r.i hi
  let R := homotopyCoefficientIntertwiner K M L n σ ρ r.r hr
  have h : R.comp I = LinearMap.id :=
    homotopyCoefficientIntertwiner_retract K L M n ρ σ r hi hr
  ext x
  change I (R (I (R x))) = I (R x)
  have hx := congrArg (fun f : CohomologyClass K L n →ₗ[A] CohomologyClass K L n => f (R x)) h
  exact congrArg I hx

/-- **The same native retract splits original Hom-complex homology.**
For the native retract and coefficient actions \(\rho,\sigma\), the
homology maps transported through the original class charts satisfy
\(R_H\circ I_H=1\). The two native homology objects are unchanged.

Source: derived here.
-/
theorem homologyCoefficientIntertwiner_retract :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K M n σ
    (homologyCoefficientIntertwiner K M L n σ ρ r.r hr).comp
        (homologyCoefficientIntertwiner K L M n ρ σ r.i hi) = LinearMap.id := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  letI := homologyModuleOfHomotopyCoefficients K L n ρ
  letI := homologyModuleOfHomotopyCoefficients K M n σ
  ext x
  apply (homologyAddEquiv K L n).injective
  simp only [LinearMap.comp_apply, homologyCoefficientIntertwiner_chart,
    LinearMap.id_apply]
  have h := congrArg (fun f : CohomologyClass K L n →ₗ[A] CohomologyClass K L n =>
    f (homologyAddEquiv K L n x))
    (homotopyCoefficientIntertwiner_retract K L M n ρ σ r hi hr)
  exact h

end CochainComplex.HomComplex
