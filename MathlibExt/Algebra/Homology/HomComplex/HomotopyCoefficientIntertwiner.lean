/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyClassCompositionReaders

/-!
# Coefficient intertwiners on original Hom-complex classes

Let \(K,L,M\) be cochain complexes in a preadditive category, let
\(n\in\mathbb Z\), and write \(Q\) for the native homotopy quotient. Actual
ring maps \(\rho:A\to\operatorname{End}(Q(L[n]))\) and
\(\sigma:A\to\operatorname{End}(Q(M[n]))\) act on the original class groups.
An actual homotopy morphism \(f:Q(L[n])\to Q(M[n])\) satisfying
\(\rho(a)\gg f=f\gg\sigma(a)\) induces an \(A\)-linear class map.

Its reader is postcomposition by \(f\) on native homotopy hom groups. When
\(f=Q(t[n])\) for a chain map \(t\), this is the existing class composition
with \([\operatorname{ofHom}(t)]\). Identity and composition therefore
describe actual coefficient diagrams on the original class groups and the
original Hom-complex homology objects.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K L M : CochainComplex C ℤ) (n : ℤ) {A : Type uA} [Ring A]
  (ρ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)))
  (σ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧)))
  (f : (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧) ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧))
  (hf : ∀ a : A, (ρ a).asHom ≫ f = f ≫ (σ a).asHom)

/-- **An actual homotopy coefficient intertwiner is linear on original classes.**
For \(\rho:A\to\operatorname{End}(Q(L[n]))\),
\(\sigma:A\to\operatorname{End}(Q(M[n]))\), and
\(f:Q(L[n])\to Q(M[n])\) satisfying \(\rho(a)\gg f=f\gg\sigma(a)\), the map is
\(\xi\mapsto\operatorname{chart}_M^{-1}(\operatorname{chart}_L(\xi)\gg f)\).

Source: derived here.
-/
def homotopyCoefficientIntertwiner :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    CohomologyClass K L n →ₗ[A] CohomologyClass K M n := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  refine
    { toFun := fun x => (CohomologyClass.homAddEquiv K M n).symm
        (CohomologyClass.homAddEquiv K L n x ≫ f)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    rw [map_add, add_comp, map_add]
  · intro a x
    apply (CohomologyClass.homAddEquiv K M n).injective
    simp only [AddEquiv.apply_symm_apply, homAddEquiv_homotopyCoefficients]
    change (CohomologyClass.homAddEquiv K L n x ≫ (ρ a).asHom) ≫ f =
      (CohomologyClass.homAddEquiv K L n x ≫ f) ≫ (σ a).asHom
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => CohomologyClass.homAddEquiv K L n x ≫ t) (hf a)).trans
        (Category.assoc _ _ _).symm)

/-- **The coefficient intertwiner has its original homotopy-morphism reader.**
With the actual coefficient maps \(\rho,\sigma\) and intertwiner \(f\),
the native chart of the induced class is exactly
\(\operatorname{chart}_L(\xi)\gg f\).

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_chart (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    CohomologyClass.homAddEquiv K M n
        (homotopyCoefficientIntertwiner K L M n ρ σ f hf x) =
      CohomologyClass.homAddEquiv K L n x ≫ f := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  exact (CohomologyClass.homAddEquiv K M n).apply_symm_apply _

/-- **A chain-map intertwiner retains the existing composition on classes.**
If the actual homotopy intertwiner is \(Q(t[n])\), then its induced map
sends \(\xi\) to the existing product
\(\xi[\operatorname{ofHom}(t)]\). The coefficient commutation condition
only supplies linearity; the class and its composition are unchanged.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_chainMap
    (t : L ⟶ M)
    (ht : ∀ a : A, (ρ a).asHom ≫
        (HomotopyCategory.quotient C (.up ℤ)).map (t⟦n⟧') =
      (HomotopyCategory.quotient C (.up ℤ)).map (t⟦n⟧') ≫ (σ a).asHom)
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    homotopyCoefficientIntertwiner K L M n ρ σ
        ((HomotopyCategory.quotient C (.up ℤ)).map (t⟦n⟧')) ht x =
      CohomologyClass.comp x (CohomologyClass.mk (Cocycle.ofHom t)) (add_zero n) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  apply (CohomologyClass.homAddEquiv K M n).injective
  rw [homotopyCoefficientIntertwiner_chart]
  exact (toHom_comp_ofHom_right K L n t x).symm

/-- **The identity homotopy intertwiner is the identity class map.**
For any actual coefficient action \(\rho\) on \(Q(L[n])\), postcomposition
by its identity gives the identity linear map of the original class group.

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_id :
    letI := moduleOfHomotopyCoefficients K L n ρ
    homotopyCoefficientIntertwiner K L L n ρ ρ (𝟙 _)
      (fun _ => by rw [Category.comp_id, Category.id_comp]) = LinearMap.id := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  ext x
  apply (CohomologyClass.homAddEquiv K L n).injective
  rw [homotopyCoefficientIntertwiner_chart]
  exact Category.comp_id _

/-- **Actual coefficient intertwiners compose on original class maps.**
For \(f:Q(L[n])\to Q(M[n])\) and \(g:Q(M[n])\to Q(P[n])\) intertwining
\(\rho\) with \(\sigma\) and \(\sigma\) with \(\tau\), their induced
class maps compose to the map induced by \(f\gg g\).

Source: derived here.
-/
theorem homotopyCoefficientIntertwiner_comp
    {P : CochainComplex C ℤ}
    (τ : A →+* End ((HomotopyCategory.quotient C (.up ℤ)).obj (P⟦n⟧)))
    (g : (HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧) ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj (P⟦n⟧))
    (hg : ∀ a : A, (σ a).asHom ≫ g = g ≫ (τ a).asHom) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := moduleOfHomotopyCoefficients K P n τ
    (homotopyCoefficientIntertwiner K M P n σ τ g hg).comp
        (homotopyCoefficientIntertwiner K L M n ρ σ f hf) =
      homotopyCoefficientIntertwiner K L P n ρ τ (f ≫ g)
        (fun a => (Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ g) (hf a)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fun t => f ≫ t) (hg a)).trans
                (Category.assoc _ _ _).symm)))) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  letI := moduleOfHomotopyCoefficients K P n τ
  ext x
  apply (CohomologyClass.homAddEquiv K P n).injective
  simp only [LinearMap.comp_apply, homotopyCoefficientIntertwiner_chart]
  exact Category.assoc _ _ _

/-- **The same coefficient intertwiner acts on native Hom-complex homology.**
For the actual coefficient data \(\rho,\sigma,f\), transport the class map
through the existing native homology-to-class additive charts. This gives
an \(A\)-linear map between the original degree-\(n\) homology objects.

Source: derived here.
-/
def homologyCoefficientIntertwiner :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K M n σ
    (HomComplex K L).homology n →ₗ[A] (HomComplex K M).homology n := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  letI := homologyModuleOfHomotopyCoefficients K L n ρ
  letI := homologyModuleOfHomotopyCoefficients K M n σ
  let eL := (homologyAddEquiv K L n).linearEquiv A
  let eM := (homologyAddEquiv K M n).linearEquiv A
  exact eM.symm.toLinearMap.comp
    ((homotopyCoefficientIntertwiner K L M n ρ σ f hf).comp eL.toLinearMap)

/-- **The native homology coefficient map has the same class reader.**
For the actual homotopy coefficient intertwiner \(f\), the original
homology-to-class chart sends its homology map to the class map induced by
\(f\). The native homology objects and class quotients remain unchanged.

Source: derived here.
-/
theorem homologyCoefficientIntertwiner_chart (x : (HomComplex K L).homology n) :
    letI := moduleOfHomotopyCoefficients K L n ρ
    letI := moduleOfHomotopyCoefficients K M n σ
    letI := homologyModuleOfHomotopyCoefficients K L n ρ
    letI := homologyModuleOfHomotopyCoefficients K M n σ
    homologyAddEquiv K M n (homologyCoefficientIntertwiner K L M n ρ σ f hf x) =
      homotopyCoefficientIntertwiner K L M n ρ σ f hf (homologyAddEquiv K L n x) := by
  letI := moduleOfHomotopyCoefficients K L n ρ
  letI := moduleOfHomotopyCoefficients K M n σ
  letI := homologyModuleOfHomotopyCoefficients K L n ρ
  letI := homologyModuleOfHomotopyCoefficients K M n σ
  change homologyAddEquiv K M n ((homologyAddEquiv K M n).symm
      (homotopyCoefficientIntertwiner K L M n ρ σ f hf (homologyAddEquiv K L n x))) = _
  exact (homologyAddEquiv K M n).apply_symm_apply _

end CochainComplex.HomComplex
