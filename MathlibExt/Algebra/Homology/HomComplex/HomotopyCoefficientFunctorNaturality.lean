/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyClassCompositionReaders
public import MathlibExt.Algebra.Homology.HomComplex.FunctorCohomologyNaturality

/-!
# Additive functors and original homotopy-endomorphism coefficients

An additive functor \(F:C\to D\) between preadditive categories maps the
original Hom-complex cochains, cocycles and classes. It preserves the existing
graded class composition and sends the homotopy endomorphism coefficient of
\(t:L\to L\) to the coefficient of the actual mapped chain endomorphism.

The resulting coefficient square is valid in every integer degree and is
natural under actual, possibly noninvertible natural transformations between
additive functors. An annihilated class maps to an annihilated class. This
concerns the existing Hom-complex class maps; it does not require that \(F\)
reflect classes or preserve the homology of arbitrary complexes in \(C\).

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex.CohomologyClass

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive]
  {K L M : CochainComplex C ℤ} {a b c : ℤ}

private theorem cocycle_functorMap_comp (x : Cocycle K L a) (y : Cocycle L M b)
    (h : a + b = c) :
    Cocycle.functorMap Φ (x.comp y h) =
      (Cocycle.functorMap Φ x).comp (Cocycle.functorMap Φ y) h := by
  apply Subtype.ext
  change (x.1.comp y.1 h).map Φ = (x.1.map Φ).comp (y.1.map Φ) h
  rw [Cochain.map_comp]

/-- **Additive functors preserve the original graded class product.**
For \(F:C\to D\) additive, classes \(\xi\) and \(\eta\) of degrees
\(a,b\), and \(a+b=c\), the existing map satisfies
\(F(\xi\eta)=F(\xi)F(\eta)\). Both sides use the original native class
quotients, products and degree equation.

Source: derived here.
-/
theorem functorMap_comp (x : CohomologyClass K L a) (y : CohomologyClass L M b)
    (h : a + b = c) :
    functorMap Φ (comp x y h) = comp (functorMap Φ x) (functorMap Φ y) h := by
  induction x using CohomologyClass.rec with
  | mk x =>
    induction y using CohomologyClass.rec with
    | mk y =>
      simp only [comp_mk, functorMap_mk, cocycle_functorMap_comp]

/-- **The original degree-zero endomorphism class maps to the actual chain image.**
For an additive functor \(F\) and a chain map \(t:K\to L\), the existing
class map sends \([\operatorname{ofHom}(t)]\) to
\([\operatorname{ofHom}(F(t))]\) in degree zero.

Source: derived here.
-/
theorem functorMap_ofHom (t : K ⟶ L) :
    functorMap Φ (mk (Cocycle.ofHom t)) =
      mk (Cocycle.ofHom ((Φ.mapHomologicalComplex (.up ℤ)).map t)) := by
  rw [functorMap_mk]
  apply congrArg mk
  apply Subtype.ext
  change (Cochain.ofHom t).map Φ = _
  rw [Cochain.map_ofHom]

/-- **The actual homotopy-endomorphism coefficient commutes with additive functor maps.**
For \(t\in\operatorname{End}(L)\), \(n\in\mathbb Z\), and a class
\(\xi\in H^n\operatorname{Hom}^{\bullet}(K,L)\), the original class map
sends \(\sigma_n(t)\xi\) to \(\sigma_n(F(t))F(\xi)\). The two scalar
structures come from actual native homotopy endomorphisms in their respective
categories, with independent category and morphism universes.

Source: derived here.
-/
theorem functorMap_mapEnd_smul (n : ℤ) (t : End L) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
    functorMap Φ
        ((((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
          HomotopyCategory.quotient C (.up ℤ)).mapEnd t) • x) =
      (((CategoryTheory.shiftFunctor (CochainComplex D ℤ) n) ⋙
        HomotopyCategory.quotient D (.up ℤ)).mapEnd
          ((Φ.mapHomologicalComplex (.up ℤ)).mapEnd t)) • functorMap Φ x := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients
    ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
    ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
  rw [mapEnd_smul_eq_original_comp, functorMap_comp, functorMap_ofHom,
    mapEnd_smul_eq_original_comp]

/-- **Additive functor maps preserve the original coefficient annihilator.**
If an actual chain endomorphism coefficient kills an original degree-\(n\)
class, its mapped native coefficient kills the mapped class. Additivity
suffices; no reflection or vanishing statement is assumed.

Source: derived here.
-/
theorem functorMap_preserves_mapEnd_annihilator (n : ℤ) (t : End L)
    (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients
      ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
    (((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
        HomotopyCategory.quotient C (.up ℤ)).mapEnd t) • x = 0 →
      (((CategoryTheory.shiftFunctor (CochainComplex D ℤ) n) ⋙
        HomotopyCategory.quotient D (.up ℤ)).mapEnd
          ((Φ.mapHomologicalComplex (.up ℤ)).mapEnd t)) • functorMap Φ x = 0 := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients
    ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
    ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
  intro h
  rw [← functorMap_mapEnd_smul, h, map_zero]

/-- **Noninvertible coefficient transformations retain the homotopy-scalar square.**
For additive \(F,G:C\to D\), an actual natural transformation \(\eta:F\to G\),
and a chain endomorphism \(t\), the mapped scalar classes obey the original
coefficient square: postcompose the \(F(t)\)-acted class by \(\eta_L\), or
precompose the \(G(t)\)-acted class by \(\eta_K\). This holds in every integer
degree without invertibility of \(\eta\).

Source: derived here.
-/
theorem functorMap_mapEnd_coefficient_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G)
    (n : ℤ) (t : End L) (x : CohomologyClass K L n) :
    letI := moduleOfHomotopyCoefficients
      ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients
      ((G.mapHomologicalComplex (.up ℤ)).obj K)
      ((G.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
    comp ((((CategoryTheory.shiftFunctor (CochainComplex D ℤ) n) ⋙
        HomotopyCategory.quotient D (.up ℤ)).mapEnd
          ((F.mapHomologicalComplex (.up ℤ)).mapEnd t)) • functorMap F x)
      (mk (Cocycle.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app L)))
      (add_zero n) =
      comp (mk (Cocycle.ofHom ((NatTrans.mapHomologicalComplex η (.up ℤ)).app K)))
        ((((CategoryTheory.shiftFunctor (CochainComplex D ℤ) n) ⋙
          HomotopyCategory.quotient D (.up ℤ)).mapEnd
            ((G.mapHomologicalComplex (.up ℤ)).mapEnd t)) • functorMap G x) (zero_add n) := by
  letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients
    ((F.mapHomologicalComplex (.up ℤ)).obj K)
    ((F.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
  letI := moduleOfHomotopyCoefficients
    ((G.mapHomologicalComplex (.up ℤ)).obj K)
    ((G.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
  rw [← functorMap_mapEnd_smul, ← functorMap_mapEnd_smul]
  exact functorMap_coefficient_naturality η
    ((((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n) ⋙
      HomotopyCategory.quotient C (.up ℤ)).mapEnd t) • x)

end CochainComplex.HomComplex.CohomologyClass
