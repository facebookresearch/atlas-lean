/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalHomologyNatIso
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleFunctorComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceAdditiveComparison

/-!
# Actual native Roos cofinal and additive-functor exchange

The existing product and finite-defect comparison laws give the actual
cochain exchange square between a monotone original subsequence and an
arbitrary additive functor. For a cofinal schedule, both vertical maps are
actual native homotopy equivalences, so quasi-isomorphism of the horizontal
functor comparison is invariant under the cofinal change.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D] (F : C ⥤ D) [F.Additive]

private theorem actualRestriction_zero (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosRestriction s hs A).f 0 = (originalRoosTermZero A).hom ≫
      productRestriction hs.functor.op A ≫ (originalRoosTermZero (hs.functor.op ⋙ A)).inv := by
  apply (cancel_epi (originalRoosTermZero A).inv).1
  apply (cancel_mono (originalRoosTermZero (hs.functor.op ⋙ A)).hom).1
  simpa only [originalRoosReadZero, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.id_comp, Category.comp_id] using nativeRoosRestriction_read_zero s hs A

private theorem actualRestriction_one (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosRestriction s hs A).f 1 = (originalRoosTermOne A).hom ≫
      defectRestriction s hs A ≫ (originalRoosTermOne (hs.functor.op ⋙ A)).inv := by
  apply (cancel_epi (originalRoosTermOne A).inv).1
  apply (cancel_mono (originalRoosTermOne (hs.functor.op ⋙ A)).hom).1
  simpa only [originalRoosReadOne, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.id_comp, Category.comp_id] using nativeRoosRestriction_read_one s hs A

/-- **Actual native original cofinal restriction exchanges with every additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.

Then $F_*(\rho_s);c_{F,s^*A}=c_{F,A};\rho_s^{AF}$ as actual native cochain maps.
The two degree components follow from the original product and finite-defect comparisons.

Source: derived here.
-/
theorem nativeRoosCofinalFunctor_exchange (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
        originalRoosFunctorComparison F (hs.functor.op ⋙ A) =
      originalRoosFunctorComparison F A ≫ nativeRoosRestriction s hs (A ⋙ F) := by
  apply HomologicalComplex.to_double_hom_ext
  · change F.map ((nativeRoosRestriction s hs A).f 0) ≫
        (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f 0 =
      (originalRoosFunctorComparison F A).f 0 ≫ (nativeRoosRestriction s hs (A ⋙ F)).f 0
    rw [actualRestriction_zero, originalRoosFunctorComparison_zero,
      originalRoosFunctorComparison_zero, actualRestriction_zero]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have h := congrArg (fun q => F.map (originalRoosTermZero A).hom ≫ q ≫
        (originalRoosTermZero (hs.functor.op ⋙ A ⋙ F)).inv)
      (piComparison_productRestriction F hs.functor.op A)
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc,
      SequentialRoos.productComparison] using h
  · change F.map ((nativeRoosRestriction s hs A).f 1) ≫
        (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f 1 =
      (originalRoosFunctorComparison F A).f 1 ≫ (nativeRoosRestriction s hs (A ⋙ F)).f 1
    rw [actualRestriction_one, originalRoosFunctorComparison_one,
      originalRoosFunctorComparison_one, actualRestriction_one]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have h := congrArg (fun q => F.map (originalRoosTermOne A).hom ≫ q ≫
        (originalRoosTermOne (hs.functor.op ⋙ A ⋙ F)).inv)
      (piComparison_defectRestriction F s hs A)
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc,
      SequentialRoos.productComparison] using h

/-- **The actual exchange square remains a square on every native homology object.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.

Assume $D$ has native homology and fix $n\in\mathbb Z$. Applying $H^n$ gives
$H^n(F_*\rho_s);H^n(c_{F,s^*A})=H^n(c_{F,A});H^n(\rho_s^{AF})$.

Source: derived here.
-/
theorem nativeRoosCofinalFunctor_homology_exchange [CategoryWithHomology D]
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A)) n ≫
      HomologicalComplex.homologyMap (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) n =
    HomologicalComplex.homologyMap (originalRoosFunctorComparison F A) n ≫
      HomologicalComplex.homologyMap (nativeRoosRestriction s hs (A ⋙ F)) n := by
  have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
    (nativeRoosCofinalFunctor_exchange F s hs A)
  simpa only [HomologicalComplex.homologyMap_comp] using h

/-- **The actual mapped cofinal native restriction is a quasi-isomorphism for every additive
functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.

Assume $s$ cofinal and $D$ has native homology. The actual map $F_*(\rho_s)$ is a
quasi-isomorphism, using its mapped finite homotopy equivalence.

Source: derived here.
-/
theorem nativeRoosMappedCofinal_quasiIso [CategoryWithHomology D]
    (s : ℕ → ℕ) (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.QuasiIso
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A)) := by
  let e := nativeRoosCofinalMappedHomotopyEquiv F s hs hc A
  change HomologicalComplex.QuasiIso e.hom
  infer_instance

/-- **Quasi-isomorphism of the actual Roos functor comparison is invariant under cofinal change.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.

Assume $s$ cofinal and $D$ has native homology. Then $c_{F,A}$ is a quasi-isomorphism iff
$c_{F,s^*A}$ is one, by the actual square and its two constructed vertical homotopy equivalences.

Source: derived here.
-/
theorem nativeRoosFunctorComparison_quasiIso_cofinal_iff [CategoryWithHomology D]
    (s : ℕ → ℕ) (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.QuasiIso (originalRoosFunctorComparison F A) ↔
      HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) := by
  let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A)
  let d := nativeRoosRestriction s hs (A ⋙ F)
  letI : HomologicalComplex.QuasiIso a := nativeRoosMappedCofinal_quasiIso F s hs hc A
  letI : HomologicalComplex.QuasiIso d := nativeRoosCofinal_quasiIso s hs hc (A ⋙ F)
  have h : HomologicalComplex.QuasiIso (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) ↔
      HomologicalComplex.QuasiIso (originalRoosFunctorComparison F A) := by
    calc
      _ ↔ HomologicalComplex.QuasiIso
          (a ≫ originalRoosFunctorComparison F (hs.functor.op ⋙ A)) :=
        (HomologicalComplex.quasiIso_iff_comp_left a
          (originalRoosFunctorComparison F (hs.functor.op ⋙ A))).symm
      _ ↔ HomologicalComplex.QuasiIso (originalRoosFunctorComparison F A ≫ d) := by
        rw [nativeRoosCofinalFunctor_exchange]
      _ ↔ _ := HomologicalComplex.quasiIso_iff_comp_right (originalRoosFunctorComparison F A) d
  exact h.symm

end CategoryTheory.Limits
