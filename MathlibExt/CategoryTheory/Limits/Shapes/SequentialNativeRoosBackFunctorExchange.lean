/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorExchange
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorCoefficients

/-!
# Actual native original upper back-choice and additive-functor exchange

Arbitrary additive functors carry the original product and finite-defect
back-maps through the existing product comparisons. Their native cochain
back-maps satisfy the actual exchange square for every monotone upper
schedule, without product or homology preservation.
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

/-- **Actual additive-functor comparison retains every original product back-choice.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $s,t$ with $n\le s(t(n))$. The actual product and finite-defect backs
$R_b,Q_b:P_{s^*A}\to P_A$ give $b_{s,t}:\mathcal R_{s^*A}\to\mathcal R_A$.

Then $F(R_b^A);\Phi_{F,A}=\Phi_{F,s^*A};R_b^{AF}$,
with the original upper bonding coefficient retained.

Source: derived here.
-/
theorem nativeCofinalProductBack_functor (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    F.map (cofinalProductBack s t hs ht hT A) ≫ SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        cofinalProductBack s t hs ht hT (A ⋙ F) := by
  let β := towerRefinement A id (s ∘ t) monotone_id (hs.comp ht) hT
  have hβ := SequentialRoos.productComparison_naturality F β
  have hR := piComparison_productRestriction F ht.functor.op (hs.functor.op ⋙ A)
  calc
    _ = F.map (productRestriction ht.functor.op (hs.functor.op ⋙ A)) ≫
        (F.map (sequentialProductMap β) ≫ SequentialRoos.productComparison F A) := by
      simp only [cofinalProductBack, F.map_comp, Category.assoc]
    _ = F.map (productRestriction ht.functor.op (hs.functor.op ⋙ A)) ≫
        (SequentialRoos.productComparison F ((hs.comp ht).functor.op ⋙ A) ≫
          sequentialProductMap
            (towerRefinement (A ⋙ F) id (s ∘ t) monotone_id (hs.comp ht) hT)) := by
      simpa only [nativeTowerRefinement_functor] using
        congrArg (fun q => F.map (productRestriction ht.functor.op (hs.functor.op ⋙ A)) ≫ q) hβ
    _ = _ := by
      simpa only [SequentialRoos.productComparison, cofinalProductBack, Category.assoc] using
        congrArg (fun q => q ≫ sequentialProductMap
          (towerRefinement (A ⋙ F) id (s ∘ t) monotone_id (hs.comp ht) hT)) hR

/-- **Actual additive-functor comparison retains every original finite-defect back-choice.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $s,t$ with $n\le s(t(n))$. The actual product and finite-defect backs
$R_b,Q_b:P_{s^*A}\to P_A$ give $b_{s,t}:\mathcal R_{s^*A}\to\mathcal R_A$.

Then $F(Q_b^A);\Phi_{F,A}=\Phi_{F,s^*A};Q_b^{AF}$,
with the actual finite intervals and upper bonding coefficient retained.

Source: derived here.
-/
theorem nativeCofinalDefectBack_functor (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    F.map (cofinalDefectBack s t hs ht hT A) ≫ SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        cofinalDefectBack s t hs ht hT (A ⋙ F) := by
  let β := towerRefinement A id (s ∘ t) monotone_id (hs.comp ht) hT
  have hβ := SequentialRoos.productComparison_naturality F β
  have hQ := piComparison_defectRestriction F t ht (hs.functor.op ⋙ A)
  calc
    _ = F.map (defectRestriction t ht (hs.functor.op ⋙ A)) ≫
        (F.map (sequentialProductMap β) ≫ SequentialRoos.productComparison F A) := by
      simp only [cofinalDefectBack, F.map_comp, Category.assoc]
    _ = F.map (defectRestriction t ht (hs.functor.op ⋙ A)) ≫
        (SequentialRoos.productComparison F ((hs.comp ht).functor.op ⋙ A) ≫
          sequentialProductMap
            (towerRefinement (A ⋙ F) id (s ∘ t) monotone_id (hs.comp ht) hT)) := by
      simpa only [nativeTowerRefinement_functor] using
        congrArg (fun q => F.map (defectRestriction t ht (hs.functor.op ⋙ A)) ≫ q) hβ
    _ = _ := by
      simpa only [SequentialRoos.productComparison, cofinalDefectBack, Category.assoc] using
        congrArg (fun q => q ≫ sequentialProductMap
          (towerRefinement (A ⋙ F) id (s ∘ t) monotone_id (hs.comp ht) hT)) hQ

private theorem actualBack_zero (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosBack s t hs ht hT A).f 0 = (originalRoosTermZero (hs.functor.op ⋙ A)).hom ≫
      cofinalProductBack s t hs ht hT A ≫ (originalRoosTermZero A).inv := by
  apply (cancel_epi (originalRoosTermZero (hs.functor.op ⋙ A)).inv).1
  apply (cancel_mono (originalRoosTermZero A).hom).1
  simpa only [originalRoosReadZero, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.id_comp, Category.comp_id] using
    nativeRoosBack_read_zero s t hs ht hT A

private theorem actualBack_one (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    (nativeRoosBack s t hs ht hT A).f 1 = (originalRoosTermOne (hs.functor.op ⋙ A)).hom ≫
      cofinalDefectBack s t hs ht hT A ≫ (originalRoosTermOne A).inv := by
  apply (cancel_epi (originalRoosTermOne (hs.functor.op ⋙ A)).inv).1
  apply (cancel_mono (originalRoosTermOne A).hom).1
  simpa only [originalRoosReadOne, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.id_comp, Category.comp_id] using nativeRoosBack_read_one s t hs ht hT A

/-- **Every actual original native back-choice exchanges with an arbitrary additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $s,t$ with $n\le s(t(n))$. The actual product and finite-defect backs
$R_b,Q_b:P_{s^*A}\to P_A$ give $b_{s,t}:\mathcal R_{s^*A}\to\mathcal R_A$.

The actual native cochain square is
$F_*(b_{s,t}^A);c_{F,A}=c_{F,s^*A};b_{s,t}^{AF}$.

Source: derived here.
-/
theorem nativeRoosBackFunctor_exchange (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosBack s t hs ht hT A) ≫
        originalRoosFunctorComparison F A =
      originalRoosFunctorComparison F (hs.functor.op ⋙ A) ≫
        nativeRoosBack s t hs ht hT (A ⋙ F) := by
  apply HomologicalComplex.to_double_hom_ext
  · change F.map ((nativeRoosBack s t hs ht hT A).f 0) ≫
        (originalRoosFunctorComparison F A).f 0 =
      (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f 0 ≫
        (nativeRoosBack s t hs ht hT (A ⋙ F)).f 0
    rw [actualBack_zero, originalRoosFunctorComparison_zero,
      originalRoosFunctorComparison_zero, actualBack_zero]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have h := congrArg (fun q => F.map (originalRoosTermZero (hs.functor.op ⋙ A)).hom ≫ q ≫
        (originalRoosTermZero (A ⋙ F)).inv) (nativeCofinalProductBack_functor F s t hs ht hT A)
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc] using h
  · change F.map ((nativeRoosBack s t hs ht hT A).f 1) ≫
        (originalRoosFunctorComparison F A).f 1 =
      (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f 1 ≫
        (nativeRoosBack s t hs ht hT (A ⋙ F)).f 1
    rw [actualBack_one, originalRoosFunctorComparison_one,
      originalRoosFunctorComparison_one, actualBack_one]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have h := congrArg (fun q => F.map (originalRoosTermOne (hs.functor.op ⋙ A)).hom ≫ q ≫
        (originalRoosTermOne (A ⋙ F)).inv) (nativeCofinalDefectBack_functor F s t hs ht hT A)
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc] using h

/-- **The actual original back-choice functor square retains native homology in every degree.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $s,t$ with $n\le s(t(n))$. The actual product and finite-defect backs
$R_b,Q_b:P_{s^*A}\to P_A$ give $b_{s,t}:\mathcal R_{s^*A}\to\mathcal R_A$.

Assume $D$ has native homology and fix $n\in\mathbb Z$. Applying $H^n$ gives
$H^n(F_*b^A);H^n(c_{F,A})=H^n(c_{F,s^*A});H^n(b^{AF})$.

Source: derived here.
-/
theorem nativeRoosBackFunctor_homology_exchange [CategoryWithHomology D]
    (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosBack s t hs ht hT A)) n ≫
      HomologicalComplex.homologyMap (originalRoosFunctorComparison F A) n =
    HomologicalComplex.homologyMap (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) n ≫
      HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT (A ⋙ F)) n := by
  have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
    (nativeRoosBackFunctor_exchange F s t hs ht hT A)
  simpa only [HomologicalComplex.homologyMap_comp] using h

end CategoryTheory.Limits
