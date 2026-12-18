/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctorHomologyOneReadout
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalCriterion

/-!
# Actual first-homology criterion for the original Roos functor comparison

The actual source and target native cokernel charts identify invertibility
of the first-homology comparison with invertibility of the raw
mapped-difference cokernel map. The finite cofinal raw-cokernel criterion
then gives first-homology independence of the cofinal schedule. These are
degree-one statements, not a claim that an arbitrary functor comparison
is an Iso or a quasi-isomorphism in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual first-homology comparison is invertible iff the raw mapped-difference comparison is.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix preadditive $C$ with zero object and countable products, abelian $D$ with countable products,
additive $F:C\to D$ and inverse $A$. Let $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$
be the actual native comparison and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$ its raw map.
Then $H^1(c_{F,A})$ is an Iso iff $\chi_{F,A}$ is one, through the two actual native charts.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_one_isIso_iff (A : ℕᵒᵖ ⥤ C) :
    IsIso (homologyMap (originalRoosFunctorComparison F A) 1) ↔
      IsIso (mappedDifferenceCokernelComparison F A) := by
  let a := homologyMap (originalRoosFunctorComparison F A) 1
  let χ := mappedDifferenceCokernelComparison F A
  let e := mappedRoosHomologyOneCokernel F A
  let e' := originalRoosHomologyOneCokernel (A ⋙ F)
  have h : a ≫ e'.hom = e.hom ≫ χ :=
    originalRoosFunctorComparison_homology_one_readout F A
  constructor
  · intro ha
    letI : IsIso a := ha
    letI : IsIso (e.hom ≫ χ) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_left e.hom χ
  · intro hχ
    letI : IsIso χ := hχ
    letI : IsIso (a ≫ e'.hom) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right a e'.hom

/-- **Actual first-homology comparison criterion is independent of a cofinal schedule.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ as above and monotone cofinal $s$. The actual first-homology maps
$H^1(c_{F,A})$ and $H^1(c_{F,s^*A})$ are invertible simultaneously.
The finite raw-cokernel vertical Isos and actual source/target charts supply the criterion;
neither horizontal map is assumed invertible.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_one_cofinal_iff (s : ℕ → ℕ)
    (hs : Monotone s) (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    IsIso (homologyMap (originalRoosFunctorComparison F A) 1) ↔
      IsIso (homologyMap (originalRoosFunctorComparison F (hs.functor.op ⋙ A)) 1) :=
  (originalRoosFunctorComparison_homology_one_isIso_iff F A).trans
    ((mappedDifferenceCokernelComparison_isIso_cofinal_iff F s hs hc A).trans
      (originalRoosFunctorComparison_homology_one_isIso_iff F (hs.functor.op ⋙ A)).symm)

/-- **Actual mapped native class characteristic for the first-homology comparison.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ as above and the native source class
$q_{F,A}:F(P_A)\to H^1(F_*\mathcal R_A)$. With target chart
$\zeta_{AF}:H^1(\mathcal R_{AF})\cong\operatorname{coker}(D_{AF})$,
$q_{F,A};H^1(c_{F,A});\zeta_{AF}=\Phi_{F,A};\pi_{D_{AF}}$.
This keeps the original product comparison and quotient, without an image-of-homology claim.

Source: derived here.
-/
theorem originalRoosFunctorComparison_homology_one_class (A : ℕᵒᵖ ⥤ C) :
    mappedRoosCochainClass F A ≫ homologyMap (originalRoosFunctorComparison F A) 1 ≫
        (originalRoosHomologyOneCokernel (A ⋙ F)).hom =
      SequentialRoos.productComparison F A ≫ cokernel.π (sequentialDifference (A ⋙ F)) := by
  have h := congrArg (fun q => mappedRoosCochainClass F A ≫ q)
    (originalRoosFunctorComparison_homology_one_readout F A)
  calc
    _ = (mappedRoosCochainClass F A ≫ (mappedRoosHomologyOneCokernel F A).hom) ≫
        mappedDifferenceCokernelComparison F A := by
      simpa only [Category.assoc] using h
    _ = _ := by
      rw [mappedRoosCochainClass_projection, mappedDifferenceCokernelComparison_projection]

end CategoryTheory.Limits
