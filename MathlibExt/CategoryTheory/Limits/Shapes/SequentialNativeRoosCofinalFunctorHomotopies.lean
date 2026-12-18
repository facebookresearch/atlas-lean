/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalProductReturns
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementAdditiveFunctor

/-!
# Actual additive-functor transport of both finite original cofinal return homotopies

The actual positive source homotopy is carried by the public finite
refinement comparison. The negative selected homotopy also retains its
actual inverse coefficient. Their original product characteristics and
both derivative squares are transported without product preservation.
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

/-- **Actual additive-functor transport of the positive original cofinal return homotopy.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The actual positive return satisfies $F(H_A);\Phi_{F,A}=\Phi_{F,A};H_{AF}$.

Source: derived here.
-/
theorem nativeCofinalSourceReturnHomotopy_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (nativeCofinalSourceReturnHomotopy s hs hc A) ≫ SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F A ≫ nativeCofinalSourceReturnHomotopy s hs hc (A ⋙ F) := by
  simpa only [nativeCofinalSourceReturnHomotopy, SequentialRoos.productComparison] using
    piComparison_refinementHomotopy F A id (s ∘ leastCofinalIndex s hc) monotone_id
      (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc)

/-- **Actual additive-functor transport of the negative selected cofinal return homotopy.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The actual negative return satisfies $F(H_B);\Phi_{F,B}=\Phi_{F,B};H_{BF}$,
retaining its earned inverse bonding coefficient.

Source: derived here.
-/
theorem nativeCofinalSelectedReturnHomotopy_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (nativeCofinalSelectedReturnHomotopy s hs hc A) ≫
        SequentialRoos.productComparison F (hs.functor.op ⋙ A) =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        nativeCofinalSelectedReturnHomotopy s hs hc (A ⋙ F) := by
  simp only [nativeCofinalSelectedReturnHomotopy, F.map_neg, F.map_comp,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
  rw [nativeCofinalImageBackProduct_functor]
  have h := piComparison_refinementHomotopy F (hs.functor.op ⋙ A)
    (leastCofinalIndex s hc ∘ s) id ((leastCofinalIndex_monotone s hc).comp hs) monotone_id
    (leastCofinalIndex_selected_le s hc)
  simpa only [SequentialRoos.productComparison, Category.assoc] using
    congrArg (fun q => -(q ≫ sequentialProductMap
      (nativeCofinalImageBackCoefficient s hs hc (A ⋙ F)))) h

/-- **The actual positive source derivative retains the original product comparison.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The positive source derivative satisfies
$F(D_AH_A);\Phi_{F,A}=\Phi_{F,A};D_{AF};H_{AF}$.

Source: derived here.
-/
theorem nativeCofinalSourceReturn_left_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference A ≫ nativeCofinalSourceReturnHomotopy s hs hc A) ≫
        SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F A ≫ sequentialDifference (A ⋙ F) ≫
        nativeCofinalSourceReturnHomotopy s hs hc (A ⋙ F) := by
  simp only [F.map_comp, Category.assoc, nativeCofinalSourceReturnHomotopy_functor]
  have h := congrArg (fun q => q ≫ nativeCofinalSourceReturnHomotopy s hs hc (A ⋙ F))
    (SequentialRoos.productComparison_difference F A)
  simpa only [Category.assoc] using h

/-- **The actual positive target derivative retains the original product comparison.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The positive target derivative satisfies
$F(H_AD_A);\Phi_{F,A}=\Phi_{F,A};H_{AF};D_{AF}$.

Source: derived here.
-/
theorem nativeCofinalSourceReturn_right_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (nativeCofinalSourceReturnHomotopy s hs hc A ≫ sequentialDifference A) ≫
        SequentialRoos.productComparison F A =
      SequentialRoos.productComparison F A ≫ nativeCofinalSourceReturnHomotopy s hs hc (A ⋙ F) ≫
        sequentialDifference (A ⋙ F) := by
  simp only [F.map_comp, Category.assoc, SequentialRoos.productComparison_difference]
  have h := congrArg (fun q => q ≫ sequentialDifference (A ⋙ F))
    (nativeCofinalSourceReturnHomotopy_functor F s hs hc A)
  simpa only [Category.assoc] using h

/-- **The actual negative selected source derivative retains the original product comparison.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The negative selected source derivative satisfies
$F(D_BH_B);\Phi_{F,B}=\Phi_{F,B};D_{BF};H_{BF}$.

Source: derived here.
-/
theorem nativeCofinalSelectedReturn_left_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference (hs.functor.op ⋙ A) ≫
      nativeCofinalSelectedReturnHomotopy s hs hc A) ≫
        SequentialRoos.productComparison F (hs.functor.op ⋙ A) =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        sequentialDifference (hs.functor.op ⋙ A ⋙ F) ≫
        nativeCofinalSelectedReturnHomotopy s hs hc (A ⋙ F) := by
  simp only [F.map_comp, Category.assoc, nativeCofinalSelectedReturnHomotopy_functor]
  have h := congrArg (fun q => q ≫ nativeCofinalSelectedReturnHomotopy s hs hc (A ⋙ F))
    (SequentialRoos.productComparison_difference F (hs.functor.op ⋙ A))
  simpa only [Category.assoc] using h

/-- **The actual negative selected target derivative retains the original product comparison.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Here $s$ is cofinal, meaning $\forall n\,\exists k,\ n\le s(k)$; let $t$ be its least upper
index and $B=s^*A$. Write $H_A:P_A\to P_A$ and $H_B:P_B\to P_B$ for the positive
source and negative selected finite return maps, including the selected inverse coefficient.

The negative selected target derivative satisfies
$F(H_BD_B);\Phi_{F,B}=\Phi_{F,B};H_{BF};D_{BF}$.

Source: derived here.
-/
theorem nativeCofinalSelectedReturn_right_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C) :
    F.map (nativeCofinalSelectedReturnHomotopy s hs hc A ≫
      sequentialDifference (hs.functor.op ⋙ A)) ≫
        SequentialRoos.productComparison F (hs.functor.op ⋙ A) =
      SequentialRoos.productComparison F (hs.functor.op ⋙ A) ≫
        nativeCofinalSelectedReturnHomotopy s hs hc (A ⋙ F) ≫
        sequentialDifference (hs.functor.op ⋙ A ⋙ F) := by
  simp only [F.map_comp, Category.assoc, SequentialRoos.productComparison_difference]
  have h := congrArg (fun q => q ≫ sequentialDifference (hs.functor.op ⋙ A ⋙ F))
    (nativeCofinalSelectedReturnHomotopy_functor F s hs hc A)
  simpa only [Category.assoc] using h

end CategoryTheory.Limits
