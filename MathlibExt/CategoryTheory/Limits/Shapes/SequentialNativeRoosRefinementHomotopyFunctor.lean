/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosRefinementTwoCell
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorHomotopies

/-!
# Actual additive-functor exchange for the finite native refinement homotopy datum

The native degree-one-to-zero homotopy datum is carried through the actual
original functor comparisons. Its unique nonzero component reduces to the
public finite refinement product-comparison square; all other components
are zero. This records the actual two-cell data, without identifying
homotopies whose endpoints have different source models.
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

/-- **The actual finite native refinement homotopy datum exchanges with every additive functor.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Fix monotone $r,s$ with $r\le s$ and the original bonding coefficient
$\beta:s^*A\to r^*A$. The finite $H_{r,s}:P_A\to P_{r^*A}$ satisfies
$D_AH=R_sP(\beta)-R_r$ and $HD_{r^*A}=Q_sP(\beta)-Q_r$; $N(H)$ is its native null map.

For $i,j\in\mathbb Z$ with $j+1=i$, let $h_H^{i,j}:\mathcal R_A^i\to\mathcal R_{r^*A}^j$
be the native datum of $H=H_{r,s}$. Then
$F(h_H^{i,j});c_{F,r^*A}^j=c_{F,A}^i;h_{H_{AF}}^{i,j}$.
Its sole potentially nonzero component is $(i,j)=(1,0)$.

Source: derived here.
-/
theorem nativeRoosRefinementHomotopyDatum_functor (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    F.map (originalRoosHomotopyDatum (refinementHomotopy A r s hr hs h) i j hij) ≫
        (originalRoosFunctorComparison F (hr.functor.op ⋙ A)).f j =
      (originalRoosFunctorComparison F A).f i ≫
        originalRoosHomotopyDatum (refinementHomotopy (A ⋙ F) r s hr hs h) i j hij := by
  by_cases hi : i = 1
  · subst i
    have hj : j = 0 := by
      change j + 1 = (1 : ℤ) at hij
      omega
    subst j
    rw [originalRoosHomotopyDatum_one_zero, originalRoosHomotopyDatum_one_zero,
      originalRoosFunctorComparison_zero, originalRoosFunctorComparison_one]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have hΦ := piComparison_refinementHomotopy F A r s hr hs h
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc, SequentialRoos.productComparison] using
      congrArg (fun q => F.map (originalRoosTermOne A).hom ≫ q ≫
        (originalRoosTermZero (hr.functor.op ⋙ A ⋙ F)).inv) hΦ
  · simp only [originalRoosHomotopyDatum_zero _ i j hij hi, F.map_zero,
      zero_comp, comp_zero]

/-- **The actual positive source-return homotopy datum retains the native functor comparison.**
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

For $i,j\in\mathbb Z$ with $j+1=i$, the actual source datum
$h_{H_A}^{i,j}:\mathcal R_A^i\to\mathcal R_A^j$ satisfies
$F(h_{H_A}^{i,j});c_{F,A}^j=c_{F,A}^i;h_{H_{AF}}^{i,j}$.

Source: derived here.
-/
theorem nativeRoosSourceReturnHomotopyDatum_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    F.map (originalRoosHomotopyDatum (nativeCofinalSourceReturnHomotopy s hs hc A) i j hij) ≫
        (originalRoosFunctorComparison F A).f j =
      (originalRoosFunctorComparison F A).f i ≫
        originalRoosHomotopyDatum (nativeCofinalSourceReturnHomotopy s hs hc (A ⋙ F)) i j hij := by
  simpa only [nativeCofinalSourceReturnHomotopy] using
    nativeRoosRefinementHomotopyDatum_functor F A id (s ∘ leastCofinalIndex s hc)
      monotone_id (hs.comp (leastCofinalIndex_monotone s hc)) (leastCofinalIndex_spec s hc) i j hij

/-- **The actual negative selected-return homotopy datum retains the native functor comparison.**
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

For $i,j\in\mathbb Z$ with $j+1=i$, the actual selected datum
$h_{H_B}^{i,j}:\mathcal R_B^i\to\mathcal R_B^j$ satisfies
$F(h_{H_B}^{i,j});c_{F,B}^j=c_{F,B}^i;h_{H_{BF}}^{i,j}$.
The negative sign and inverse bonding coefficient remain in the displayed datum.

Source: derived here.
-/
theorem nativeRoosSelectedReturnHomotopyDatum_functor (s : ℕ → ℕ) (hs : Monotone s)
    (hc : ∀ n, ∃ k, n ≤ s k) (A : ℕᵒᵖ ⥤ C)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    F.map (originalRoosHomotopyDatum (nativeCofinalSelectedReturnHomotopy s hs hc A) i j hij) ≫
        (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f j =
      (originalRoosFunctorComparison F (hs.functor.op ⋙ A)).f i ≫
        originalRoosHomotopyDatum
          (nativeCofinalSelectedReturnHomotopy s hs hc (A ⋙ F)) i j hij := by
  by_cases hi : i = 1
  · subst i
    have hj : j = 0 := by
      change j + 1 = (1 : ℤ) at hij
      omega
    subst j
    rw [originalRoosHomotopyDatum_one_zero, originalRoosHomotopyDatum_one_zero,
      originalRoosFunctorComparison_zero, originalRoosFunctorComparison_one]
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.map_inv_hom'_assoc]
    have hΦ := nativeCofinalSelectedReturnHomotopy_functor F s hs hc A
    simpa only [Category.assoc, Functor.map_inv_hom'_assoc] using
      congrArg (fun q => F.map (originalRoosTermOne (hs.functor.op ⋙ A)).hom ≫ q ≫
        (originalRoosTermZero (hs.functor.op ⋙ A ⋙ F)).inv) hΦ
  · simp only [originalRoosHomotopyDatum_zero _ i j hij hi, F.map_zero,
      zero_comp, comp_zero]

end CategoryTheory.Limits
