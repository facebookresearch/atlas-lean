/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalFunctorExchange

/-!
# Actual original cofinal, additive-functor and coefficient-transformation cubes

Arbitrary transformations between additive functors commute with the
native original cofinal maps and their actual product comparisons. The
three faces give a literal native cochain cube, then its native homology
cube in every integer degree. No invertibility of the transformation is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasZeroObject D] [HasCountableProducts D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Arbitrary additive-functor transformations commute with the actual mapped cofinal cochain
map.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$.
Its native complex transformation is $\theta_{\mathcal R_A}$.

Then $\theta_{\mathcal R_A};G_*(\rho_s)=F_*(\rho_s);\theta_{\mathcal R_{s^*A}}$.
This is the actual native complex-transformation naturality equation.

Source: derived here.
-/
theorem nativeRoosCofinalMapped_transformation (θ : F ⟶ G)
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) =
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
      ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app
        (originalRoosComplex (hs.functor.op ⋙ A))) :=
  ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).naturality (nativeRoosRestriction s hs A)).symm

/-- **The actual native cofinal transformation cube has its original comparison face.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$.
Its native complex transformation is $\theta_{\mathcal R_A}$.

The three actual faces give
$\theta_{\mathcal R_A};G_*(\rho_s);c_{G,s^*A}
=c_{F,A};\rho_s^{AF};\mathcal R((s^*A)\theta)$.

Source: derived here.
-/
theorem nativeRoosCofinalTransformation_cube (θ : F ⟶ G)
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
      originalRoosFunctorComparison G (hs.functor.op ⋙ A) =
    originalRoosFunctorComparison F A ≫ nativeRoosRestriction s hs (A ⋙ F) ≫
      originalRoosComplexMap (Functor.whiskerLeft (hs.functor.op ⋙ A) θ) := by
  let θA := (θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)
  have hG := nativeRoosCofinalFunctor_exchange G s hs A
  have hθ := originalRoosFunctorComparison_transformation θ A
  have hsθ := nativeRoosRestriction_naturality s hs (Functor.whiskerLeft A θ)
  calc
    _ = θA ≫ originalRoosFunctorComparison G A ≫ nativeRoosRestriction s hs (A ⋙ G) := by
      exact congrArg (fun q => θA ≫ q) hG
    _ = originalRoosFunctorComparison F A ≫ originalRoosComplexMap (Functor.whiskerLeft A θ) ≫
        nativeRoosRestriction s hs (A ⋙ G) := by
      simpa only [Category.assoc] using
        congrArg (fun q => q ≫ nativeRoosRestriction s hs (A ⋙ G)) hθ
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun q => originalRoosFunctorComparison F A ≫ q) hsθ

/-- **The other actual native cofinal transformation path is the same literal cochain path.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$.
Its native complex transformation is $\theta_{\mathcal R_A}$.

The other actual path satisfies
$F_*(\rho_s);\theta_{\mathcal R_{s^*A}};c_{G,s^*A}
=c_{F,A};\rho_s^{AF};\mathcal R((s^*A)\theta)$.

Source: derived here.
-/
theorem nativeRoosCofinalTransformation_cube_other (θ : F ⟶ G)
    (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
      ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app
        (originalRoosComplex (hs.functor.op ⋙ A))) ≫
      originalRoosFunctorComparison G (hs.functor.op ⋙ A) =
    originalRoosFunctorComparison F A ≫ nativeRoosRestriction s hs (A ⋙ F) ≫
      originalRoosComplexMap (Functor.whiskerLeft (hs.functor.op ⋙ A) θ) := by
  have h := congrArg (fun q => q ≫ originalRoosFunctorComparison G (hs.functor.op ⋙ A))
    (nativeRoosCofinalMapped_transformation θ s hs A).symm
  have hc := nativeRoosCofinalTransformation_cube θ s hs A
  have hpath :
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
        ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app
          (originalRoosComplex (hs.functor.op ⋙ A))) ≫
        originalRoosFunctorComparison G (hs.functor.op ⋙ A) =
      ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A) ≫
        originalRoosFunctorComparison G (hs.functor.op ⋙ A) := by
    simpa only [Category.assoc] using h
  exact hpath.trans hc

/-- **The actual native cofinal transformation cube retains homology in every degree.**
Fix a preadditive $C$ with a zero object and countable products and
$A:\mathbb N^{\mathrm{op}}\to C$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
$\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$ in degrees $0,1$, and $s^*A=A\circ s^{op}$.
For monotone $s$, $\rho_s:\mathcal R_A\to\mathcal R_{s^*A}$ has product/defect maps $R_s,Q_s$.
Fix such a $D$ and an additive $F:C\to D$, with independent universes.
Write $AF=F\circ A$, $F_*$ for its native complex functor,
$\Phi_{F,A}:F(P_A)\to P_{AF}$ and $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$.
Also fix additive $G:C\to D$ and arbitrary $\theta:F\to G$.
Its native complex transformation is $\theta_{\mathcal R_A}$.

Assume $D$ has native homology and fix $n\in\mathbb Z$. Applying $H^n$ to the actual cube gives
$H^n(\theta);H^n(G_*\rho_s);H^n(c_{G,s^*A})
=H^n(c_{F,A});H^n(\rho_s^{AF});H^n(\mathcal R((s^*A)\theta))$.

Source: derived here.
-/
theorem nativeRoosCofinalTransformation_homology_cube [CategoryWithHomology D]
    (θ : F ⟶ G) (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((θ.mapHomologicalComplex (ComplexShape.up ℤ)).app (originalRoosComplex A)) n ≫
      HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (nativeRoosRestriction s hs A)) n ≫
      HomologicalComplex.homologyMap (originalRoosFunctorComparison G (hs.functor.op ⋙ A)) n =
    HomologicalComplex.homologyMap (originalRoosFunctorComparison F A) n ≫
      HomologicalComplex.homologyMap (nativeRoosRestriction s hs (A ⋙ F)) n ≫
      HomologicalComplex.homologyMap
        (originalRoosComplexMap (Functor.whiskerLeft (hs.functor.op ⋙ A) θ)) n := by
  have h := congrArg (fun q => HomologicalComplex.homologyMap q n)
    (nativeRoosCofinalTransformation_cube θ s hs A)
  simpa only [HomologicalComplex.homologyMap_comp] using h

end CategoryTheory.Limits
