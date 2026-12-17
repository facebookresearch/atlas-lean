/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalCoefficientComparison
public import Mathlib.Algebra.Homology.Additive

/-!
# Naturality of the original total coefficient comparison

For additive functors $F,G:C\to D$ and a natural transformation $\eta:F\to G$,
the actual coefficient map of a bicomplex induces a map on its original total.
The canonical comparisons $\kappa_F:\operatorname{Tot}(FM)\to F\operatorname{Tot}(M)$
and $\kappa_G$ satisfy
$\kappa_G\circ\operatorname{Tot}(\eta_M)=\eta_{\operatorname{Tot}(M)}\circ\kappa_F$.

**Hypotheses.** The categories are preadditive and the displayed shapes are
compatible total-complex shapes. The original total and both coefficient totals
exist; $\eta$ is arbitrary.

**Source.** Derived here from the native original total-injection characteristic,
the canonical coefficient comparison, and naturality of $\eta$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w₁ w₂ w₃

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

/-- **The actual coefficient map of a bicomplex.** For $\eta:F\to G$ and a
bicomplex $M$ of shapes $c_1,c_2$, map $\eta$ through the two original
homological-complex structures. Its component at $(i,j)$ is $\eta_{M^{i,j}}$.

**Hypotheses.** $C,D$ are preadditive and $F,G:C\to D$ are additive.

**Source.** The native transformation on homological complexes, applied twice. -/
def mapCoefficientBicomplexNatTrans (η : F ⟶ G) (M : HomologicalComplex₂ C c₁ c₂) :
    mapCoefficientBicomplex F M ⟶ mapCoefficientBicomplex G M :=
  (NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex η c₂) c₁).app M

/-- **Original coefficient component.** At each pair $(i,j)$, the mapped
bicomplex morphism is exactly $\eta_{M^{i,j}}$.

**Hypotheses.** $C,D$ are preadditive, $F,G$ are additive, and $M$ has shapes
$c_1,c_2$; $\eta:F\to G$ is arbitrary.

**Source.** The native component definition. -/
@[simp]
lemma mapCoefficientBicomplexNatTrans_f (η : F ⟶ G)
    (M : HomologicalComplex₂ C c₁ c₂) (i : I₁) (j : I₂) :
    ((mapCoefficientBicomplexNatTrans F G η M).f i).f j =
      η.app ((M.X i).X j) := rfl

/-- **Coefficient identity.** The identity of an additive functor induces
the identity of its actual coefficient bicomplex.

**Hypotheses.** $C,D$ are preadditive, $F:C\to D$ is additive, and $M$ has
shapes $c_1,c_2$.

**Source.** The two native homological-complex component identities. -/
@[simp]
lemma mapCoefficientBicomplexNatTrans_id (M : HomologicalComplex₂ C c₁ c₂) :
    mapCoefficientBicomplexNatTrans F F (𝟙 F) M = 𝟙 (mapCoefficientBicomplex F M) := by
  ext i j
  rfl

/-- **Coefficient composition.** For $\eta:F\to G$ and $\theta:G\to H$,
mapping their composite equals composing the two actual coefficient maps.

**Hypotheses.** $C,D$ are preadditive; $F,G,H:C\to D$ are additive and $M$
has shapes $c_1,c_2$.

**Source.** The two native homological-complex component composition laws. -/
@[simp]
lemma mapCoefficientBicomplexNatTrans_comp {H : C ⥤ D} [H.Additive]
    (η : F ⟶ G) (θ : G ⟶ H) (M : HomologicalComplex₂ C c₁ c₂) :
    mapCoefficientBicomplexNatTrans F H (η ≫ θ) M =
      mapCoefficientBicomplexNatTrans F G η M ≫
        mapCoefficientBicomplexNatTrans G H θ M := by
  ext i j
  rfl

variable (c₃ : ComplexShape I₃) [TotalComplexShape c₁ c₂ c₃]
  (η : F ⟶ G) (M : HomologicalComplex₂ C c₁ c₂)
  [M.HasTotal c₃] [(mapCoefficientBicomplex F M).HasTotal c₃]
  [(mapCoefficientBicomplex G M).HasTotal c₃]

/-- **Naturality of the original total comparison.** The actual coefficient
map and canonical original-fiber comparisons satisfy
$\kappa_G\circ\operatorname{Tot}(\eta_M)=\eta_{\operatorname{Tot}(M)}\circ\kappa_F$.

**Hypotheses.** $C,D$ are preadditive, $F,G:C\to D$ are additive, and the
original total and both coefficient totals of $M$ exist for $c_1,c_2,c_3$.
These shapes have the native total-complex compatibility.
The transformation $\eta:F\to G$ is arbitrary; no exactness of $F,G$ is used.

**Source.** Original total-injection extensionality and naturality of $\eta$. -/
@[reassoc]
lemma totalCoefficientComparison_natTrans :
    total.map (mapCoefficientBicomplexNatTrans F G η M) c₃ ≫
        totalCoefficientComparison G c₃ M =
      totalCoefficientComparison F c₃ M ≫
        (NatTrans.mapHomologicalComplex η c₃).app (M.total c₃) := by
  ext n
  apply total.hom_ext (K := mapCoefficientBicomplex F M) (c₁₂ := c₃)
  intro i j h
  change (mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫
      ((total.map (mapCoefficientBicomplexNatTrans F G η M) c₃).f n ≫
        totalCoefficientComponent G c₃ M n) =
    (mapCoefficientBicomplex F M).ιTotal c₃ i j n h ≫
      (totalCoefficientComponent F c₃ M n ≫ η.app ((M.total c₃).X n))
  calc
    _ = η.app ((M.X i).X j) ≫ G.map (M.ιTotal c₃ i j n h) := by
      rw [← Category.assoc, ιTotal_map]
      simp only [mapCoefficientBicomplexNatTrans_f, Category.assoc,
        totalCoefficientComponent_injection]
    _ = F.map (M.ιTotal c₃ i j n h) ≫ η.app ((M.total c₃).X n) :=
      (η.naturality (M.ιTotal c₃ i j n h)).symm
    _ = _ := by
      rw [← totalCoefficientComponent_injection F c₃ M i j n h]
      exact Category.assoc _ _ _

end HomologicalComplex₂
