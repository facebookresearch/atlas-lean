/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CoefficientModels

/-!
# **Complexes of injective model rows**

For an original complex $K$, prolongation of the additive selected-family
functor gives a complex of homotopy-category objects represented by the
Nat-indexed injective resolutions $P_{K^i}$. Its differential is the
homotopy class of the original chosen descent. Family and coefficient
comparisons give the corresponding original row-complex maps.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD w

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P Q : ∀ X : C, InjectiveResolution X)
variable {I : Type w} (c : ComplexShape I)

/-- **Model rows.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$K\mapsto(\mathcal M_P(K^i),\mathcal M_P(d^{i,j}))$.

Source: derived here. -/
def modelRows (K : HomologicalComplex C c) :
    HomologicalComplex (HomotopyCategory C (ComplexShape.up ℕ)) c :=
  ((models P).mapHomologicalComplex c).obj K

@[simp]
theorem modelRows_X (K : HomologicalComplex C c) (i : I) :
    (modelRows P c K).X i = (models P).obj (K.X i) := rfl

/-- **Model rows d.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$d_{\mathcal M_P(K)}^{i,j}=[m_P(d_K^{i,j})]$.

Source: derived here. -/
@[simp]
theorem modelRows_d (K : HomologicalComplex C c) (i j : I) :
    (modelRows P c K).d i j =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainMap P (K.d i j)) := rfl

/-- **Model rows map.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$u\mapsto(\mathcal M_P(u^i))_i$.

Source: derived here. -/
def modelRowsMap {K L : HomologicalComplex C c} (f : K ⟶ L) :
    modelRows P c K ⟶ modelRows P c L :=
  ((models P).mapHomologicalComplex c).map f

@[simp]
theorem modelRowsMap_f {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    (modelRowsMap P c f).f i = (models P).map (f.f i) := rfl

/-- **Model rows comparison.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$\mathcal M_P(K)\cong\mathcal M_Q(K)$.

Source: derived here. -/
def modelRowsComparison (K : HomologicalComplex C c) :
    modelRows P c K ≅ modelRows Q c K :=
  (NatIso.mapHomologicalComplex (comparison P Q) c).app K

/-- **Model rows comparison hom f.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$(\theta_K)^i=\theta_{P,Q,K^i}$.

Source: derived here. -/
@[simp]
theorem modelRowsComparison_hom_f (K : HomologicalComplex C c) (i : I) :
    (modelRowsComparison P Q c K).hom.f i = (comparison P Q).hom.app (K.X i) := rfl

/-- **Model rows comparison d.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$\theta^j d_P^{i,j}=d_Q^{i,j}\theta^i$.

Source: derived here. -/
@[reassoc]
theorem modelRowsComparison_d (K : HomologicalComplex C c) (i j : I) :
    (modelRows P c K).d i j ≫ (modelRowsComparison P Q c K).hom.f j =
      (modelRowsComparison P Q c K).hom.f i ≫ (modelRows Q c K).d i j :=
  ((comparison P Q).hom.naturality (K.d i j))

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **Coefficient rows.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$K\mapsto(\mathcal M_{P,F}(K^i),\mathcal M_{P,F}(d^{i,j}))$.

Source: derived here. -/
def coefficientRows (K : HomologicalComplex C c) :
    HomologicalComplex (HomotopyCategory D (ComplexShape.up ℕ)) c :=
  ((coefficientModels P F).mapHomologicalComplex c).obj K

@[simp]
theorem coefficientRows_X (K : HomologicalComplex C c) (i : I) :
    (coefficientRows P c F K).X i = (coefficientModels P F).obj (K.X i) := rfl

/-- **Coefficient rows d.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$d^{i,j}=[F(m_P(d_K^{i,j}))]$.

Source: derived here. -/
@[simp]
theorem coefficientRows_d (K : HomologicalComplex C c) (i j : I) :
    (coefficientRows P c F K).d i j =
      (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainMap P (K.d i j))) :=
  coefficientModels_map P F (K.d i j)

/-- **Coefficient rows comparison.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$\mathcal M_{P,F}(K)\cong\mathcal M_{Q,F}(K)$.

Source: derived here. -/
def coefficientRowsComparison (K : HomologicalComplex C c) :
    coefficientRows P c F K ≅ coefficientRows Q c F K :=
  (NatIso.mapHomologicalComplex (coefficientComparison P Q F) c).app K

/-- **Coefficient rows map.**
Let $C,D$ be abelian, $P,Q$ chosen families and $F,G:C\to D$ additive. Let $K$ have shape $c$ on
$I$.

$\tau_K^i=[\tau(P_{K^i})]$.

Source: derived here. -/
def coefficientRowsMap {G : C ⥤ D} [G.Additive] (τ : F ⟶ G)
    (K : HomologicalComplex C c) : coefficientRows P c F K ⟶ coefficientRows P c G K :=
  (NatTrans.mapHomologicalComplex (coefficientMap P τ) c).app K

@[simp]
theorem coefficientRowsMap_f {G : C ⥤ D} [G.Additive] (τ : F ⟶ G)
    (K : HomologicalComplex C c) (i : I) :
    (coefficientRowsMap P c F τ K).f i = (coefficientMap P τ).app (K.X i) := rfl

end CategoryTheory.InjectiveResolution.Selected
