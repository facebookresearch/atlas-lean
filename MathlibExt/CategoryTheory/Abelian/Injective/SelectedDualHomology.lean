/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualComparison
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# **Homology readers of opposite selected injective model maps**

Let $C$ be abelian and $P_X,Q_X$ chosen injective resolutions. The
homology of each canonical projective dual identifies with the opposite
of the homology of the original injective cocomplex. The actual opposite
descents and identity-base family comparisons retain those homology
readers. These equations use the original cochain maps and their
opposites, rather than a supplied model-comparison square.

For $f:X\to Y$ in $C^{\mathrm{op}}$, $d_P(f)$ denotes the opposite chosen
descent. For $n\in\mathbb N$, $h_{P,X}^n$ is the homology-op comparison.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P Q : ∀ X : C, InjectiveResolution X)

/-- **Original opposite homology chart.**
Let $C$ be abelian, $P_X$ actual injective resolutions and $n\in\mathbb N$. The native
homology-op chart identifies the homology of the actual projective dual with the opposite
homology of $P_X$.

 For $X\in C^{\mathrm{op}}$ and
$n\in\mathbb N$, the canonical comparison gives
$H_n(P_X^{\mathrm{op}})\cong H^n(P_{X^{\mathrm{unop}}})^{\mathrm{op}}$.

Source: Mathlib.Algebra.Homology.Opposite. -/
def homologyIso (n : ℕ) (X : Cᵒᵖ) :
    (resolution P X).complex.homology n ≅ op ((P X.unop).cocomplex.homology n) :=
  (P X.unop).cocomplex.homologyOp n

/-- **Opposite source-map reader.**
Let $C$ be abelian, $P_X$ actual injective resolutions and $n\in\mathbb N$. The native
homology-op chart identifies the homology of the actual projective dual with the opposite
homology of $P_X$.

 For $f:X\to Y$, the actual opposite descent
retains $h_{P,Y}^n H_n(d_P(f))=H^n(m_P(f^{\mathrm{unop}}))^{\mathrm{op}}h_{P,X}^n$.

Source: derived here. -/
@[reassoc]
theorem homologyIso_naturality (n : ℕ) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap (cochainMap P f) n ≫ (homologyIso P n Y).hom =
      (homologyIso P n X).hom ≫
        (HomologicalComplex.homologyMap (Selected.cochainMap P f.unop) n).op :=
  HomologicalComplex.homologyOp_hom_naturality (Selected.cochainMap P f.unop) n

/-- **Opposite identity-base comparison reader.**
Let $C$ be abelian, $P_X$ actual injective resolutions and $n\in\mathbb N$. The native
homology-op chart identifies the homology of the actual projective dual with the opposite
homology of $P_X$.

 The actual family map from the
dual of $Q_X$ to the dual of $P_X$ retains the original homology-op charts.

Source: derived here. -/
@[reassoc]
theorem homologyIso_comparison (n : ℕ) (X : Cᵒᵖ) :
    HomologicalComplex.homologyMap (comparisonEquiv P Q X).hom n ≫
        (homologyIso P n X).hom =
      (homologyIso Q n X).hom ≫
        (HomologicalComplex.homologyMap
          (InjectiveResolution.desc (𝟙 X.unop) (Q X.unop) (P X.unop)) n).op :=
  HomologicalComplex.homologyOp_hom_naturality
    (InjectiveResolution.desc (𝟙 X.unop) (Q X.unop) (P X.unop)) n

/-- **Actual opposite augmentation reader.**
Let $C$ be abelian, $P_X$ actual injective resolutions and $n\in\mathbb N$. The native
homology-op chart identifies the homology of the actual projective dual with the opposite
homology of $P_X$.

 The opposite cochain map has the
original degree-zero projective augmentation equation, hence its original base.

Source: derived here. -/
@[reassoc]
theorem homologySource_zero_augmentation {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (cochainMap P f).f 0 ≫ (resolution P Y).π.f 0 =
      (resolution P X).π.f 0 ≫ f :=
  cochainMap_zero_augmentation P f

end CategoryTheory.InjectiveResolution.Selected.Dual
