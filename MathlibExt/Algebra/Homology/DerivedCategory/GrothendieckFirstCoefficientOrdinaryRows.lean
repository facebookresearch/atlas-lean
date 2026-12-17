/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientFiveTermNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientIsoNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryFiveTerm

/-!
# First-functor coefficient maps at the ordinary composite abutment

The original five-term edges and the computed ordinary-composition
isomorphism identify the middle coefficient with \(R^n(\alpha G)\).
The three resulting row morphisms use the original second-page maps
\(R^pG(R^q\alpha)\) and retain both source-injective acyclicity conditions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ A) [G.Additive]
  [PreservesFiniteLimits G]
  (hF : ∀ (J : C) [Injective J] (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))
  (hF' : ∀ (J : C) [Injective J] (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (F'.obj J)))

/-- **Ordinary leading-edge first-functor square.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Thus \(L_F:R^1G(R^0F(X))\to
R^1(GF)(X)\).

\(R^1G(R^0\alpha_X)\gg L_{F'}=L_F\gg R^1(\alpha G)_X.\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermFirst_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    (G.rightDerived 1).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckOrdinaryFiveTermFirst F' G hF' X =
      nativeGrothendieckOrdinaryFiveTermFirst F G hF X ≫
        ((whiskerRight α G).rightDerived 1).app X := by
  have h₀ := nativeGrothendieckFiveTermFirst_first_coefficient_naturality G α X
  have h₁ := nativeGrothendieckOrdinaryCompositionIso_inv_first_coefficient_naturality
    G hF hF' α X 1
  unfold nativeGrothendieckOrdinaryFiveTermFirst
  calc
    _ = ((G.rightDerived 1).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckFiveTermFirst F' G X) ≫
        (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 1).inv := by
      simp only [Category.assoc]
    _ = (nativeGrothendieckFiveTermFirst F G X ≫
        nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1) ≫
        (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 1).inv := by rw [h₀]
    _ = nativeGrothendieckFiveTermFirst F G X ≫
        (nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1 ≫
          (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 1).inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [← h₁]; simp only [Category.assoc]

/-- **Ordinary degree-one-edge first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Thus \(A_F:R^1(GF)(X)\to
R^0G(R^1F(X))\).

\(R^1(\alpha G)_X\gg A_{F'}=A_F\gg R^0G(R^1\alpha_X).\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermDegreeOne_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    ((whiskerRight α G).rightDerived 1).app X ≫
        nativeGrothendieckOrdinaryFiveTermDegreeOne F' G hF' X =
      nativeGrothendieckOrdinaryFiveTermDegreeOne F G hF X ≫
        (G.rightDerived 0).map ((α.rightDerived 1).app X) := by
  have h₀ := nativeGrothendieckOrdinaryCompositionComparison_first_coefficient_naturality G α X 1
  have h₁ := nativeGrothendieckFiveTermDegreeOne_first_coefficient_naturality G α X
  unfold nativeGrothendieckOrdinaryFiveTermDegreeOne
  change ((whiskerRight α G).rightDerived 1).app X ≫
      (nativeGrothendieckOrdinaryCompositionComparison F' G X 1 ≫
        nativeGrothendieckFiveTermDegreeOne F' G X) =
    (nativeGrothendieckOrdinaryCompositionComparison F G X 1 ≫
      nativeGrothendieckFiveTermDegreeOne F G X) ≫
      (G.rightDerived 0).map ((α.rightDerived 1).app X)
  calc
    _ = (((whiskerRight α G).rightDerived 1).app X ≫
        nativeGrothendieckOrdinaryCompositionComparison F' G X 1) ≫
        nativeGrothendieckFiveTermDegreeOne F' G X := by simp only [Category.assoc]
    _ = (nativeGrothendieckOrdinaryCompositionComparison F G X 1 ≫
        nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1) ≫
        nativeGrothendieckFiveTermDegreeOne F' G X := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Ordinary degree-two-edge first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Thus \(B_F:R^2G(R^0F(X))\to
R^2(GF)(X)\).

\(R^2G(R^0\alpha_X)\gg B_{F'}=B_F\gg R^2(\alpha G)_X.\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryFiveTermDegreeTwo_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    (G.rightDerived 2).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckOrdinaryFiveTermDegreeTwo F' G hF' X =
      nativeGrothendieckOrdinaryFiveTermDegreeTwo F G hF X ≫
        ((whiskerRight α G).rightDerived 2).app X := by
  have h₀ := nativeGrothendieckFiveTermDegreeTwo_first_coefficient_naturality G α X
  have h₁ := nativeGrothendieckOrdinaryCompositionIso_inv_first_coefficient_naturality
    G hF hF' α X 2
  unfold nativeGrothendieckOrdinaryFiveTermDegreeTwo
  calc
    _ = ((G.rightDerived 2).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckFiveTermDegreeTwo F' G X) ≫
        (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 2).inv := by
      simp only [Category.assoc]
    _ = (nativeGrothendieckFiveTermDegreeTwo F G X ≫
        nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 2) ≫
        (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 2).inv := by rw [h₀]
    _ = nativeGrothendieckFiveTermDegreeTwo F G X ≫
        (nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 2 ≫
          (nativeGrothendieckOrdinaryCompositionIso F' G hF' X 2).inv) := by
      simp only [Category.assoc]
    _ = _ := by rw [← h₁]; simp only [Category.assoc]

/-- **Ordinary initial-row first-functor map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Write \(\mathsf
I_F=(R^1G(R^0F(X))\xrightarrow{L_F}R^1(GF)(X)\xrightarrow{A_F}R^0G(R^1F(X)))\).

\(\mathsf I_F\to\mathsf I_{F'},\qquad(R^1G(R^0\alpha_X),\ R^1(\alpha G)_X,\
R^0G(R^1\alpha_X)).\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermInitialRowFirstCoefficientMap (α : F ⟶ F') (X : C) :
    nativeGrothendieckOrdinaryFiveTermInitialRow F G hF X ⟶
      nativeGrothendieckOrdinaryFiveTermInitialRow F' G hF' X where
  τ₁ := (G.rightDerived 1).map ((α.rightDerived 0).app X)
  τ₂ := ((whiskerRight α G).rightDerived 1).app X
  τ₃ := (G.rightDerived 0).map ((α.rightDerived 1).app X)
  comm₁₂ := nativeGrothendieckOrdinaryFiveTermFirst_first_coefficient_naturality G hF hF' α X
  comm₂₃ := nativeGrothendieckOrdinaryFiveTermDegreeOne_first_coefficient_naturality G hF hF' α X

/-- **Ordinary kernel-row first-functor map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Let \(d_F\) be the original
signed transgression and \(\mathsf
K_F=(R^1(GF)(X)\xrightarrow{A_F}R^0G(R^1F(X))\xrightarrow{d_F}R^2G(R^0F(X)))\).

\(\mathsf K_F\to\mathsf K_{F'},\qquad(R^1(\alpha G)_X,\ R^0G(R^1\alpha_X),\
R^2G(R^0\alpha_X)).\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

The signed original transgression has type \(d_F:R^0G(R^1F(X))\to R^2G(R^0F(X))\); \(d_{F'}\)
has the corresponding type with \(F'\) in place of \(F\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermKernelRowFirstCoefficientMap (α : F ⟶ F') (X : C) :
    nativeGrothendieckOrdinaryFiveTermKernelRow F G hF X ⟶
      nativeGrothendieckOrdinaryFiveTermKernelRow F' G hF' X where
  τ₁ := ((whiskerRight α G).rightDerived 1).app X
  τ₂ := (G.rightDerived 0).map ((α.rightDerived 1).app X)
  τ₃ := (G.rightDerived 2).map ((α.rightDerived 0).app X)
  comm₁₂ := nativeGrothendieckOrdinaryFiveTermDegreeOne_first_coefficient_naturality G hF hF' α X
  comm₂₃ := nativeGrothendieckFiveTermTransgression_first_coefficient_naturality G α X

/-- **Ordinary cokernel-row first-functor map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined. Assume \(G\) preserves finite limits. For every injective \(J\in C\) and
\(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and \(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\),
and \(\alpha G:GF\to GF'\) is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\) be the computed ordinary comparison. Define
\(L_F=l_F\gg(\Theta_F^1)^{-1}\), \(A_F=\Theta_F^1\gg a_F\), and \(B_F=b_F\gg(\Theta_F^2)^{-1}\),
where \(l_F,a_F,b_F\) are the original iterated five-term edges. Let \(\mathsf
C_F=(R^0G(R^1F(X))\xrightarrow{d_F}R^2G(R^0F(X))\xrightarrow{B_F}R^2(GF)(X))\), with the same
signed transgression \(d_F\).

\(\mathsf C_F\to\mathsf C_{F'},\qquad(R^0G(R^1\alpha_X),\ R^2G(R^0\alpha_X),\ R^2(\alpha
G)_X).\)

The original iterated edges have types \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\),
\(a_F:H^1(R^+G(Y_F))\to R^0G(R^1F(X))\), and \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\). The same
definitions with \(F\) replaced by \(F'\) give the target edges.

The signed original transgression has type \(d_F:R^0G(R^1F(X))\to R^2G(R^0F(X))\); \(d_{F'}\)
has the corresponding type with \(F'\) in place of \(F\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermCokernelRowFirstCoefficientMap (α : F ⟶ F') (X : C) :
    nativeGrothendieckOrdinaryFiveTermCokernelRow F G hF X ⟶
      nativeGrothendieckOrdinaryFiveTermCokernelRow F' G hF' X where
  τ₁ := (G.rightDerived 0).map ((α.rightDerived 1).app X)
  τ₂ := (G.rightDerived 2).map ((α.rightDerived 0).app X)
  τ₃ := ((whiskerRight α G).rightDerived 2).app X
  comm₁₂ := nativeGrothendieckFiveTermTransgression_first_coefficient_naturality G α X
  comm₂₃ := nativeGrothendieckOrdinaryFiveTermDegreeTwo_first_coefficient_naturality G hF hF' α X

end CategoryTheory.Functor
