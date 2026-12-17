/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveEmbeddingComparison

/-!
# Coefficients commute with changing original injective embeddings

Let $\alpha:F\to G$ be an arbitrary coefficient transformation. On an
actual mono $i:X\to I$, the original mapped cokernel projection defines
the coefficient map $Q_i(\alpha)$. For two actual injective embeddings of
the same object, the earned comparison maps satisfy
$\operatorname{change}_F(i,j);Q_j(\alpha)
=Q_i(\alpha);\operatorname{change}_G(i,j)$.

The square follows from the actual coefficient chart and original object
map square. It does not require a natural choice of injective extensions.
The extension-dependent maps are already independent after passing to the
original mapped cokernels.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- **The original injective projection gives its coefficient quotient map.**
$Q_i(\alpha):\operatorname{coker}F(\pi_i)\to\operatorname{coker}G(\pi_i)$
is induced by the actual coefficient square on $\pi_i$.

Source: derived here. -/
def nativeInjectiveEmbeddingCoefficient (α : F ⟶ G) {X I : C} (i : X ⟶ I) :
    cokernel (F.map (cokernel.π i)) ⟶ cokernel (G.map (cokernel.π i)) :=
  nativeInjectiveCokernelCoefficient α (ShortComplex.cokernelSequence i)

/-- **The embedding coefficient preserves the actual first-derived chart.**
For mono $i$ and injective $I$, $Q_i(\alpha);\kappa_{G,i}=\kappa_{F,i};R^1\alpha_X$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveEmbeddingCoefficient_chart (α : F ⟶ G) {X I : C}
    (i : X ⟶ I) [Mono i] [Injective I] :
    nativeInjectiveEmbeddingCoefficient α i ≫ (G.nativeInjectiveEmbeddingIso i).hom =
      (F.nativeInjectiveEmbeddingIso i).hom ≫ (NatTrans.rightDerived α 1).app X :=
  nativeInjectiveCokernelComparison_coefficient α (ShortComplex.cokernelSequence i)
    (monoCokernelSequenceShortExact i)

/-- **The actual embedding coefficient is the original derived coefficient conjugate.**
$Q_i(\alpha)=\kappa_{F,i};R^1\alpha_X;\kappa_{G,i}^{-1}$.

Source: derived here. -/
lemma nativeInjectiveEmbeddingCoefficient_eq (α : F ⟶ G) {X I : C}
    (i : X ⟶ I) [Mono i] [Injective I] :
    nativeInjectiveEmbeddingCoefficient α i = (F.nativeInjectiveEmbeddingIso i).hom ≫
      (NatTrans.rightDerived α 1).app X ≫ (G.nativeInjectiveEmbeddingIso i).inv :=
  nativeInjectiveCokernelCoefficient_eq_rightDerivedOne α
    (ShortComplex.cokernelSequence i) (monoCokernelSequenceShortExact i)

/-- **Actual embedding squares preserve arbitrary coefficients.**
For $i;b=f;j$, $Q_F(f,b);Q_j(\alpha)=Q_i(\alpha);Q_G(f,b)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveEmbeddingMap_coefficient (α : F ⟶ G)
    {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    (f : X ⟶ Y) (b : I ⟶ J) (hb : i ≫ b = f ≫ j) :
    F.nativeInjectiveEmbeddingMap i j f b hb ≫ nativeInjectiveEmbeddingCoefficient α j =
      nativeInjectiveEmbeddingCoefficient α i ≫ G.nativeInjectiveEmbeddingMap i j f b hb :=
  F.nativeInjectiveCokernelMap_coefficient α (injectiveEmbeddingSequenceMap i j f b hb)

/-- **The concrete native extensions preserve the same coefficient square.**
The maps obtained from native factor-through extensions satisfy
$Q_F(f,\operatorname{extend}f);Q_j(\alpha)
=Q_i(\alpha);Q_G(f,\operatorname{extend}f)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveEmbeddingChosenMap_coefficient (α : F ⟶ G)
    {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J) [Mono i] [Injective J]
    (f : X ⟶ Y) :
    F.nativeInjectiveEmbeddingChosenMap i j f ≫ nativeInjectiveEmbeddingCoefficient α j =
      nativeInjectiveEmbeddingCoefficient α i ≫ G.nativeInjectiveEmbeddingChosenMap i j f :=
  nativeInjectiveEmbeddingMap_coefficient α i j f
    (injectiveEmbeddingExtension i j f) (injectiveEmbeddingExtension_comm i j f)

/-- **Changing the original injective embedding is coefficient-natural.**
For mono $i,j$ into injectives over the same $X$,
$\operatorname{change}_F(i,j);Q_j(\alpha)
=Q_i(\alpha);\operatorname{change}_G(i,j)$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveEmbeddingChangeIso_coefficient (α : F ⟶ G)
    {X I J : C} (i : X ⟶ I) (j : X ⟶ J)
    [Mono i] [Mono j] [Injective I] [Injective J] :
    (F.nativeInjectiveEmbeddingChangeIso i j).hom ≫ nativeInjectiveEmbeddingCoefficient α j =
      nativeInjectiveEmbeddingCoefficient α i ≫ (G.nativeInjectiveEmbeddingChangeIso i j).hom := by
  rw [← F.nativeInjectiveEmbeddingChosenMap_id i j,
    ← G.nativeInjectiveEmbeddingChosenMap_id i j]
  exact nativeInjectiveEmbeddingChosenMap_coefficient α i j (𝟙 X)

/-- **Any chosen middle extension computes the same coefficient-natural map.**
For injective $I,J$, changing $b$ while retaining $i;b=f;j$ does not alter
the quotient map or its coefficient square.

Source: derived here. -/
lemma nativeInjectiveEmbeddingMap_coefficient_independent (α : F ⟶ G)
    {X Y I J : C} (i : X ⟶ I) (j : Y ⟶ J)
    [Mono i] [Mono j] [Injective I] [Injective J]
    (f : X ⟶ Y) (b b' : I ⟶ J) (hb : i ≫ b = f ≫ j) (hb' : i ≫ b' = f ≫ j) :
    F.nativeInjectiveEmbeddingMap i j f b hb ≫ nativeInjectiveEmbeddingCoefficient α j =
      nativeInjectiveEmbeddingCoefficient α i ≫ G.nativeInjectiveEmbeddingMap i j f b' hb' := by
  rw [← G.nativeInjectiveEmbeddingMap_independent i j f b b' hb hb']
  exact nativeInjectiveEmbeddingMap_coefficient α i j f b hb

end CategoryTheory.Functor
