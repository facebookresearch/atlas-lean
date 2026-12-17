/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerSupport
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConeEventualIsomorphisms

/-!
# Original tail homology is the native limit of supported original window homology

Let $M$ be the original integer double complex with its original total and
negative-resolution vanishing. Its actual cells below horizontal index $a$
are zero. At total degree $n$, the native tail-to-window homology maps are
invertible once the actual three-degree cutoff is covered.

The original homology cone therefore has eventually invertible structure maps.
Its native limit property identifies the same original tail homology with the
limit of the actual original window homology diagram.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))

/-- **The actual supported original tail-to-window homology comparison is invertible.**

Let C be abelian and M the given integer double complex in C^op with its native total. Write
M^{j,q}=(M.X j).X q. Assume these cells are zero for q<0 and for j<a, with a in Z. Let p in N be
the tail cutoff and n in Z the total degree, and assume the original window-homology diagram has
a native limit. The cutoff N_a^H(n) is the maximum of the actual incoming, central and outgoing
coordinate cutoffs.

For the same $M,a,p,n$, let $T^p$ be the original tail and $W_r^p$ the original
windows. If their actual homology diagram has a native limit, the canonical
map $H^n(T^p)\to\lim_r H^n(W_r^p)$ is an isomorphism. The exact original
cone is limiting because its projection maps are earned isomorphisms for all
$r\ge N_a^H(n)$.

Source: derived here. -/
lemma productTotalOriginalTailWindowHomologyComparison_isIso_of_horizontalLowerSupport
    (p : ℕ) (n : ℤ) [HasLimit (productTotalWindowHomologyFunctor M hneg p n)] :
    IsIso (productTotalTailWindowHomologyComparison M hneg p n) := by
  let B := originalHorizontalLowerHomologyCutoff a n
  change IsIso (limit.lift (productTotalWindowHomologyFunctor M hneg p n)
    (productTotalTailWindowHomologyCone M hneg p n))
  apply originalSequentialCone_limitLift_isIso_of_eventually_isIso
    (productTotalTailWindowHomologyCone M hneg p n) B
  intro r hr
  have hc : originalHorizontalLowerHomologyCutoff a n ≤ p + r + 1 := by
    dsimp only [B] at hr
    omega
  change IsIso (homologyMap (productTotalTailWindowProjection M hneg p (r : OrderDual ℕ)) n)
  simpa using productTotalOriginalWindow_mappedHomology_isIso_of_horizontalLowerSupport
    M a hneg hbelow p r n hc (𝟭 C)

end HomologicalComplex₂
