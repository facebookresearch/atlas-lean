/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourProjectiveSelfExtension
public import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionYonedaPowerNaturality

/-!
**Original scalar morphisms of the projective residue self-extension.**

Let $R=\mathbb Z/4$ and $k=\mathbb Z/2$. For every original $a\in R$,
multiplication by $a$ on the free middle term and by its residue on the two
kernel/quotient terms gives a native morphism of $0\to k\to R\to k\to0$.
Its original endpoint equality earns Yoneda intertwining in every degree.

Scalar two has nonzero middle map and zero endpoint maps. Scalar three has
nonidentity middle map and identity endpoint maps. The original positive
Yoneda powers respectively vanish or are fixed by their genuine endpoint actions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourPositiveYoneda

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra

/-- **Every original free scalar defines a native self-extension morphism.**

For $a\in R$, the actual middle map is the original $\operatorname{scale}(a)$
and both endpoint maps are $\operatorname{coeff}(\overline a)$.
The original injection and quotient maps satisfy both native commutative squares.

Source: derived here.
-/
def selfExtensionMap (a : R) : residueSelfExtension ⟶ residueSelfExtension where
  τ₁ := coefficient (reduction a)
  τ₂ := scale a
  τ₃ := coefficient (reduction a)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change injection (coefficient (reduction a) x) = scale a (injection x)
    exact (show ∀ a : R, ∀ x : k,
      injection (coefficient (reduction a) x) = scale a (injection x) from by decide) a x
  comm₂₃ := (scale_quotient a).symm

/-- **The original middle coefficient is retained.**

For $R=\mathbb Z/4$, $k=\mathbb Z/2$ and the original self-extension
$S=(0\to k\to R\to k\to0)$, let $\Phi(a):S\to S$ be the constructed
native scalar morphism. Its middle component is
$\Phi(a)_2=\operatorname{scale}(a):R\to R$, with $r\mapsto ar$.

Source: derived here.
-/
theorem selfExtensionMap_middle (a : R) : (selfExtensionMap a).τ₂ = scale a := rfl

/-- **Both original endpoint maps agree.**

The two native endpoint components are the same original residue
coefficient map $\operatorname{coeff}(\overline a)$.

Source: derived here.
-/
theorem selfExtensionMap_endpoints (a : R) : (selfExtensionMap a).τ₁ = (selfExtensionMap a).τ₃ :=
  rfl

/-- **The actual self-extension morphism intertwines every original Yoneda power.**

For every $a\in R$ and natural degree $n$, postcomposition of
$\sigma^n$ by $\overline a$ equals source pullback by the same original
endpoint coefficient. The equality is earned from the native model morphism.

Source: derived here.
-/
theorem selfPower_scalar_intertwines (a : R) (n : ℕ) :
    (selfPower n).comp (Ext.mk₀ (coefficient (reduction a))) (add_zero n) =
      (Ext.mk₀ (coefficient (reduction a))).comp (selfPower n) (zero_add n) := by
  simpa only [selfPower, selfClass, selfExtensionMap] using
    Ext.selfExtensionYonedaPower_intertwines residueSelfExtension_shortExact
      residueSelfExtension_shortExact (selfExtensionMap a) (selfExtensionMap_endpoints a) n

/-- **Scalar two has zero original endpoint maps.**

For $R=\mathbb Z/4$, $k=\mathbb Z/2$ and the original self-extension
$S=(0\to k\to R\to k\to0)$, the constructed native morphism $\Phi(2)$
has $\Phi(2)_1=\Phi(2)_3=0:k\to k$, since the original residue of two
is zero.

Source: derived here.
-/
theorem selfExtensionMap_two_endpoints_zero :
    (selfExtensionMap 2).τ₁ = 0 ∧ (selfExtensionMap 2).τ₃ = 0 := by
  simp only [selfExtensionMap, reduction_two, coefficient_zero, and_self]

/-- **The original middle scalar two is nonzero.**

The middle component of the scalar-two self-extension morphism sends
the original free unit to the nonzero residue two in $R$.

Source: derived here.
-/
theorem selfExtensionMap_two_middle_nonzero : (selfExtensionMap 2).τ₂ ≠ 0 := by
  change scale (2 : R) ≠ 0
  intro h
  have h2 : (2 : R) = 0 := by
    simpa only [scale_apply, mul_one, ModuleCat.zero_apply] using
      ConcreteCategory.congr_hom h (1 : R)
  exact (by decide : (2 : R) ≠ 0) h2

/-- **The original scalar three reduces to the residue unit.**

The original reduction $R\to k$ sends three to one.

Source: derived here.
-/
theorem reduction_three : reduction (3 : R) = (1 : k) := by decide

/-- **Scalar three has identity original endpoint maps.**

For $R=\mathbb Z/4$, $k=\mathbb Z/2$ and the original self-extension
$S=(0\to k\to R\to k\to0)$, the constructed native morphism $\Phi(3)$
has $\Phi(3)_1=\Phi(3)_3=1_k:k\to k$, since the original residue of
three is one.

Source: derived here.
-/
theorem selfExtensionMap_three_endpoints_identity :
    (selfExtensionMap 3).τ₁ = 𝟙 residue ∧ (selfExtensionMap 3).τ₃ = 𝟙 residue := by
  simp only [selfExtensionMap, reduction_three, coefficient_one, and_self]

/-- **The original middle scalar three remains nonidentity.**

The native free-term map is the actual nonidentity $\operatorname{scale}(3)$,
although its two original endpoint coefficients are identities.

Source: derived here.
-/
theorem selfExtensionMap_three_middle_nonidentity : (selfExtensionMap 3).τ₂ ≠ 𝟙 regular :=
  scale_three_ne_id

/-- **The original scalar-two target map kills every positive Yoneda power.**

For $n\ge0$, postcomposition of $\sigma^{n+1}$ by the original
residue coefficient of two is zero.

Source: derived here.
-/
theorem selfPower_two_target_zero (n : ℕ) :
    (selfPower (n + 1)).comp (Ext.mk₀ (coefficient (reduction 2))) (add_zero (n + 1)) = 0 := by
  simp only [reduction_two, coefficient_zero, Ext.mk₀_zero, Ext.comp_zero]

/-- **The original scalar-three source map fixes every positive Yoneda power.**

For $n\ge0$, source pullback of $\sigma^{n+1}$ by the original
residue coefficient of three is the original class.

Source: derived here.
-/
theorem selfPower_three_source_identity (n : ℕ) :
    (Ext.mk₀ (coefficient (reduction 3))).comp (selfPower (n + 1)) (zero_add (n + 1)) =
      selfPower (n + 1) := by
  simp only [reduction_three, coefficient_one, Ext.mk₀_id_comp]

end MathlibExtTest.ZModFourPositiveYoneda
