/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialShortExactNativeLimitEpi
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCriterion
public import MathlibExt.CategoryTheory.Limits.Shapes.NativeLimitAdditive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual epic bonding maps kill the ordinary first right-derived limit

For an $R$-module tower $X$, assume every original bonding map $X_{r+1}\to X_r$
is epic. Use the native injective presentation of $X$ in the diagram category
and its original cokernel short exact sequence. The actual kernel-bonding
criterion makes the native limit of that cokernel map epic; the canonical
ordinary right-derived connecting map is therefore zero. Its next target is the
first derived limit of an injective diagram and hence is zero, so exactness also
makes that connecting map epic. Its target $R^1\!\varprojlim X$ is a zero object.

The injective object and embedding are Mathlib's existing native construction.
No new resolution factory, Roos model, vanishing premise or comparison isomorphism
is supplied. Whether an actual given-CE image-lift kernel has epic bonding maps
is a separate hypothesis to establish in an application.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {R : Type*} [Ring R]
  [HasInjectiveResolutions (OrderDual ℕ ⥤ ModuleCat R)]
  [EnoughInjectives (OrderDual ℕ ⥤ ModuleCat R)]
  [HasDerivedCategory (OrderDual ℕ ⥤ ModuleCat R)] [HasDerivedCategory (ModuleCat R)]

local notation "L" => lim (J := OrderDual ℕ) (C := ModuleCat R)

local instance nativeSequentialLimit_additive : L.Additive := nativeLimitFunctor_additive

/-- **Epic kernel bonds and an actual injective middle term give zero $R^1$ limit.**
Let $R$ be a ring and $S=(0\to X\to I\to Y\to0)$ an actual short exact module
tower on $\mathbb N^{\mathrm{op}}$. If $I$ is injective in the diagram category
and every original $X_{r+1}\to X_r$ is epic, then
$\operatorname{IsZero}((R^1\!\varprojlim)(X))$. The original canonical connecting
map is both zero and epic by native limit lifting and right-derived exactness.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_of_injectiveMiddle_epi_kernel
    (S : ShortComplex (OrderDual ℕ ⥤ ModuleCat R)) (hS : S.ShortExact)
    [Injective S.X₂]
    (hkernel : ∀ r, Epi (S.X₁.map (originalSequentialBondArrow r))) :
    IsZero ((L.rightDerived 1).obj S.X₁) := by
  exact (L.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS).2
    (nativeSequentialLimitMap_epi_of_epi_kernel_bonds S hS hkernel)

/-- **Actual epimorphic module towers are acyclic for ordinary $R^1$ limit.**
For a module tower $X$ on $\mathbb N^{\mathrm{op}}$, assume its actual maps
$X_{r+1}\to X_r$ are epic. Applying the preceding argument to the existing native
injective embedding $X\to\operatorname{Injective.under}(X)$ gives
$\operatorname{IsZero}((R^1\!\varprojlim)(X))$.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_of_epi_bonds
    (X : OrderDual ℕ ⥤ ModuleCat R)
    (hX : ∀ r, Epi (X.map (originalSequentialBondArrow r))) :
    IsZero ((L.rightDerived 1).obj X) := by
  let f := Injective.ι X
  let S := ShortComplex.cokernelSequence f
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := inferInstance
      epi_g := inferInstance }
  haveI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under X))
  exact nativeSequentialDerivedLimOne_isZero_of_injectiveMiddle_epi_kernel S hS hX

end CategoryTheory.Limits
