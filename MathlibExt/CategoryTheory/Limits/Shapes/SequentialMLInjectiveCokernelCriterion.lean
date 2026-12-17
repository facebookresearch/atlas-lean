/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCriterion
public import MathlibExt.CategoryTheory.Limits.Shapes.NativeLimitAdditive
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteKernelNativeLimitEpi
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Actual finite-image schedules kill ordinary first right-derived limit

The shared injective-cokernel criterion applies to the ordinary native limit
functor, with its honest diagram-resolution and derived-category structures.
For an actual mono $i:X\to I$ into an injective diagram, it says
$R^1\!\lim X=0$ exactly when the native map on its original cokernel projection
is epic. An actual finite-image stabilization schedule for $X$ supplies that
epimorphism from the native short exact diagram lifting theorem.

For an arbitrary $X$ with that schedule, use the existing native embedding
$X\to\operatorname{Injective.under}(X)$, not a new resolution factory. This
proves ordinary first-derived acyclicity without an epic-bonding, limit-epi or
vanishing premise. The schedule is still a property of the actual given diagram;
it is not inferred for an arbitrary CE image-lift kernel.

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
local instance ordinarySequentialLimit_additive : L.Additive := nativeLimitFunctor_additive

/-- **An actual injective embedding detects ordinary $R^1$ limit.** Let $R$ be a
ring and $i:X\to I$ a mono of native module diagrams on $\mathbb N^{\mathrm{op}}$
with $I$ injective. If $\pi_i:I\to\operatorname{coker}(i)$ is its original native
projection, then
$\operatorname{IsZero}(R^1\!\lim X)\ \Longleftrightarrow\
 \operatorname{Epi}(\operatorname{limMap}(\pi_i))$.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_iff_epi_injectiveCokernel
    {X I : OrderDual ℕ ⥤ ModuleCat R} (i : X ⟶ I) [Mono i] [Injective I] :
    IsZero ((L.rightDerived 1).obj X) ↔ Epi (limMap (cokernel.π i)) :=
  L.nativeRightDerivedOne_isZero_iff_epi_map_cokernel i

/-- **A literal finite-image schedule gives ordinary first-derived acyclicity.**
For a native $R$-module tower $X$, give $N(r)\ge r$ such that the actual ranges
of $X_s\to X_r$ agree with that of $X_{N(r)}\to X_r$ for every $s\ge N(r)$.
Then $\operatorname{IsZero}(R^1\!\lim X)$. The native injective embedding and
its actual cokernel limit map satisfy the shared criterion by finite kernel-image
lifting, with no supplied limit epimorphism or vanishing condition.

Source: derived here. -/
lemma nativeSequentialDerivedLimOne_isZero_of_finiteImageStabilization
    (X : OrderDual ℕ ⥤ ModuleCat R) (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hX : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      LinearMap.range (X.map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom =
      LinearMap.range (X.map (homOfLE (hN r) :
        (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ))).hom) :
    IsZero ((L.rightDerived 1).obj X) := by
  let i := Injective.ι X
  let S := ShortComplex.cokernelSequence i
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstance
      epi_g := inferInstance }
  have hepi : Epi (limMap (cokernel.π i)) :=
    nativeSequentialLimitMap_epi_of_finiteKernelImageStabilization S hS N hN hX
  exact (nativeSequentialDerivedLimOne_isZero_iff_epi_injectiveCokernel i).2 hepi

end CategoryTheory.Limits
