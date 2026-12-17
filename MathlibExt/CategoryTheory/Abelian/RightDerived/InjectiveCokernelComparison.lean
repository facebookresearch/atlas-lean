/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCokernelCriterion

/-!
# The earned original injective-cokernel chart for the first derived object

Let $F:C\to D$ be additive and left exact between abelian categories with
native resolutions and derived categories. For an actual short exact
$0\to X\to I\xrightarrow{p}Y\to0$ with injective $I$, the original
normalized connecting map $\delta_F:F(Y)\to R^1F(X)$ is epic. Exactness
therefore gives a canonical isomorphism
$\operatorname{coker}(F(p))\cong R^1F(X)$.

Its hom is the native cokernel descent of the original connecting map. The
isomorphism is earned from native exactness and injectivity, rather than
supplied as a model premise. Its projection characteristic uniquely determines
it and identifies tests for zero morphisms, equality and zero objects.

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
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual injective-middle connecting map is epic.** For a short exact
$S$ with injective $S_2$, the original map $\delta_F:F(S_3)\to R^1F(S_1)$
is epic because the next native derived target $R^1F(S_2)$ is zero.

Source: derived here. -/
lemma nativeRightDerivedZeroConnecting_epi_of_injectiveMiddle
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    Epi (F.nativeRightDerivedZeroConnecting S hS) := by
  have hz : IsZero ((F.rightDerived 1).obj S.X₂) :=
    F.isZero_rightDerived_obj_injective_succ 0 S.X₂
  let T := F.nativeRightDerivedZeroConnectingLeftShortComplex S hS
  have hT : T.Exact := F.nativeRightDerivedZeroConnecting_left_exact S hS
  have hg : T.g = 0 := hz.eq_of_tgt _ _
  exact (T.exact_iff_epi hg).1 hT

/-- **The original connecting map descends to its actual cokernel.**
$\kappa_F:\operatorname{coker}(F(S.g))\to R^1F(S_1)$ is the native
descent of $\delta_F$ along the original cokernel projection.

Source: derived here. -/
def nativeInjectiveCokernelComparison (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel (F.map S.g) ⟶ (F.rightDerived 1).obj S.X₁ :=
  cokernel.desc _ (F.nativeRightDerivedZeroConnecting S hS)
    (F.nativeRightDerivedZeroConnecting_zero S hS)

/-- **The actual cokernel chart retains the original connecting map.**
$\pi_{F(S.g)};\kappa_F=\delta_F$ for the native original projection.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma nativeInjectiveCokernelComparison_projection
    (S : ShortComplex C) (hS : S.ShortExact) :
    cokernel.π (F.map S.g) ≫ F.nativeInjectiveCokernelComparison S hS =
      F.nativeRightDerivedZeroConnecting S hS :=
  cokernel.π_desc _ _ _

/-- **Native exactness makes the original comparison monic.**
The exact original segment $F(S_2)\to F(S_3)\to R^1F(S_1)$ makes
$\kappa_F$ mono, without requiring the middle object to be injective.

Source: derived here. -/
lemma nativeInjectiveCokernelComparison_mono
    (S : ShortComplex C) (hS : S.ShortExact) :
    Mono (F.nativeInjectiveCokernelComparison S hS) :=
  (F.nativeRightDerivedZeroConnecting_exact S hS).mono_cokernelDesc

/-- **Injectivity earns the original cokernel comparison isomorphism.**
When $S_2$ is injective, $\kappa_F$ is mono by exactness and epi by the
original connecting map, hence an isomorphism in the abelian target.

Source: derived here. -/
lemma nativeInjectiveCokernelComparison_isIso
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    IsIso (F.nativeInjectiveCokernelComparison S hS) := by
  letI := F.nativeInjectiveCokernelComparison_mono S hS
  letI := F.nativeRightDerivedZeroConnecting_epi_of_injectiveMiddle S hS
  letI : Epi (F.nativeInjectiveCokernelComparison S hS) := by
    dsimp only [nativeInjectiveCokernelComparison]
    infer_instance
  exact isIso_of_mono_of_epi _

/-- **The first derived object is the original mapped injective cokernel.**
For injective $S_2$, the earned chart is
$\operatorname{coker}(F(S.g))\cong R^1F(S_1)$ with hom $\kappa_F$.

Source: derived here. -/
def nativeInjectiveCokernelIso
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    cokernel (F.map S.g) ≅ (F.rightDerived 1).obj S.X₁ := by
  letI := F.nativeInjectiveCokernelComparison_isIso S hS
  exact asIso (F.nativeInjectiveCokernelComparison S hS)

/-- **The earned chart has the original descent as hom.**
$(\operatorname{nativeInjectiveCokernelIso}F,S).\mathrm{hom}=\kappa_F$.

Source: derived here. -/
@[simp]
lemma nativeInjectiveCokernelIso_hom
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    (F.nativeInjectiveCokernelIso S hS).hom = F.nativeInjectiveCokernelComparison S hS := rfl

/-- **The inverse chart retains the original quotient projection.**
$\delta_F;\kappa_F^{-1}=\pi_{F(S.g)}$ for injective $S_2$.

Source: derived here. -/
@[reassoc]
lemma nativeInjectiveCokernelIso_connecting_inv
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    F.nativeRightDerivedZeroConnecting S hS ≫ (F.nativeInjectiveCokernelIso S hS).inv =
      cokernel.π (F.map S.g) := by
  rw [← F.nativeInjectiveCokernelComparison_projection S hS,
    ← F.nativeInjectiveCokernelIso_hom S hS, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The original projection uniquely determines the chart.**
Any $k:\operatorname{coker}(F(S.g))\to R^1F(S_1)$ satisfying
$\pi;k=\delta_F$ equals the original native descent $\kappa_F$.

Source: derived here. -/
lemma nativeInjectiveCokernelComparison_unique
    (S : ShortComplex C) (hS : S.ShortExact)
    (k : cokernel (F.map S.g) ⟶ (F.rightDerived 1).obj S.X₁)
    (hk : cokernel.π (F.map S.g) ≫ k = F.nativeRightDerivedZeroConnecting S hS) :
    k = F.nativeInjectiveCokernelComparison S hS := by
  apply (cancel_epi (cokernel.π (F.map S.g))).1
  rw [hk, F.nativeInjectiveCokernelComparison_projection S hS]

end CategoryTheory.Functor
