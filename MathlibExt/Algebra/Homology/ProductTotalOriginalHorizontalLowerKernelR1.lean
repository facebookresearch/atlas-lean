/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerImageKernelBonds
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEventuallyEpicImageStabilization

/-!
# Actual horizontal support annihilates the original image-lift kernel obstruction

Let $M$ be the given integer-indexed double complex over opposite $R$-modules,
with its original total and negative-resolution vanishing. Suppose its actual
cells below horizontal index $a$ are zero. Let $E_r$ be the kernel of the original
window homology map onto its leading image, at cutoff $p$ and total degree $n$.
Set $B=N_a^H(n)$, the actual three-degree support cutoff. Every bond between
stages beyond $B$ is an isomorphism of these same native kernels, hence epic.

The actual eventual-epi image-schedule theorem therefore proves
$\operatorname{IsZero}(R^1\!\lim E)$, with the native derived/model
structures kept explicit. No epic-kernel, image-stability or vanishing premise
is supplied for this supported original kernel diagram.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R]
  (M : HomologicalComplex₂ (ModuleCat R)ᵒᵖ (.down ℤ) (.down ℤ))
  [M.HasTotal (.down ℤ)]
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  [HasInjectiveResolutions (OrderDual ℕ ⥤ ModuleCat R)]
  [EnoughInjectives (OrderDual ℕ ⥤ ModuleCat R)]
  [HasDerivedCategory (OrderDual ℕ ⥤ ModuleCat R)] [HasDerivedCategory (ModuleCat R)]

/-- **The original supported image-lift kernel has zero ordinary first derived limit.**
For the same $R,M,a,p,n$ and explicit cell support above, let
$E_r=\ker(H^n(W_r)\twoheadrightarrow I_r)$ be the original image-lift
kernel tower. Its actual bonds are invertible beyond $B=N_a^H(n)$, so the native
ordinary limit functor satisfies
$\operatorname{IsZero}(R^1\!\lim E)$. The native injective-resolution,
enough-injectives and derived-category structures are explicit in this statement.

Source: derived here. -/
lemma productTotalOriginalImageLiftKernel_derivedLimOne_isZero_of_horizontalLowerSupport
    (p : ℕ) (n : ℤ) :
    IsZero (((lim (J := OrderDual ℕ) (C := ModuleCat R)).rightDerived 1).obj
      (productTotalWindowImageLiftKernelFunctor M hneg p n)) := by
  let B := originalHorizontalLowerHomologyCutoff a n
  apply nativeSequentialDerivedLimOne_isZero_of_eventually_epi_bonds
    (productTotalWindowImageLiftKernelFunctor M hneg p n) B
  intro t s ht hts
  have hc_t : originalHorizontalLowerHomologyCutoff a n ≤ p + t + 1 := by
    dsimp only [B] at ht
    omega
  have hc_s : originalHorizontalLowerHomologyCutoff a n ≤ p + s + 1 := by
    dsimp only [B] at ht
    omega
  letI : IsIso ((productTotalWindowImageLiftKernelFunctor M hneg p n).map
      (homOfLE hts : (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ))) :=
    productTotalOriginalWindowImageLiftKernelBond_isIso_of_horizontalLowerSupport
      M hneg a hbelow p n (homOfLE hts) hc_s hc_t
  infer_instance

end HomologicalComplex₂
