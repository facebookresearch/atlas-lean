/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerWindowBonds

/-!
# Actual supported original windows have stable leading-image and lift-kernel bonds

Let $M$ be the original integer-indexed double complex over $C^{\mathrm{op}}$,
with its original total and negative-resolution vanishing. Its actual cells
below horizontal index $a$ are zero. For original cutoff $p$ and degree $n$,
let $H_r=H^n(W_r)$ and let $u_r:H_r\to H^n(W_0)$ be the original leading map.
Write $I_r=\operatorname{im}(u_r)$ and
$E_r=\ker(H_r\twoheadrightarrow I_r)$ for the original image-lift kernel.

When both window depths cover the actual three-degree cutoff, the homology
bond is an isomorphism. Its square with the unchanged leading target is then
an isomorphism in the native arrow category. The native image and kernel
functors give isomorphisms of the original leading-image and lift-kernel bonds.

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

/-- **The actual leading-image bond between sufficiently deep windows is invertible.**
For the original $M,a,p,n$ above and an actual restriction $f:r\to s$, assume
$N_a^H(n)\le p+r+1$ and $N_a^H(n)\le p+s+1$. For the native original
leading-image tower $I$, its same restriction satisfies
$\operatorname{IsIso}(I(f))$. The underlying homology isomorphism and the
identity on the original leading target form the earned native arrow square.

Source: derived here. -/
lemma productTotalOriginalWindowImageBond_isIso_of_horizontalLowerSupport
    (p : ℕ) (n : ℤ) {r s : OrderDual ℕ} (f : r ⟶ s)
    (hr : originalHorizontalLowerHomologyCutoff a n ≤ p + (r : ℕ) + 1)
    (hs : originalHorizontalLowerHomologyCutoff a n ≤ p + (s : ℕ) + 1) :
    IsIso ((productTotalWindowImageFunctor M hneg p n).map f) := by
  let L := productTotalWindowLeadingArrowFunctor M hneg p n
  letI : IsIso ((productTotalWindowHomologyFunctor M hneg p n).map f) := by
    change IsIso (homologyMap ((productTotalWindowComplexFunctor M hneg p).map f) n)
    simpa using productTotalOriginalWindow_mappedBondHomology_isIso_of_horizontalLowerSupport
      M hneg a hbelow (𝟭 C) p n f hr hs
  letI : IsIso ((L.map f).left) := by
    change IsIso ((productTotalWindowHomologyFunctor M hneg p n).map f)
    infer_instance
  letI : IsIso ((L.map f).right) := by
    change IsIso (𝟙 _)
    infer_instance
  letI : IsIso (L.map f) :=
    Arrow.isIso_of_isIso_left_of_isIso_right (L.map f)
  change IsIso (Abelian.im.map (L.map f))
  infer_instance

/-- **The actual image-lift kernel bond between sufficiently deep windows is invertible.**
With the same original $M,a,p,n,f$ and two cutoff inequalities, write
$E_r=\ker(H^n(W_r)\twoheadrightarrow I_r)$ for the native kernel of the
original image factorization. Then
$\operatorname{IsIso}(E(f))$. The original homology and image bond maps form
an earned isomorphism of image-projection arrows, and the native kernel functor
transports that arrow isomorphism.

Source: derived here. -/
lemma productTotalOriginalWindowImageLiftKernelBond_isIso_of_horizontalLowerSupport
    (p : ℕ) (n : ℤ) {r s : OrderDual ℕ} (f : r ⟶ s)
    (hr : originalHorizontalLowerHomologyCutoff a n ≤ p + (r : ℕ) + 1)
    (hs : originalHorizontalLowerHomologyCutoff a n ≤ p + (s : ℕ) + 1) :
    IsIso ((productTotalWindowImageLiftKernelFunctor M hneg p n).map f) := by
  let L := productTotalWindowImageArrowFunctor M hneg p n
  letI : IsIso ((productTotalWindowHomologyFunctor M hneg p n).map f) := by
    change IsIso (homologyMap ((productTotalWindowComplexFunctor M hneg p).map f) n)
    simpa using productTotalOriginalWindow_mappedBondHomology_isIso_of_horizontalLowerSupport
      M hneg a hbelow (𝟭 C) p n f hr hs
  letI : IsIso ((productTotalWindowImageFunctor M hneg p n).map f) :=
    productTotalOriginalWindowImageBond_isIso_of_horizontalLowerSupport
      M hneg a hbelow p n f hr hs
  letI : IsIso ((L.map f).left) := by
    change IsIso ((productTotalWindowHomologyFunctor M hneg p n).map f)
    infer_instance
  letI : IsIso ((L.map f).right) := by
    change IsIso ((productTotalWindowImageFunctor M hneg p n).map f)
    infer_instance
  letI : IsIso (L.map f) :=
    Arrow.isIso_of_isIso_left_of_isIso_right (L.map f)
  change IsIso (ker.map (L.map f))
  infer_instance

end HomologicalComplex₂
