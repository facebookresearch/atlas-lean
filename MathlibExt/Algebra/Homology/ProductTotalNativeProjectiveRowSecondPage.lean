/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalNativeSplitRowSecondPage
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveHomologySplitting

/-!
# The native second page from projective horizontal boundaries and homology

Let $P$ be an integer-indexed chain bicomplex in $C^{\mathrm{op}}$ and let
$\Gamma:C\to D$ be additive, where $C$ and $D$ are abelian. For each resolution degree
$r$, set $K_r=P^{\mathrm{flip},r}$. Projectivity of the actual objects
$H_i(K_r)$ and $\ker(K_r.\mathrm{homology}\pi_i)$ earns a splitting of every $K_r$.
The existing normalized splitting and signed-row comparison then compute the
second page of the original mapped product total.

The homology resolution below is a projective resolution of $H^q(A^{\mathrm{op}})$
whose complex is the original nonnegative restriction of the horizontal homology row.
The product total and the negative-resolution vanishing condition are explicit.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v uD vD

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasProjectiveResolutions Cᵒᵖ]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (Γ : C ⥤ D) [Γ.Additive]

local notation "M" => (((Γ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex
  (.down ℤ)).obj P)

variable [M.HasTotal (.down ℤ)]

/-- **Projective original row data compute the actual native page-2 component.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions
in $C^{\mathrm{op}}$, and let $\Gamma:C\to D$ be additive. Let $P$ be the given
integer chain bicomplex in $C^{\mathrm{op}}$ and $A$ the given integer cochain
complex in $C$. Set $K_r=P^{\mathrm{flip},r}$ for every $r\in\mathbb Z$ and assume
all $H_i(K_r)$ and $\ker(K_r.\mathrm{homology}\pi_i)$ are projective for every
$r,i\in\mathbb Z$. Let $R_q$ be the actual projective resolution of
$H^q(A^{\mathrm{op}})$ with complex the native nonnegative restriction of
$P^{\mathrm{flip}}.\mathrm{verticalHomologyComplexOfShapes}(q)$.

Put
$$M=((\Gamma^{\mathrm{op}}.\mathrm{mapHomologicalComplex}(\mathrm{down}\,\mathbb Z))
  .\mathrm{mapHomologicalComplex}(\mathrm{down}\,\mathbb Z)).\mathrm{obj}(P).$$
Assume this original $M$ has its product total and let $h_{\mathrm{neg}}$ be the
actual condition $P_{i,r}=0$ for every $i,r\in\mathbb Z$ with $r<0$.
Let $h_M$ be the mapped zero-cell condition supplied by
$\mathrm{productTotalMappedNegativeResolution\_zero}(P,\Gamma,h_{\mathrm{neg}})$,
and set $S_M=\mathrm{productTotalNativeIntegerSpectralSequence}(M,h_M)$.
Then, for $p\in\mathbb N$ and $q\in\mathbb Z$, the exact native component is
$$(S_M.\mathrm{page}\,2).X((p:\mathbb Z),q)
  \cong (\Gamma.\mathrm{rightDerived}\,p).\mathrm{obj}(A.\mathrm{homology}\,q).$$
The original row splittings are earned from the stated projective homology and
boundary objects by the existing native short exact splittings, then normalized.
The actual resolution and its complex equality are the displayed $R_q$ data.

Source: derived here. -/
def productTotalNativeProjectiveRowSecondPageIso
    (A : CochainComplex C ℤ) (q : ℤ)
    (hH : ∀ r i : ℤ, Projective ((P.flip.X r).homology i))
    (hB : ∀ r i : ℤ, Projective (kernel ((P.flip.X r).homologyπ i)))
    (R : ProjectiveResolution (A.op.homology q))
    (hR : R.complex =
      (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj
        (P.flip.verticalHomologyComplexOfShapes q))
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r)) (p : ℕ) :
    ((productTotalNativeIntegerSpectralSequence M
      (productTotalMappedNegativeResolution_zero P Γ hneg)).page 2).X ((p : ℤ), q) ≅
        (Γ.rightDerived p).obj (A.homology q) := by
  let s : ∀ r : ℤ, Splitting (P.flip.X r) := fun r => by
    letI : ∀ i : ℤ, Projective ((P.flip.X r).homology i) := hH r
    letI : ∀ i : ℤ, Projective (kernel ((P.flip.X r).homologyπ i)) := hB r
    exact (ChainComplex.splittingOfProjectiveHomologyBoundaries (P.flip.X r)).normalize
  exact productTotalNativeSplitRowSecondPageIso P Γ A q s R hR hneg p

end HomologicalComplex₂
