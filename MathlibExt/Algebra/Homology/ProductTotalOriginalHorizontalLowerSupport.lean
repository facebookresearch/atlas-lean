/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalWindowDegreewiseHomologySupport
public import MathlibExt.Algebra.Homology.ProductTotalTailWindowHomologyComparison
import Mathlib.Tactic

/-!
# An actual horizontal lower bound gives degreewise original window cutoffs

Let $M$ be the given integer-indexed double complex over $C^{\mathrm{op}}$, with
its native total and negative-resolution vanishing. Suppose its actual cells
vanish whenever the original horizontal index is below $a$. In original total
degree $n$, product coordinate $i$ is the original cell $(n-i,i)$, so it vanishes
for $i\ge\max(0,n-a+1)$. This is a degree-dependent cutoff, with no global
resolution-width hypothesis or cohomological-dimension inference.

Take the maximum of the cutoffs in the three original degrees surrounding $n$.
Every original finite window beyond that upper cutoff has the same degree-$n$
homology as the original tail, after any zero-preserving coefficient functor.
The actual given-cell lower bound is an explicit hypothesis; it is not inferred
for an arbitrary Cartan--Eilenberg model.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace HomologicalComplex₂

/-- **The original horizontal-support term cutoff.** For an integer horizontal
lower bound $a$ and original total degree $n\in\mathbb Z$, define
$N_a(n)=(n-a+1)_+\in\mathbb N$, where $t_+$ is the nonnegative part of the integer
$t$, converted to a natural number. Thus $N_a(n)=\max(0,n-a+1)$.

Source: derived here. -/
def originalHorizontalLowerTermCutoff (a n : ℤ) : ℕ := (n - a + 1).toNat

/-- **The original three-degree homology cutoff.** For integers $a,n$, put
$N_a(t)=(t-a+1)_+$ as a natural number. Let $c=\mathrm{up}(\mathbb Z)$,
$n_-=c.\mathrm{prev}(n)$ and $n_+=c.\mathrm{next}(n)$ be the actual incoming and
outgoing indices. Define
$N_a^H(n)=\max(N_a(n_-),\max(N_a(n),N_a(n_+)))$.

Source: derived here. -/
def originalHorizontalLowerHomologyCutoff (a n : ℤ) : ℕ :=
  max (originalHorizontalLowerTermCutoff a ((ComplexShape.up ℤ).prev n))
    (max (originalHorizontalLowerTermCutoff a n)
      (originalHorizontalLowerTermCutoff a ((ComplexShape.up ℤ).next n)))

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (a : ℤ)

/-- **Actual horizontal lower support kills the original product coordinates.**
Let $M$ be the given integer double complex over the opposite of the abelian
category $C$, and write $M^{j,q}=(M.X\,j).X\,q$. For integers $a,n$, assume
$\forall j<a,\ \forall q\in\mathbb Z,\ \operatorname{IsZero}(M^{j,q})$.
The original product factor is $X_{n,i}=(M^{n-i,i})^{\mathrm{unop}}$, and its cutoff
is $N_a(n)=(n-a+1)_+$. For every $i\in\mathbb N$,
$N_a(n)\le i\ \Longrightarrow\ \operatorname{IsZero}(X_{n,i})$.

Source: derived here. -/
lemma productTotalNatFamily_isZero_of_horizontalLowerSupport
    (n : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
    (i : ℕ) (hi : originalHorizontalLowerTermCutoff a n ≤ i) :
    IsZero (productTotalNatFamily M n i) := by
  have hj : n - (i : ℤ) < a := by
    dsimp only [originalHorizontalLowerTermCutoff] at hi
    omega
  exact (hbelow (n - (i : ℤ)) (i : ℤ) hj).unop

variable (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "A" => productTotalNatEarlier M
local notation "hrow" => productTotalNatDifferential_rows M hneg

/-- **Actual horizontal support identifies mapped original window homology.**
Let $M$ be the given integer double complex over $C^{\mathrm{op}}$, with its native
total and zero cells in negative resolution degree; $C$ and $D$ are abelian.
Write $M^{j,q}=(M.X\,j).X\,q$, and assume
$\forall j<a,\ \forall q,\ \operatorname{IsZero}(M^{j,q})$ for the actual integer
horizontal bound $a$. For degree $n$, put $N_a(t)=(t-a+1)_+$ and
$N_a^H(n)=\max(N_a(c.\mathrm{prev}(n)),\max(N_a(n),N_a(c.\mathrm{next}(n))))$,
where $c=\mathrm{up}(\mathbb Z)$. Let $p,r\in\mathbb N$ be the original tail cutoff
and window depth, $q_r:T^p\to W_r$ their original cochain projection, and
$F:C\to D$ a zero-preserving functor applied degreewise. Then
$N_a^H(n)\le p+r+1\ \Longrightarrow\ \operatorname{IsIso}(H^n(F(q_r)))$.
No exactness of $F$ or global resolution-width bound is required.

Source: derived here. -/
lemma productTotalOriginalWindow_mappedHomology_isIso_of_horizontalLowerSupport
    (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
    (p r : ℕ) (n : ℤ)
    (hcover : originalHorizontalLowerHomologyCutoff a n ≤ p + r + 1)
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    IsIso (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
      (productTotalTailWindowProjection M hneg p (r : OrderDual ℕ))) n) := by
  letI : ∀ j, HasProduct (X j) := fun j => productTotalNatHasProduct M hneg j
  let i0 := originalHorizontalLowerTermCutoff a ((ComplexShape.up ℤ).prev n)
  let i1 := originalHorizontalLowerTermCutoff a n
  let i2 := originalHorizontalLowerTermCutoff a ((ComplexShape.up ℤ).next n)
  change IsIso (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
    (countableProductBandProjection K X χ b A hrow p (p + r + 1))) n)
  apply originalMappedBandProjection_homologyMap_isIso_of_support
    K X χ b A hrow p (p + r + 1) n F
  · intro i hi
    exact productTotalNatFamily_isZero_of_horizontalLowerSupport M a
      ((ComplexShape.up ℤ).prev n) hbelow i
      (le_trans (le_max_left i0 (max i1 i2)) (le_trans hcover hi))
  · intro i hi
    exact productTotalNatFamily_isZero_of_horizontalLowerSupport M a n hbelow i
      (le_trans (le_trans (le_max_left i1 i2) (le_max_right i0 (max i1 i2)))
        (le_trans hcover hi))
  · intro i hi
    exact productTotalNatFamily_isZero_of_horizontalLowerSupport M a
      ((ComplexShape.up ℤ).next n) hbelow i
      (le_trans (le_trans (le_max_right i1 i2) (le_max_right i0 (max i1 i2)))
        (le_trans hcover hi))

end HomologicalComplex₂
