/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalBoundedExistence

/-!
# Original product totals with finite resolution-axis width

Let $M$ be an integer double complex in $C^{\mathrm{op}}$, with zero cells for
$q<0$ and for $q\ge N$. The input coordinate $p$ remains arbitrary. Every original
total diagonal is supported on the same finite set of resolution indices,
so its actual total exists without a bound on $p$ or exact countable products.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (N : ℕ) (htop : ∀ p q : ℤ, (N : ℤ) ≤ q → IsZero ((M.X p).X q))

/-- **Actual finite support on every original total diagonal.** For each
integer total degree $n$, every cell outside the original indices $(n-r,r)$,
$0\le r<N$, is zero by the two resolution-coordinate support conditions.
The input coordinate has no bound.

Source: derived here. -/
include hneg htop in
lemma finiteResolutionDiagonal_isZero_outside (n : ℤ) (pq : originalIntegerDiagonal n)
    (hpq : ∀ r : Fin N, boundedOriginalDiagonalEmbedding n N r ≠ pq) :
    IsZero ((M.X pq.val.1).X pq.val.2) := by
  by_cases hq : pq.val.2 < 0
  · exact hneg _ _ hq
  have hq0 : 0 ≤ pq.val.2 := le_of_not_gt hq
  have hqnat : (pq.val.2.toNat : ℤ) = pq.val.2 := Int.toNat_of_nonneg hq0
  by_cases hr : pq.val.2.toNat < N
  · let r : Fin N := ⟨pq.val.2.toNat, hr⟩
    have h : boundedOriginalDiagonalEmbedding n N r = pq := by
      apply Subtype.ext
      apply Prod.ext
      · dsimp [boundedOriginalDiagonalEmbedding, r]
        have heq := pq.property
        omega
      · exact hqnat
    exact False.elim (hpq r h)
  · exact htop _ _ (by omega)

/-- **The same original total exists.** Finite support supplies each original
coproduct diagonal of $M$, using only the abelian-category finite coproducts.
This does not replace the original total by a separately chosen model.

Source: derived here. -/
include hneg htop in
def productTotalHasTotal_of_finite_resolution_width : M.HasTotal (.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
  intro n
  exact hasCoproductOfFiniteSupport
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
    N (boundedOriginalDiagonalEmbedding n N) (boundedOriginalDiagonalEmbedding_injective n N)
    (finiteResolutionDiagonal_isZero_outside M hneg N htop n)

/-- **Zero cells above every larger finite cut.** A cut $L\ge N$ also captures
all possible nonzero resolution coordinates, uniformly in total degree.

Source: derived here. -/
include htop in
lemma finiteResolutionWidth_isZero_above_cut (L : ℕ) (hL : N ≤ L)
    (p q : ℤ) (hq : (L : ℤ) ≤ q) : IsZero ((M.X p).X q) :=
  htop p q (by omega)

end HomologicalComplex₂
