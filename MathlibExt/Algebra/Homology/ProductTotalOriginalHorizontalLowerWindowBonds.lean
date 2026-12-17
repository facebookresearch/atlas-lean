/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerSupport

/-!
# Actual horizontal support stabilizes mapped original window bonds

Let $M$ be the given integer-indexed double complex over $C^{\mathrm{op}}$,
with its original total and no cells in negative resolution degree. Assume
its actual horizontal cells vanish below $a$. For an original total degree
$n$, the three-degree cutoff $N_a^H(n)$ is the maximum of the actual incoming,
central and outgoing coordinate cutoffs. Beyond that cutoff, every original
tail-to-window projection is an isomorphism on degree-$n$ homology after a
zero-preserving functor $F:C\to D$.

The actual projection square therefore makes every bond between two such
windows an isomorphism on the same mapped homology. This uses the original
window restriction maps and the same total; no new complex is selected.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Every sufficiently deep original mapped window bond is an isomorphism.**
For the actual double complex $M$ and the functor $F$ above, let $p$ be the
original tail cutoff, $n$ the total degree, and $f:r\to s$ an arrow of
$\mathbb N^{\mathrm{op}}$. Write $W_r$ for the original window at depth
$r$ and $q_r:T^p\to W_r$ for its original projection. If
$N_a^H(n)\le p+r+1$ and $N_a^H(n)\le p+s+1$, then
$\operatorname{IsIso}(H^n(F(W(f))))$. Both $H^n(F(q_r))$ and $H^n(F(q_s))$
are earned from the actual cell lower bound, and their original projection
square identifies the bond as their composite with an inverse.

Source: derived here. -/
lemma productTotalOriginalWindow_mappedBondHomology_isIso_of_horizontalLowerSupport
    (p : ℕ) (n : ℤ) {r s : OrderDual ℕ} (f : r ⟶ s)
    (hr : originalHorizontalLowerHomologyCutoff a n ≤ p + (r : ℕ) + 1)
    (hs : originalHorizontalLowerHomologyCutoff a n ≤ p + (s : ℕ) + 1) :
    IsIso (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map
      ((productTotalWindowComplexFunctor M hneg p).map f)) n) := by
  let HF := F.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) n
  let qr := productTotalTailWindowProjection M hneg p r
  let qs := productTotalTailWindowProjection M hneg p s
  let w := (productTotalWindowComplexFunctor M hneg p).map f
  letI : IsIso (HF.map qr) :=
    productTotalOriginalWindow_mappedHomology_isIso_of_horizontalLowerSupport
      M a hneg hbelow p (r : ℕ) n hr F
  letI : IsIso (HF.map qs) :=
    productTotalOriginalWindow_mappedHomology_isIso_of_horizontalLowerSupport
      M a hneg hbelow p (s : ℕ) n hs F
  have h : HF.map qr ≫ HF.map w = HF.map qs := by
    rw [← HF.map_comp]
    exact congrArg HF.map (productTotalTailWindowProjection_naturality M hneg p f)
  have hw : HF.map w = inv (HF.map qr) ≫ HF.map qs := by
    rw [← h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  change IsIso (HF.map w)
  rw [hw]
  infer_instance

end HomologicalComplex₂
