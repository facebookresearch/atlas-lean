/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalBoundedExistence
public import MathlibExt.Algebra.Homology.TotalCoefficientComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalProductTotalUnit
public import MathlibExt.CategoryTheory.Limits.FiniteSupportedCoproductMap

/-!
# Additive coefficients commute with bounded original product totals

First-degree lower support and nonnegative second degree make every
original total diagonal finite supported. Additivity of $F:C\to D$ earns
preservation of these actual coproduct diagrams in the opposite category.
The canonical coefficient comparison is therefore an isomorphism of
complexes. After unop it identifies $F$ of the original product total with
the original product total of $F^{\mathrm{op}}M$.

Every original diagonal projection and differential sign is retained.
No exactness of $F$ or preservation of unrelated infinite products is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **The original opposite coefficient bicomplex.** Its cells and
maps are the actual images under $F^{\mathrm{op}}$ at the same indices.

Source: derived here.
-/
abbrev mappedOriginalBicomplex (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) :
    HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ) := mapCoefficientBicomplex F.op M

variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

/-- **The original negative support is preserved.** Additivity retains
the zero cells in negative resolution degrees.

Source: derived here.
-/
include hneg in
lemma mappedOriginalBicomplex_negative (p q : ℤ) (hq : q < 0) :
    IsZero (((mappedOriginalBicomplex F M).X p).X q) := F.op.map_isZero (hneg p q hq)

/-- **The original lower first support is preserved.** Additivity
retains the zero cells below the same original bound $b$.

Source: derived here.
-/
include hbelow in
lemma mappedOriginalBicomplex_below (p q : ℤ) (hp : p < bound) :
    IsZero (((mappedOriginalBicomplex F M).X p).X q) := F.op.map_isZero (hbelow p q hp)

/-- **Preservation of an original total diagonal is earned.** The
actual supported index set lies in the displayed finite diagonal image;
additivity therefore preserves its original full coproduct diagram.

Source: derived here.
-/
include hneg hbelow in
def boundedOriginalDiagonalCoefficientPreserves (n : ℤ) :
    PreservesColimit (Discrete.functor
      (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)) F.op := by
  let N : ℕ := (n - bound).toNat + 1
  have hN : n - bound < (N : ℤ) := by
    have ht := Int.self_le_toNat (n - bound)
    dsimp [N]
    omega
  exact preservesCoproductOfFiniteSupport F.op
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
    N (boundedOriginalDiagonalEmbedding n N) (boundedOriginalDiagonalEmbedding_injective n N)
    (boundedOriginalDiagonal_isZero_outside M hneg bound hbelow n N hN)

/-- **The canonical original total coefficient isomorphism.** Both
original totals exist by support, and the original fiber comparisons are
invertible by the preservation just earned.

Source: derived here.
-/
include hneg hbelow in
def boundedOriginalTotalCoefficientIso :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
    letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
      productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
        (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
    (mappedOriginalBicomplex F M).total (.down ℤ) ≅
      (F.op.mapHomologicalComplex (.down ℤ)).obj (M.total (.down ℤ)) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
  exact totalCoefficientIso F.op (.down ℤ) M
    (boundedOriginalDiagonalCoefficientPreserves F M hneg bound hbelow)

/-- **The same original product totals after unop.** This is the
cochain isomorphism $F(\operatorname{Tot}(M)^{\mathrm{unop}})\cong
\operatorname{Tot}(F^{\mathrm{op}}M)^{\mathrm{unop}}$ of the actual complexes.

Source: derived here.
-/
def boundedOriginalProductTotalCoefficientIso :
    (F.mapHomologicalComplex (.up ℤ)).obj (boundedOriginalProductTotal M hneg bound hbelow) ≅
      boundedOriginalProductTotal (mappedOriginalBicomplex F M)
        (mappedOriginalBicomplex_negative F M hneg) bound
          (mappedOriginalBicomplex_below F M bound hbelow) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
  exact (unopFunctor D (.down ℤ)).mapIso
    (boundedOriginalTotalCoefficientIso F M hneg bound hbelow).op

/-- **The cochain comparison retains every original projection.**
After comparison the projection to $(p,q)$ is exactly $F$ of the original
projection at that pair; the original total index equality is retained.

Source: derived here.
-/
@[reassoc]
lemma boundedOriginalProductTotalCoefficientIso_projection (p q n : ℤ) (hpq : p + q = n) :
    letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
    letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
      productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
        (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
    ((boundedOriginalProductTotalCoefficientIso F M hneg bound hbelow).hom.f n) ≫
        ((mappedOriginalBicomplex F M).ιTotal (.down ℤ) p q n hpq).unop =
      F.map ((M.ιTotal (.down ℤ) p q n hpq).unop) := by
  letI : M.HasTotal (.down ℤ) := productTotalHasTotal_of_bounded_support M hneg bound hbelow
  letI : (mappedOriginalBicomplex F M).HasTotal (.down ℤ) :=
    productTotalHasTotal_of_bounded_support (mappedOriginalBicomplex F M)
      (mappedOriginalBicomplex_negative F M hneg) bound (mappedOriginalBicomplex_below F M bound hbelow)
  change (totalCoefficientComponent F.op (.down ℤ) M n).unop ≫ _ = _
  simpa only [unop_comp] using congrArg (fun f => f.unop)
    (totalCoefficientComponent_injection F.op (.down ℤ) M p q n hpq)

end HomologicalComplex₂
