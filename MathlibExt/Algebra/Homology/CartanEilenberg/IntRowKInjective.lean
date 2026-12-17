/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowSplitting
public import MathlibExt.Algebra.Homology.KInjective.SplitHomology

/-!
# K-injectivity of the actual integer CE cochain rows

The original CE boundary and homology resolutions construct a splitting
of every horizontal chain row in the opposite category. Native unop
gives the physical cochain row. Its injective terms come from the
original projective-cell field, and its injective homology follows from
the actual splitting retracts. Thus these unbounded rows are K-injective.

This is a before-coefficient row statement. It makes no assertion about
the total augmentation or preservation by an arbitrary coefficient functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex Cᵒᵖ ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The literal unop of an original CE row has injective terms. The
original projective-cell field in the opposite category supplies them,
without a new resolution choice or row K-injectivity premise. -/
theorem row_unop_injective_term (r q : ℤ) :
    Injective ((((Q.bicomplex.flip).X r).unop).X q) := by
  letI : Projective ((Q.bicomplex.X q).X r) := Q.projective q r
  change Injective (Opposite.unop ((Q.bicomplex.X q).X r))
  infer_instance

/-- The original stored homology resolution directly gives injective
homology in each nonnegative physical CE row, through native homology
unop. The original degree and actual homology object are retained. -/
theorem row_unop_injective_homology_nonnegative (r : ℕ) (q : ℤ) :
    Injective ((((Q.bicomplex.flip).X (r : ℤ)).unop).homology q) := by
  letI : Projective (((Q.bicomplex.flip).X (r : ℤ)).homology q) :=
    Q.rowHomology_projective_main r q
  exact Injective.of_iso (((Q.bicomplex.flip).X (r : ℤ)).homologyUnop q).symm
    inferInstance

/-- Every original physical CE row has injective homology. The actual
Main row splitting, constructed from the stored boundary and homology
resolutions and the negative-row vanishing field, makes each homology
object a strict retract of the injective term. -/
theorem row_unop_injective_homology (r q : ℤ) :
    Injective ((((Q.bicomplex.flip).X r).unop).homology q) := by
  letI : Injective ((((Q.bicomplex.flip).X r).unop).X q) :=
    Q.row_unop_injective_term r q
  exact (Q.rowMainSplitting r).unop.injectiveHomologyOfInjectiveTerm q

/-- The actual unbounded cochain row of an integer injective CE model
is K-injective. Its splitting and injective homology are earned from the
original CE record. No row or total K-injectivity, augmentation
quasi-isomorphism, or bound on the original input is supplied. -/
theorem row_unop_isKInjective (r : ℤ) :
    (((Q.bicomplex.flip).X r).unop).IsKInjective := by
  letI : ∀ q : ℤ, Injective ((((Q.bicomplex.flip).X r).unop).homology q) := fun q =>
    Q.row_unop_injective_homology r q
  exact CochainComplex.isKInjective_of_splitting_injective_homology
    ((Q.bicomplex.flip).X r).unop (Q.rowMainSplitting r).unop

end CategoryTheory.CartanEilenbergResolutionInt
