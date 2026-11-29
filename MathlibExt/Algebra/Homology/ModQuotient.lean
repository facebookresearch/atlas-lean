/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Category.Grp.ModQuotientAdjunction
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homology and quotient coefficients for a zero outgoing differential

The quotient functor `Q_ℓ(A)=A/ℓA` acts termwise on complexes of any shape. If the actual
outgoing differential at `i` is zero, homology is a cokernel and its preservation gives
`H_i(Q_ℓ K) ≅ Q_ℓ(H_i K)`. This includes degree zero of nonnegative chain complexes,
without requiring the degree-zero coefficient object to vanish. Modulus zero is allowed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u

variable {I : Type*} {c : ComplexShape I}

/-- Quotient coefficients preserve homology at a zero outgoing differential.
The scalar modulus is arbitrary, including zero; the complex shape and coefficient universe
remain independent. No zero-object hypothesis is imposed on the outgoing target. -/
noncomputable def modQuotientHomologyIsoOfOutgoingZero
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hg : K.d i (c.next i) = 0) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell := by
  let Q := AddCommGrpCat.modQuotientFunctor ell
  let S := K.sc i
  letI : Q.PreservesLeftHomologyOf S := Q.preservesLeftHomology_of_zero_g S hg
  exact S.mapHomologyIso Q

/-- A zero outgoing target is one way to obtain the zero-differential comparison. -/
noncomputable def modQuotientHomologyIsoOfNextIsZero
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hnext : IsZero (K.X (c.next i))) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell :=
  modQuotientHomologyIsoOfOutgoingZero ell K i (hnext.eq_of_tgt _ _)

/-- If the shape has no outgoing edge at this index, its differential vanishes by shape. -/
noncomputable def modQuotientHomologyIsoOfNoOutgoing
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hi : ¬ c.Rel i (c.next i)) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell :=
  modQuotientHomologyIsoOfOutgoingZero ell K i (K.shape _ _ hi)

end HomologicalComplex

namespace ChainComplex

universe u

/-- In degree zero, every nonnegative chain complex has the canonical quotient-homology
comparison, even when its degree-zero coefficient object is nonzero. -/
noncomputable def modQuotientHomologyZeroIso (ell : ℕ)
    (K : ChainComplex AddCommGrpCat.{u} ℕ) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex (.down ℕ)).obj K).homology 0 ≅
      AddCommGrpCat.modQuotientObj (K.homology 0) ell :=
  HomologicalComplex.modQuotientHomologyIsoOfNoOutgoing ell K 0 (by decide)

end ChainComplex
