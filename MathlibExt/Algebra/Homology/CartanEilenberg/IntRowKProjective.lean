/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowSplitting
public import MathlibExt.Algebra.Homology.ChainComplex.SplitKProjective

/-!
# K-projectivity of actual integer Cartan–Eilenberg rows

The stored boundary and homology projective resolutions give the actual
row splitting and projective homology in nonnegative resolution degrees.
Negative rows vanish by the original support field. Their given splitting
and projective terms also supply projective homology by the strict retract.

Every original row therefore sends maps to acyclic chain complexes to zero
up to homotopy. Its actual native integer cochain model is K-projective.
This conclusion does not assert a quasi-isomorphic total augmentation or
a whole derived reader comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- Homology of every actual resolution row is projective. Nonnegative
rows use the stored homology resolution; the negative row uses its actual
splitting and recorded projective term. -/
theorem row_homology_projective_forKProjective (r i : ℤ) :
    Projective ((Q.bicomplex.flip.X r).homology i) := by
  cases r with
  | ofNat r => exact Q.rowHomology_projective_main r i
  | negSucc r =>
      letI : Projective ((Q.bicomplex.flip.X (Int.negSucc r)).X i) :=
        Q.projective i (Int.negSucc r)
      exact (Q.rowMainSplitting (Int.negSucc r)).projective_homology_of_projective_term i

/-- The actual physical chain row satisfies the null-map criterion against
every acyclic target, without an original-degree bound. -/
theorem row_nonempty_homotopy_to_acyclic (r : ℤ) {L : ChainComplex C ℤ}
    (f : Q.bicomplex.flip.X r ⟶ L) (hL : L.Acyclic) : Nonempty (Homotopy f 0) := by
  letI : ∀ i : ℤ, Projective ((Q.bicomplex.flip.X r).homology i) :=
    Q.row_homology_projective_forKProjective r
  exact (Q.rowMainSplitting r).nonempty_homotopy_to_acyclic f hL

/-- The native integer cochain model of the SAME CE row is K-projective.
The native reindexing reads chain degree `-n` at cochain degree `n`. -/
theorem row_isKProjective_cochainModel (r : ℤ) :
    ((ChainComplex.cochainComplexEquivalence C).functor.obj
      (Q.bicomplex.flip.X r)).IsKProjective := by
  letI : ∀ i : ℤ, Projective ((Q.bicomplex.flip.X r).homology i) :=
    Q.row_homology_projective_forKProjective r
  exact ChainComplex.isKProjective_cochainModel_of_splitHomology
    (Q.bicomplex.flip.X r) (Q.rowMainSplitting r)

end CategoryTheory.CartanEilenbergResolutionInt
