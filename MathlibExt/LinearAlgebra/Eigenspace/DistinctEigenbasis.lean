/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An eigenbasis indexed by distinct eigenvalues

Choosing one eigenvector from each eigenspace gives an independent family. When the number of
eigenvalues is the dimension, this family is already a basis.

## Main results

* `Module.End.exists_eigenbasis_of_card_eigenvalues_eq_finrank`: an eigenbasis with one vector
  for each eigenvalue in the base field.
-/

public section

namespace Module.End

/-- **An eigenbasis from a full set of distinct eigenvalues.** Let $T$ be an endomorphism of a
finite-dimensional vector space $V$ over a field $K$. If the number of distinct eigenvalues of
$T$ in $K$ equals $\dim_K V$, then $V$ has a basis $(v_a)$ indexed by these eigenvalues, with
$T v_a = a v_a$ for every index $a$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, 5.58 and its proof, p. 166](https://linear.axler.net/LADR4e.pdf#page=180), for real or
complex vector spaces. The extension to arbitrary fields is derived here. -/
theorem exists_eigenbasis_of_card_eigenvalues_eq_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V)
    (h : Fintype.card T.Eigenvalues = finrank K V) :
    ∃ b : Basis T.Eigenvalues K V, ∀ a : T.Eigenvalues, T.HasEigenvector a (b a) := by
  choose v hv using fun a : T.Eigenvalues ↦ HasEigenvalue.exists_hasEigenvector (f := T) a.property
  have hi := T.eigenvectors_linearIndependent' _ Subtype.val_injective v hv
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hi h, ?_⟩
  intro a
  rw [show (basisOfLinearIndependentOfCardEqFinrank' v hi h) a = v a from
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hi h) a]
  exact hv a

end Module.End
