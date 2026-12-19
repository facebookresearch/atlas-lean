/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

namespace WantedExt.RepresentationTheory.CommutatorSubspaceWanted

open Classical in
/-- **Conjugacy-class coefficient sums detect the commutator subspace.** Let `k` be a field
and `G` a group, and write `k[G]` for the group algebra. Let `S` be the `k`-linear span
of the algebra commutators `a * b - b * a` for `a, b ∈ k[G]`. A finite sum
`z = ∑ g, z_g g` belongs to `S` if and only if `∑ g ∈ C, z_g = 0` for each conjugacy
class `C` in `G`.

Every element of `k[G]` is a finite sum by definition, so no finiteness hypothesis on `G`
is needed; each class sum ranges over the finite support of `z` in that class.

Sources: Peter Webb, *A Course in Finite Group Representation Theory*, 23 February 2016,
§9.3, p. 145, for the notation `S` for a finite-dimensional algebra over a field of
characteristic `p`; Lemma 9.3.5 and its proof, p. 147, for the coefficient criterion,
stated for a field and a group,
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf. -/
public theorem_wanted mem_commutator_subspace_iff_class_sums_eq_zero
    {k G : Type*} [Field k] [Group G]
    (z : MonoidAlgebra k G) :
    z ∈ Submodule.span k
        {x : MonoidAlgebra k G | ∃ a b : MonoidAlgebra k G, x = a * b - b * a} ↔
      ∀ C : ConjClasses G,
        ∑ g ∈ z.coeff.support.filter (fun g : G ↦ ConjClasses.mk g = C), z.coeff g = 0

end WantedExt.RepresentationTheory.CommutatorSubspaceWanted
