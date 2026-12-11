/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CFNMolecularClockPolytope
public import MathlibExt.RingTheory.MvPolynomial.GroebnerBasis
public import Batteries.Util.ProofWanted

/-!
# The quadratic Gröbner basis of the CFN molecular clock ideal
-/

@[expose] public section

namespace CFNMolecularClock

open MvPolynomial MathlibExt.RingTheory.MvPolynomial.GroebnerBasis

/-- For a field `K` and a rooted binary tree `t` with at least two leaves, there is a monomial
order and a finite Gröbner basis of its CFN molecular clock ideal consisting of nonzero
homogeneous quadratic binomials (differences of products of two variables). Every exponent in
the leading monomial is at most one, i.e. that monomial is squarefree.

Sources: Coons–Sullivant, *Toric Geometry of the Cavender–Farris–Neyman Model with a Molecular
Clock*, arXiv:1805.04175v2, Theorem 5.1, https://arxiv.org/abs/1805.04175v2. -/
theorem_wanted exists_quadraticGroebnerBasis (K : Type*) [Field K] (t : BinaryTree Unit)
    (ht : 2 ≤ t.numLeaves) :
    ∃ (m : MonomialOrder {x // Realizes t x false})
      (G : Finset (MvPolynomial {x // Realizes t x false} K)),
      IsGroebnerBasis m (G : Set _) (ideal K t) ∧
      ∀ g ∈ G, g ≠ 0 ∧ (∃ a b c d, g = X a * X b - X c * X d) ∧ ∀ i, m.degree g i ≤ 1

end CFNMolecularClock
