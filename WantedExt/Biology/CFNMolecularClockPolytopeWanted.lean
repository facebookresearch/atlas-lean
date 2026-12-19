/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CFNMolecularClockPolytope
public import MathlibExt.RingTheory.MvPolynomial.GroebnerBasis
public import MathlibExt.RingTheory.MarkovBasis
public import Batteries.Util.ProofWanted

/-!
# The quadratic Gröbner basis of the CFN molecular clock ideal
-/

@[expose] public section

namespace CFNMolecularClock

open MvPolynomial MathlibExt.RingTheory.MvPolynomial.GroebnerBasis MathlibExt.RingTheory.MarkovBasis

/-- For a field `K` and a rooted binary tree `t` with at least two leaves, there is a monomial
order and a finite Markov basis of integer moves for the top-vector exponent matrix. Their
binomials form a Gröbner basis of the CFN molecular clock ideal. Each binomial is nonzero and
is a difference of two products of two variables; every exponent of its leading monomial is at
most one. Markov connectivity here is through nonnegative tables in each fixed-statistic fibre.

Sources: Coons–Sullivant, *Toric Geometry of the Cavender–Farris–Neyman Model with a Molecular
Clock*, arXiv:1805.04175v2, Theorem 5.1, https://arxiv.org/abs/1805.04175v2;
Diaconis–Sturmfels, *Algebraic algorithms for sampling from conditional distributions* (1998),
Theorem 3.1 (the Markov basis interpretation). -/
theorem_wanted exists_quadraticGroebnerBasis (K : Type*) [Field K] (t : BinaryTree Unit)
    (ht : 2 ≤ t.numLeaves) :
    ∃ (m : MonomialOrder {x // Realizes t x false})
      (moves : Finset ({x // Realizes t x false} →₀ ℤ)),
      IsMarkovBasis (exponent t) (fun f : moves => f.val) ∧
      IsGroebnerBasis m (Set.range fun f : moves => moveBinomial K f.val) (ideal K t) ∧
      ∀ f ∈ moves, let g := moveBinomial K f
        g ≠ 0 ∧ (∃ a b c d, g = X a * X b - X c * X d) ∧ ∀ i, m.degree g i ≤ 1

end CFNMolecularClock
