/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Schwenk's theorem on cospectral trees

Almost every tree has a non-isomorphic tree with the same characteristic polynomial, and the
smallest such pair has eight vertices.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Polynomial

/-- **Schwenk's theorem: almost all trees are cospectral.** Let $\mathcal T_n$ be the set of
isomorphism classes of trees on $n$ vertices and $\mathcal C_n \subseteq \mathcal T_n$ the set of
those classes containing a tree that has a non-isomorphic tree on the same vertices with the same
characteristic polynomial. For every integer $k \ge 1$ there is $N$ such that
$k\,(|\mathcal T_n| - |\mathcal C_n|) < |\mathcal T_n|$ for all $n \ge N$. Equivalently, the
proportion $|\mathcal C_n| / |\mathcal T_n|$ tends to $1$ as $n \to \infty$.

Source: A. J. Schwenk, *Almost all trees are cospectral*, in *New Directions in the Theory of
Graphs* (F. Harary, ed.), Academic Press, 1973, pp. 275–307 (not read; unverified). -/
public theorem_wanted schwenk_almost_all_trees_cospectral :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * (Nat.card (treeIsoClasses n) - Nat.card (cospectralTreeIsoClasses n)) <
        Nat.card (treeIsoClasses n)

/-- **The smallest cospectral trees.** There are two non-isomorphic trees on $8$ vertices that
both have characteristic polynomial $x^8 - 7x^6 + 9x^4$, and for $n \le 7$ no tree on $n$
vertices has a non-isomorphic tree on the same vertices with the same characteristic polynomial.

Source: A. J. Schwenk, *Almost all trees are cospectral*, in *New Directions in the Theory of
Graphs* (F. Harary, ed.), Academic Press, 1973, pp. 275–307 (not read; unverified). -/
public theorem_wanted smallest_cospectral_trees :
    (∃ T T' : SimpleGraph (Fin 8), T.IsTree ∧ T'.IsTree ∧ IsEmpty (T ≃g T') ∧
      finAdjCharpoly T = X ^ 8 - 7 * X ^ 6 + 9 * X ^ 4 ∧
      finAdjCharpoly T' = X ^ 8 - 7 * X ^ 6 + 9 * X ^ 4) ∧
    ∀ n : ℕ, n ≤ 7 → cospectralTreeIsoClasses n = ∅

end WantedExt.Chemistry.SpectralMolecularGraphTheory
