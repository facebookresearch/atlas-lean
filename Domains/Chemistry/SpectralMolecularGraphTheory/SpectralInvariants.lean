/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spectral molecular graph theory: shared definitions

Definitions shared by the statements in `WantedExt.Chemistry.SpectralMolecularGraphTheory`:
adjacency eigenvalues and graph energy, the coefficients `a_k` of the characteristic polynomial,
the parity sign of a bipartition (alternant starring), orthonormal eigendecompositions of
real symmetric matrices, the spectral calculus they induce, and the Hückel charge–bond-order
matrix of a neutral molecule.

Throughout, `G` is a simple graph on a finite vertex type `V` with `n = Fintype.card V` vertices
and adjacency matrix `A = G.adjMatrix ℝ`. The Hückel matrix is `α • 1 + β • A` with `β < 0`, so an
adjacency eigenvalue `λ > 0` is a bonding level `α + λ β < α`, `λ = 0` a nonbonding level and
`λ < 0` an antibonding level.

Sources: Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*,
Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1.
-/

@[expose] public section

namespace Domains.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- The adjacency eigenvalues `λ_v` of `G`, listed with multiplicity and indexed by the vertex
type, as returned by the spectral theorem for the real symmetric matrix `G.adjMatrix ℝ`.
Statements using them depend only on the multiset of values, not on the indexing.

Source: Gutman and Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
noncomputable def adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues

/-- The energy `E(G) = ∑ᵢ |λᵢ|` of a graph: the sum of the absolute values of its adjacency
eigenvalues, with multiplicity. In Hückel theory the total π-electron energy of a neutral molecule
whose electrons fill the bonding and nonbonding levels is `n α + β E(G)`.

Source: Gutman and Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
noncomputable def graphEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ v, |adjEigenvalues G v|

/-- The coefficient `a_k` in `φ(G, x) = det (x I - A) = ∑_{k=0}^{n} a_k x^(n-k)`: the coefficient
of `x ^ (n - k)` in the characteristic polynomial of `G.adjMatrix ℝ` for `k ≤ n`, and `0` for
`k > n`.

Source: H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134,
https://doi.org/10.5486/pmd.1964.11.1-4.15. -/
noncomputable def charpolyCoeff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  if k ≤ Fintype.card V then (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) else 0

open Classical in
/-- The parity sign `ε_r` of a bipartition: `1` on `V₊ = S` and `-1` on `V₋ = Sᶜ`.

Source: Coulson and Rushbrooke, Math. Proc. Cambridge Philos. Soc. 36 (1940) 193–200,
https://doi.org/10.1017/s0305004100017163. -/
noncomputable def partSign {V : Type*} (S : Set V) (v : V) : ℝ :=
  if v ∈ S then 1 else -1

/-- `A = U * diagonal μ * Uᵀ` with `U` real orthogonal: the columns of `U` are an orthonormal
eigenbasis of `A` (molecular orbital coefficients `U r i` of orbital `i` on atom `r`) and `μ i` is
the eigenvalue of column `i`. Every real symmetric matrix has such decompositions; within a
degenerate eigenvalue the orthonormal basis is arbitrary, and statements quantified over all
decompositions are therefore basis independent.

Source: Gutman and Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
def IsOrthonormalEigendecomposition {V : Type*} [Fintype V] [DecidableEq V]
    (A U : Matrix V V ℝ) (μ : V → ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup V ℝ ∧ A = U * Matrix.diagonal μ * Uᵀ

/-- The spectral calculus `f(A) = U * diagonal (f ∘ μ) * Uᵀ` for an orthonormal eigendecomposition
`(U, μ)` of `A`. For an indicator `f` of a set of eigenvalues this is the orthogonal projection
onto the sum of the corresponding eigenspaces; its value does not depend on the decomposition.

Source: Gutman and Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
def spectralCalculus {V : Type*} [Fintype V] [DecidableEq V] (U : Matrix V V ℝ) (μ : V → ℝ)
    (f : ℝ → ℝ) : Matrix V V ℝ :=
  U * Matrix.diagonal (fun i => f (μ i)) * Uᵀ

/-- The real sign function `sgn t`: `1` for `t > 0`, `0` for `t = 0` and `-1` for `t < 0`; through
`spectralCalculus` it gives `sgn(A) = P₊ - P₋`.

Source: G. G. Hall, *The bond orders of alternant hydrocarbon molecules*, Proc. R. Soc. Lond. A
229 (1955) 251–259, https://doi.org/10.1098/rspa.1955.0085. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

/-- The Hückel occupation number of an orbital with adjacency eigenvalue `λ` in the neutral
molecule (with `β < 0`): `2` for a bonding level `λ > 0`, `1` for a nonbonding level `λ = 0` (one
electron per orbital of an orthonormal basis of the nonbonding space) and `0` for an antibonding
level `λ < 0`.

Source: Coulson and Rushbrooke, Math. Proc. Cambridge Philos. Soc. 36 (1940) 193–200,
https://doi.org/10.1017/s0305004100017163. -/
noncomputable def huckelOccupation (t : ℝ) : ℝ :=
  if 0 < t then 2 else if t = 0 then 1 else 0

/-- The Hückel charge–bond-order matrix `P = 2 P₊ + P₀` of the neutral molecule computed from an
orthonormal eigendecomposition `(U, μ)` of `A`: `P r s = ∑ᵢ nᵢ U r i U s i` with occupation numbers
`nᵢ = huckelOccupation (μ i)`. Its diagonal entries are the π-electron charge densities `q_r` and
its off-diagonal entries the Coulson bond orders `p_rs`.

Source: Hall, Proc. R. Soc. Lond. A 229 (1955) 251–259, https://doi.org/10.1098/rspa.1955.0085. -/
noncomputable def chargeBondOrderMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (μ : V → ℝ) : Matrix V V ℝ :=
  spectralCalculus U μ huckelOccupation

end Domains.Chemistry.SpectralMolecularGraphTheory
