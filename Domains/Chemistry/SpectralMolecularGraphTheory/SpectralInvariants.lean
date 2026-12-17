/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectral invariants of molecular graphs

Invariants of a finite simple graph $G$ with $n$ vertices and adjacency matrix $A$ that the
statements of spectral molecular graph theory use: the adjacency eigenvalues and the energy of
$G$, the coefficients of its characteristic polynomial, its nullity and matching number, the two
integrands of Coulson's integral formula, and the isomorphism classes of trees on $n$ vertices
together with those that have a cospectral mate.

## References

* [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, pp. 1–2)](https://doi.org/10.1007/978-1-4614-4220-2)
* [H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§I, p. 120)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=2)
-/

@[expose] public section

namespace Domains.Chemistry.SpectralMolecularGraphTheory

open Matrix Polynomial

/-- **Adjacency eigenvalues.** The eigenvalues $\lambda_v$ of the adjacency matrix of a finite
simple graph $G$, listed with multiplicity and indexed by the vertices of $G$. The indexing is the
one that the spectral theorem for real symmetric matrices returns; statements that use these
values depend only on their multiset.

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, p. 1)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : V → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues

/-- **Graph energy.** The energy $E(G) = \sum_v |\lambda_v|$ of a finite simple graph $G$: the sum
of the absolute values of its adjacency eigenvalues, counted with multiplicity. The graph with no
vertices has energy $0$.

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, Eq. (1.2), p. 2)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def graphEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ v, |adjEigenvalues G v|

/-- **Coefficients of the characteristic polynomial.** For a finite simple graph $G$ with $n$
vertices and adjacency matrix $A$, write
$\varphi(G, x) = \det(xI - A) = \sum_{k=0}^{n} a_k x^{n-k}$. This is the coefficient $a_k$ of
$x^{n-k}$ for $k \le n$, and $0$ for $k > n$.

Source: [H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§I, p. 120)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=2),
for the numbering of the coefficients; the value $0$ for $k > n$ is a convention chosen here. -/
noncomputable def charpolyCoeff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  if k ≤ Fintype.card V then (G.adjMatrix ℝ).charpoly.coeff (Fintype.card V - k) else 0

/-- **Nullity.** The nullity $\eta(G)$ of a finite simple graph $G$: the multiplicity of $0$ as an
adjacency eigenvalue. In the Hückel model, where the orbital energies are $\alpha + \lambda\beta$
for the adjacency eigenvalues $\lambda$, it is the number of nonbonding orbitals.

Source: derived here; the Hückel orbital energies follow
[X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, p. 1)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def nullity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v => adjEigenvalues G v = 0).card

/-- **Matching number.** The matching number $\nu(G)$: the supremum of the numbers of edges of the
matchings of $G$ (sets of pairwise disjoint edges). For a finite graph these numbers form a finite
set containing $0$, so $\nu(G)$ is the largest of them; if they were unbounded the supremum would
be read as $0$.

Source: derived here. -/
noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- **Coulson integrand, complex form.** For a finite simple graph $G$ with adjacency eigenvalues
$\lambda_1, \dots, \lambda_n$ (with multiplicity), the complex-valued function
$x \mapsto \sum_j \lambda_j / (\lambda_j - ix)$ of a real variable $x$. A term with
$\lambda_j = 0$ is taken to be $0$, also at $x = 0$, where its denominator vanishes.

Source: C. A. Coulson, [*On the calculation of the energy in unsaturated hydrocarbon molecules*, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203](https://doi.org/10.1017/s0305004100017175) (not read; unverified). -/
noncomputable def coulsonIntegrand {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) : ℂ :=
  ∑ v, (adjEigenvalues G v : ℂ) / ((adjEigenvalues G v : ℂ) - Complex.I * (x : ℂ))

/-- **Coulson integrand, real form.** For a finite simple graph $G$ with $n$ vertices and $m$
edges, and $a_k$ the coefficient of $x^{n-k}$ in $\det(xI - A)$ (with $a_k = 0$ for $k > n$), the
function of a real variable

$$g(x) = \frac{1}{x^2} \ln \Big[ \Big( \sum_{j=0}^{n} (-1)^j a_{2j} x^{2j} \Big)^2 +
\Big( \sum_{j=0}^{n} (-1)^j a_{2j+1} x^{2j+1} \Big)^2 \Big]$$

for $x \ne 0$, with the value $g(0) = 2m$.

Source: C. A. Coulson, [*On the calculation of the energy in unsaturated hydrocarbon molecules*, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203](https://doi.org/10.1017/s0305004100017175) (not read; unverified),
for the expression; the value at $0$ is chosen here. -/
noncomputable def coulsonRealIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  if x = 0 then 2 * (G.edgeFinset.card : ℝ) else
    (x ^ 2)⁻¹ * Real.log
      ((∑ j ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℝ) ^ j * charpolyCoeff G (2 * j) * x ^ (2 * j)) ^ 2 +
        (∑ j ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℝ) ^ j * charpolyCoeff G (2 * j + 1) * x ^ (2 * j + 1)) ^ 2)

open Classical in
/-- **Characteristic polynomial of a graph on labeled vertices.** For a simple graph $T$ on the
vertex set $\{0, \dots, n - 1\}$ with adjacency matrix $A(T)$, the integer polynomial
$\det(xI - A(T))$.

Source: [X. Li, Y. Shi and I. Gutman, *Graph Energy*, Springer, 2012 (§1.1, p. 1)](https://doi.org/10.1007/978-1-4614-4220-2). -/
noncomputable def finAdjCharpoly {n : ℕ} (T : SimpleGraph (Fin n)) : ℤ[X] :=
  (T.adjMatrix ℤ).charpoly

/-- **Isomorphism classes of trees.** The set $\mathcal T_n$ of isomorphism classes of trees on $n$
vertices, each class represented by the set of all trees on the vertex set $\{0, \dots, n - 1\}$
isomorphic to a given tree. It is empty for $n = 0$, since a tree has a vertex.

Source: derived here. -/
def treeIsoClasses (n : ℕ) : Set (Set (SimpleGraph (Fin n))) :=
  {C | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ C = {T' | Nonempty (T' ≃g T)}}

/-- **Classes of trees with a cospectral mate.** The subset $\mathcal C_n$ of $\mathcal T_n$ of
the classes containing a tree $T$ for which some tree $T'$ on the vertex set
$\{0, \dots, n - 1\}$, not isomorphic to $T$, has the same characteristic polynomial.

Source: derived here. -/
def cospectralTreeIsoClasses (n : ℕ) : Set (Set (SimpleGraph (Fin n))) :=
  {C | C ∈ treeIsoClasses n ∧ ∃ T ∈ C, ∃ T' : SimpleGraph (Fin n),
    T'.IsTree ∧ IsEmpty (T' ≃g T) ∧ finAdjCharpoly T' = finAdjCharpoly T}

end Domains.Chemistry.SpectralMolecularGraphTheory
