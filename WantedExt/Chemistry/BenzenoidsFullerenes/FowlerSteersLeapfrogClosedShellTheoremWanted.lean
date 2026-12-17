/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Fowler–Manolopoulos leapfrog closed-shell theorem for fullerenes

The leapfrog of a fullerene with $n$ vertices is a fullerene with $3n$ vertices having a Kekulé
structure in which the $n$ hexagons coming from the original vertices all alternate, and its
Hückel spectrum splits evenly: at most half its eigenvalues are positive and at most half are
negative.

The leapfrog $L(P)$ of a cubic polyhedron $P$ has as vertices the pairs $(\varphi, e)$ of a face
$\varphi$ and an edge $e$ with both ends in $\varphi$; the eigenvalues are those of the adjacency
matrix of $L(P)$, the Hückel matrix with $\alpha = 0$ and $\beta = 1$, counted with multiplicity.

## References

P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of carbon
clusters*, Journal of the Chemical Society, Chemical Communications (1987), 1403,
https://doi.org/10.1039/c39870001403 (not read; unverified); D. E. Manolopoulos, D. R. Woodall and
P. W. Fowler, *Electronic stability of fullerenes: eigenvalue theorems for leapfrog carbon
clusters*, Journal of the Chemical Society, Faraday Transactions 88 (1992), 2427,
https://doi.org/10.1039/ft9928802427 (not read; unverified); J. Berger and J. E. Avron, *A
classification scheme for toroidal molecules*, Journal of the Chemical Society, Faraday Transactions
91 (1995), 4037, https://doi.org/10.1039/ft9959104037, read as arXiv:mtrl-th/9502001v2; D. Ye, Z. Qi
and H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal on Discrete Mathematics 23 (2009),
1023–1044, https://doi.org/10.1137/080712763, read as arXiv:0801.1483v2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Leapfrog, part 1: for a fullerene graph $F$ with $n$ vertices there is a fullerene structure on
the vertices of the leapfrog of $F$ whose graph is the leapfrog graph $L(F)$; it has $3n$
vertices, as many pentagonal faces as $F$, and $f_6(F) + n$ hexagonal faces, where $f_6(F)$ is
the number of hexagonal faces of $F$.

Source: P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of carbon
clusters*, Journal of the Chemical Society, Chemical Communications (1987), 1403,
https://doi.org/10.1039/c39870001403 (not read; unverified), as cited in J. Berger and J. E. Avron,
*A classification scheme for toroidal molecules*, Journal of the Chemical Society, Faraday
Transactions 91 (1995), 4037, https://doi.org/10.1039/ft9959104037, read as arXiv:mtrl-th/9502001v2,
§5, p. 17, which states that the leapfrog turns every old vertex into a hexagon and multiplies the
number of atoms by $3$; D. Ye, Z. Qi and H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal
on Discrete Mathematics 23 (2009), 1023–1044, https://doi.org/10.1137/080712763, read as
arXiv:0801.1483v2, §3, p. 4, which notes that the leapfrog of a fullerene graph is a fullerene
graph; the counts of pentagons and hexagons are derived here. -/
public theorem_wanted leapfrog_isFullerene {V : Type*} (F : FullereneGraph V) :
    ∃ L : FullereneGraph (LeapfrogVertex F.toCubicPolyhedron),
      L.graph = leapfrogGraph F.toCubicPolyhedron ∧
      Nat.card (LeapfrogVertex F.toCubicPolyhedron) = 3 * Nat.card V ∧
      L.pentagonCount = F.pentagonCount ∧
      L.hexagonCount = F.hexagonCount + Nat.card V

/-- Leapfrog, part 2: let $F$ be a fullerene graph with $n$ vertices and $L$ a fullerene structure
whose graph is the leapfrog graph $L(F)$. There is a perfect matching $M$ of $L(F)$ whose edges
are exactly the edges $(\varphi, e)(\varphi', e)$ of $L(F)$, such that for every vertex $v$ of $F$
each leapfrog vertex $(\varphi, e)$ with $v \in e$ is matched to a leapfrog vertex $(\varphi', e')$
with $v \in e'$, and no edge of $M$ joins two leapfrog vertices with the same face. Moreover the
Fries number of $L$ is $n$, and every fullerene graph with $N$ vertices has Fries number at most
$\lfloor N/3 \rfloor$.

Source: D. Ye, Z. Qi and H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal on Discrete
Mathematics 23 (2009), 1023–1044, https://doi.org/10.1137/080712763, read as arXiv:0801.1483v2, §3,
pp. 4–5, which describes the perfect matching $M_0$ of the leapfrog formed by the edges crossing the
edges of the original graph, proves in Lemma 3.1 that every face not lying inside a face of the
original graph alternates for $M_0$, and describes a Fries structure as a perfect matching
alternating on the largest possible number $n/3$ of hexagons; the other conditions on $M$ are
derived here. -/
public theorem_wanted leapfrog_kekule_fries {V : Type*} (F : FullereneGraph V)
    (L : FullereneGraph (LeapfrogVertex F.toCubicPolyhedron))
    (hL : L.graph = leapfrogGraph F.toCubicPolyhedron) :
    (∃ M : (leapfrogGraph F.toCubicPolyhedron).Subgraph, M.IsPerfectMatching ∧
      (∀ a b, M.Adj a b ↔ (leapfrogGraph F.toCubicPolyhedron).Adj a b ∧ a.1.2 = b.1.2) ∧
      (∀ v : V, ∀ a : LeapfrogVertex F.toCubicPolyhedron, v ∈ a.1.2 →
        ∃ b, v ∈ b.1.2 ∧ M.Adj a b) ∧
      ∀ a b, M.Adj a b → a.1.1 ≠ b.1.1) ∧
    CubicPolyhedron.friesNumber L.toCubicPolyhedron = Nat.card V ∧
    ∀ (W : Type) (G : FullereneGraph W),
      CubicPolyhedron.friesNumber G.toCubicPolyhedron ≤ Nat.card W / 3

/-- Leapfrog closed shell: for every cubic polyhedron $P$, with $N$ the number of vertices of its
leapfrog graph $L(P)$, at most $\lfloor N/2 \rfloor$ eigenvalues of the adjacency matrix of
$L(P)$, counted with multiplicity, are positive, and at most $\lfloor N/2 \rfloor$ are negative.

Source: D. E. Manolopoulos, D. R. Woodall and P. W. Fowler, *Electronic stability of fullerenes:
eigenvalue theorems for leapfrog carbon clusters*, Journal of the Chemical Society, Faraday
Transactions 88 (1992), 2427, https://doi.org/10.1039/ft9928802427 (not read; unverified), as cited
in J. Berger and J. E. Avron, *A classification scheme for toroidal molecules*, Journal of the
Chemical Society, Faraday Transactions 91 (1995), 4037, https://doi.org/10.1039/ft9959104037, read
as arXiv:mtrl-th/9502001v2, §5, p. 17, which states that leapfrog structures have closed shells in
the Hückel spectrum. -/
public theorem_wanted leapfrog_closedShell {V : Type*} (P : CubicPolyhedron V)
    [Fintype (LeapfrogVertex P)] [DecidableEq (LeapfrogVertex P)]
    [DecidableRel (leapfrogGraph P).Adj] :
    Nat.card {i : (LeapfrogVertex P) //
        0 < ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i} ≤
      Nat.card (LeapfrogVertex P) / 2 ∧
    Nat.card {i : (LeapfrogVertex P) //
        ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i < 0} ≤
      Nat.card (LeapfrogVertex P) / 2

/-- For a cubic polyhedron with four vertices, fewer than $6$ eigenvalues of the adjacency matrix
of its leapfrog graph, counted with multiplicity, are positive, and $0$ is an eigenvalue of it.

Source: derived here: the graph of a cubic polyhedron with four vertices is the complete graph on
four vertices, whose faces are its four triangles, and its leapfrog is the truncated tetrahedron,
whose adjacency matrix, computed here, has the eigenvalues $3$, $2$, $0$, $-1$ and $-2$ with
multiplicities $1$, $3$, $2$, $3$ and $3$. -/
public theorem_wanted leapfrog_tetrahedron {V : Type*} (P : CubicPolyhedron V)
    (hP : Nat.card V = 4) [Fintype (LeapfrogVertex P)] [DecidableEq (LeapfrogVertex P)]
    [DecidableRel (leapfrogGraph P).Adj] :
    Nat.card {i : (LeapfrogVertex P) //
      0 < ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i} < 6 ∧
    ∃ i : LeapfrogVertex P, ((leapfrogGraph P).isHermitian_adjMatrix ℝ).eigenvalues i = 0

/-- For a fullerene graph with $20$ vertices, exactly $30$ eigenvalues of the adjacency matrix of
its leapfrog graph, counted with multiplicity, are positive and exactly $30$ are negative.

Source: derived here: the dodecahedron is the fullerene graph with $20$ vertices (D. Ye, Z. Qi and
H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal on Discrete Mathematics 23 (2009),
1023–1044, https://doi.org/10.1137/080712763, read as arXiv:0801.1483v2, §1, p. 1), and the
adjacency matrix of its leapfrog, computed here, has $30$ positive and $30$ negative eigenvalues. -/
public theorem_wanted leapfrog_dodecahedron {V : Type*} (F : FullereneGraph V)
    (hF : Nat.card V = 20) [Fintype (LeapfrogVertex F.toCubicPolyhedron)]
    [DecidableEq (LeapfrogVertex F.toCubicPolyhedron)]
    [DecidableRel (leapfrogGraph F.toCubicPolyhedron).Adj] :
    Nat.card {i : (LeapfrogVertex F.toCubicPolyhedron) //
        0 < ((leapfrogGraph F.toCubicPolyhedron).isHermitian_adjMatrix ℝ).eigenvalues i} = 30 ∧
      Nat.card {i : (LeapfrogVertex F.toCubicPolyhedron) //
        ((leapfrogGraph F.toCubicPolyhedron).isHermitian_adjMatrix ℝ).eigenvalues i < 0} = 30

end WantedExt.Chemistry.BenzenoidsFullerenes
