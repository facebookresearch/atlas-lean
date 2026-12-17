/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# Coulson–Rushbrooke pairing theorem for alternant hydrocarbons

The adjacency spectrum of a bipartite graph is symmetric about $0$, with paired eigenvectors that
differ only in the signs of their entries on one part; in the Hückel model every atom of a neutral
alternant hydrocarbon carries charge density $1$; and a graph with symmetric spectrum is
bipartite.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Coulson–Rushbrooke pairing theorem, eigenvectors.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement (either part may be empty, and $G$ need not be
connected), with adjacency matrix $A$, and let $D = \operatorname{diag}(\varepsilon)$ with
$\varepsilon_r = 1$ for $r \in S$ and $\varepsilon_r = -1$ otherwise. Then:

* for every real vector $x$ and real $\lambda$ with $Ax = \lambda x$, also
  $A(Dx) = -\lambda\,(Dx)$;
* for every real $\lambda$, the adjacency eigenvalues equal to $\lambda$ and those equal to
  $-\lambda$ are equally many, counted with multiplicity;
* for all real $\alpha$, $\beta$, $E$ and every real vector $c$ with
  $(\alpha I + \beta A)c = Ec$, also $(\alpha I + \beta A)(Dc) = (2\alpha - E)(Dc)$, and
  $|(Dc)_r| = |c_r|$ for every vertex $r$.

In the Hückel model this pairs the level $\alpha + \lambda\beta$ with $\alpha - \lambda\beta$, the
paired orbital having the same coefficients up to sign. The graph with no vertices is included.

Sources: C. A. Coulson and G. S. Rushbrooke (Proc. Cambridge Philos. Soc. 36, 1940), as cited in
[I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§1, p. 139, Eq. (1))](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=139),
for the pairing $\lambda_j = -\lambda_{n-j+1}$ of the eigenvalues of a bipartite graph;
[E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (p. 3)](https://arxiv.org/pdf/cond-mat/9304015v1#page=3),
for the eigenvector $(f, -g)$ of eigenvalue $-\lambda$ paired with an eigenvector $(f, g)$ of
eigenvalue $\lambda$ split along the two parts; and
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48),
for the equal multiplicities of $\lambda$ and $-\lambda$. -/
public theorem_wanted coulsonRushbrooke_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.IsBipartiteWith S Sᶜ →
      (∀ (x : V → ℝ) (lam : ℝ), G.adjMatrix ℝ *ᵥ x = lam • x →
        G.adjMatrix ℝ *ᵥ (Matrix.diagonal (partSign S) *ᵥ x) =
          (-lam) • (Matrix.diagonal (partSign S) *ᵥ x)) ∧
      (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
        (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) ∧
      (∀ (α β E : ℝ) (c : V → ℝ),
        (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ c = E • c →
          (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ
              (Matrix.diagonal (partSign S) *ᵥ c) =
            (2 * α - E) • (Matrix.diagonal (partSign S) *ᵥ c) ∧
          ∀ r : V, |(Matrix.diagonal (partSign S) *ᵥ c) r| = |c r|)

/-- **Coulson–Rushbrooke pairing theorem, uniform charge density.** Let $G$ be a finite simple
graph with $n$ vertices that is bipartite with parts $S$ and its complement, with adjacency matrix
$A$, and let $U$ be real orthogonal and $\mu$ real with $A = U \operatorname{diag}(\mu) U^{\top}$
(an orthonormal basis of eigenvectors, arbitrary within each eigenspace). Give orbital $i$ the
occupation number $n_i = 2$ if $\mu_i > 0$, $n_i = 1$ if $\mu_i = 0$ and $n_i = 0$ if
$\mu_i < 0$: the neutral molecule with $\beta < 0$, with its bonding orbitals doubly occupied, one
electron in each orbital of the chosen basis of the nonbonding space, and its antibonding orbitals
empty. Then $\sum_i n_i = n$, and the charge density $q_r = \sum_i n_i U_{ri}^2$ equals $1$ at
every vertex $r$.

Source: C. A. Coulson and G. S. Rushbrooke (Proc. Cambridge Philos. Soc. 36, 1940), as cited in
[E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (pp. 2 and 4–5, Eq. (1))](https://arxiv.org/pdf/cond-mat/9304015v1#page=2),
where, for a bipartite hopping matrix with half-filled band and weight $\tfrac12$ on the zero
modes, the density of each spin equals $\tfrac12$ at every site. -/
public theorem_wanted coulsonRushbrooke_uniformCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith S Sᶜ → IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      (∑ i, huckelOccupation (μ i) = (Fintype.card V : ℝ)) ∧
      ∀ r : V, chargeBondOrderMatrix U μ r r = 1

/-- **Coulson–Rushbrooke pairing theorem, converse.** A finite simple graph whose adjacency
spectrum is symmetric about $0$ with multiplicities (for every real $\lambda$, the eigenvalues
equal to $\lambda$ and those equal to $-\lambda$ are equally many) is bipartite: some set $S$ of
vertices and its complement form a bipartition.

Sources: [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48):
a graph is bipartite if and only if, for each eigenvalue $\theta$, also $-\theta$ is an eigenvalue
with the same multiplicity; and [H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.4, pp. 123–124)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=5):
a graph has no cycle of odd length if and only if every coefficient $a_k$ of $x^{n-k}$ in its
characteristic polynomial with $k$ odd vanishes. -/
public theorem_wanted coulsonRushbrooke_converse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
      (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) →
      ∃ S : Set V, G.IsBipartiteWith S Sᶜ

end WantedExt.Chemistry.SpectralMolecularGraphTheory
