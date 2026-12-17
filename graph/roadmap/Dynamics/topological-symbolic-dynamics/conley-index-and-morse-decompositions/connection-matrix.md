# Connection matrix of an ordered Morse decomposition

Every ordered Morse decomposition has a connection matrix: a strictly upper triangular boundary map on the direct sum of the homology indices of its Morse sets that recovers the homology index of every amalgamated Morse set and is compatible with every connection map of an adjacent pair of intervals; an entry for an adjacent pair of single Morse sets is their connection map, so if it is nonzero there is an orbit from one to the other.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $\mathcal{M} = \{M(p) : p \in P\}$ be an ordered Morse decomposition of $S$ with admissible order $<$; intervals $I \subseteq P$ and amalgamated Morse sets $M(I)$ are as in [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md), adjacent pairs of intervals and their connection maps $\delta(I,J)$ as in [Connection map of an adjacent pair of Morse sets](connection-map.md). Homology is singular homology with coefficients in a field $\mathbb{F}$, so that each homology Conley index $H(I) := H_*(M(I))$ ([Homotopy and homology Conley index](conley-index.md)) is a graded $\mathbb{F}$-vector space; write $H(p) = H(\{p\})$.

Put $V = \bigoplus_{p \in P} H(p)$ and, for an interval $I$, $V(I) = \bigoplus_{p \in I} H(p)$. A linear map $\Delta : V \to V$ of degree $-1$ is determined by its entries $\Delta(p,q) : H(p) \to H(q)$, the components of its restriction to the summand $H(p)$; for an interval $I$, let $\Delta(I) : V(I) \to V(I)$ be the block with entries $\Delta(p,q)$, $p, q \in I$. A *connection matrix* for $\mathcal{M}$ is such a map $\Delta$ with the following properties.

- **(CM1)** $\Delta \circ \Delta = 0$.
- **(CM2)** $\Delta(p,q) = 0$ unless $q < p$.
- **(CM3)** For every interval $I$ (by CM1 and CM2, $(V(I),\Delta(I))$ is a chain complex), there is an isomorphism $\Phi(I) : \ker \Delta(I) / \operatorname{im} \Delta(I) \to H(I)$ of graded vector spaces, with $\Phi(\{p\}) = \mathrm{id}$ for every $p \in P$.
- **(CM4)** For every adjacent pair $(I,J)$, the isomorphisms $\Phi(J)$, $\Phi(I \cup J)$, $\Phi(I)$ of the one family $(\Phi(I))_I$ chosen in CM3 carry the long exact homology sequence of the short exact sequence of chain complexes $0 \to V(J) \to V(I \cup J) \to V(I) \to 0$ (inclusion and projection of summands) to the exact sequence of the connection map $\delta(I,J)$; in particular the map induced on homology by the block of $\Delta$ with entries $\Delta(p,q)$, $p \in I$, $q \in J$, corresponds to $\delta(I,J)$.

**Theorem (Franzosa).** Every ordered Morse decomposition $\mathcal{M}$ of $S$ has at least one connection matrix $\Delta$. For every such $\Delta$ and all $p, q \in P$ such that $(\{p\},\{q\})$ is an adjacent pair, $\Delta(p,q) = \delta(\{p\},\{q\})$; hence if $\Delta(p,q) \neq 0$ for such an adjacent pair, there is an orbit running from $M(p)$ to $M(q)$. For pairs $p, q$ that are not adjacent, a nonzero entry $\Delta(p,q)$ is not by itself identified with a connection map.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, pp. 244–248) computes connection matrices from the axioms alone for a flow on the circle with five rest points and for a model problem on $S^2 \times S^2$ with eight rest points, deducing in the second case connecting orbits that the usual Morse-theoretic argument cannot find. He states that weaker partial orders admit fewer connection matrices, that for a flow-ordered decomposition of hyperbolic rest points with transverse stable and unstable manifolds the connection matrix is unique (credited to J. Reineck), and that connection matrices are stable under continuation (§2, p. 244).

## Depends on

- [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md)
- [Connection map of an adjacent pair of Morse sets](connection-map.md)
- [Homotopy and homology Conley index](conley-index.md)

## Proof depends on

- [Index filtration of an attractor filtration](index-filtration.md)
- [Connection map of an adjacent pair of Morse sets](connection-map.md)

## Expansion

The node combines several results that need their own pages:

- the braid diagrams of exact sequences of index triples for chains of attractors $A \supseteq B \supseteq C \supseteq D$ in an index filtration, and the relations they impose among connection maps;
- the construction of $\Delta$ and of the isomorphisms $\Phi(I)$ from the braid diagrams, satisfying CM1–CM4 (R. Franzosa, Trans. AMS 298 (1986) and Trans. AMS 311 (1989), as credited by the sources);
- the identification $\Delta(p,q) = \delta(\{p\},\{q\})$ for adjacent Morse sets, which follows from CM3 and CM4;
- non-uniqueness and continuation: weaker admissible orders admit fewer connection matrices, and connection matrices of a continued Morse decomposition are conjugate to those of the original one.

## Sources

- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, pp. 240–244 (braid diagrams; the connection matrix as a degree $-1$ map on the direct sum of the homology indices with field coefficients; axioms CM1–CM4; existence of a connection matrix for every ordered Morse decomposition, credited to Franzosa; entries for adjacent Morse sets are connection maps; uniqueness and continuation) and pp. 244–248 (two computed examples), <https://doi.org/10.1017/S0143385700009445>.
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §1, p. 9 (Franzosa's proof of the existence of Conley's connection matrices), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
