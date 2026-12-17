# Connection map of an adjacent pair of Morse sets

For two adjacent Morse sets, the boundary map in the homology exact sequence of an index triple is an invariant of the flow, and if it is nonzero then some orbit runs from the upper Morse set to the lower one.

Let $\varphi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be a flow, let $S$ be an isolated invariant set of $\varphi$, and let $\mathcal{M} = \{M(p) : p \in P\}$ be an ordered Morse decomposition of $S$ with admissible order $<$. Intervals $I \subseteq P$, the amalgamated Morse sets $M(I)$, the attractor filtration $\mathcal{A}(\mathcal{M})$ and dual repellers $B^*$ are as in [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md), and $\{N(A) : A \in \mathcal{A}(\mathcal{M})\}$ is an index filtration as in [Index filtration of an attractor filtration](index-filtration.md). Homology is singular homology with coefficients in a fixed abelian group $G$, and $H_*(M)$ is the homology Conley index of an isolated invariant set $M$ ([Homotopy and homology Conley index](conley-index.md)).

A pair $(I,J)$ of disjoint intervals of $P$ is *adjacent* if $I \cup J$ is an interval and $p \not< q$ for all $p \in I$ and $q \in J$; then $M(I)$ lies above $M(J)$, or at least not below it. For such a pair there are attractors $C \subseteq B \subseteq A$ in $\mathcal{A}(\mathcal{M})$ with

$$M(I) = A \cap B^*, \qquad M(J) = B \cap C^*, \qquad M(I \cup J) = A \cap C^*,$$

and the compact sets $N(A) \supseteq N(B) \supseteq N(C)$ form index pairs $(N(A),N(B))$, $(N(B),N(C))$ and $(N(A),N(C))$ for these three Morse sets. An index pair $(N,L)$ is *regular* if the exit-time function $\tau : N \to [0,\infty]$, given by $\tau(x) = \sup\{t \ge 0 : \varphi([0,t],x) \subseteq N \setminus L\}$ for $x \in N \setminus L$ and $\tau(x) = 0$ for $x \in L$, is continuous. Assume the index filtration is chosen so that the three pairs above are regular, a *regular triple*. Then the relative singular homology of each pair is isomorphic to the homology index of its Morse set, and the exact homology sequence of the triple $(N(A),N(B),N(C))$ reads

$$\cdots \to H_k(M(J)) \to H_k(M(I \cup J)) \to H_k(M(I)) \xrightarrow{\ \delta\ } H_{k-1}(M(J)) \to \cdots.$$

The connecting homomorphism $\delta = \delta(I,J)$ is the *connection map* of the adjacent pair.

**Theorem.**

1. The connection map $\delta(I,J)$ does not depend on the regular triple used to compute it: two regular triples give connection maps that correspond under the canonical flow-induced isomorphisms between the homology indices computed from their index pairs.
2. If there is no $x \in S \setminus (M(I) \cup M(J))$ with $\alpha(x) \subseteq M(I)$ and $\omega(x) \subseteq M(J)$, then $M(I \cup J) = M(I) \cup M(J)$, the sequence above splits so that $H_k(M(I \cup J)) \cong H_k(M(I)) \oplus H_k(M(J))$, and $\delta(I,J) = 0$. Equivalently, a nonzero connection map implies a connecting orbit from $M(I)$ to $M(J)$.

## Remarks

The source's claims beyond the statement above. Moeckel (§2, p. 239) computes, in a model problem on $S^2 \times S^2$, a connection map $G \oplus G \to G$ represented by the matrix $(1,-1)$, and notes that the many connection maps of a decomposition are related through braid diagrams of exact sequences (§2, p. 240), which leads to the [connection matrix](connection-matrix.md).

## Depends on

- [Attractor filtration of an ordered Morse decomposition](attractor-filtration.md)
- [Index filtration of an attractor filtration](index-filtration.md)
- [Homotopy and homology Conley index](conley-index.md)
- [Long exact sequence of a triple](../../../Topology/algebraic-topology/homology-cohomology/singular-homology/homology-long-exact-sequence-triple.md)

## Proof depends on

- [Index filtration of an attractor filtration](index-filtration.md)

## Expansion

A full statement needs these steps, each its own page:

- the existence of regular index pairs and of index filtrations whose triples are regular, which Moeckel credits to D. Salamon (Trans. AMS 291 (1985)) and R. Franzosa (Trans. AMS 298 (1986));
- the identification of the relative homology of a regular index pair $(N,L)$ with the homology of the pointed quotient $(N/L,[L])$;
- the existence, for an adjacent pair, of attractors $C \subseteq B \subseteq A$ in the filtration representing $M(I)$, $M(J)$ and $M(I \cup J)$, and the index-pair property of the resulting triple;
- the canonical flow-induced isomorphisms between homology indices computed from different index pairs, and independence of the connection map from the regular triple through them;
- the splitting argument: with no connecting orbits, a triple can be chosen that is a disjoint union of parts near $M(I)$ and near $M(J)$, which forces $\delta = 0$.

## Sources

- D. Salamon, "Connected simple systems and the Conley index of isolated invariant sets", Transactions of the American Mathematical Society 291 (1985), no. 1, 1–41, §5.1, Definition 5.1, p. 20 (regular index pair through continuity of the exit-time function), <https://people.math.ethz.ch/~salamon/PREPRINTS/conleyindex85.pdf>.
- R. Moeckel, "Morse decompositions and connection matrices", Ergodic Theory and Dynamical Systems 8* (1988), 227–249, §2, p. 236 (regular index pairs) and pp. 238–239 (adjacent pairs of intervals; the triple of index pairs from an index filtration; the exact homology sequence of the triple; the connection map and its independence of the triple; a nontrivial connection map implies a connecting orbit), <https://doi.org/10.1017/S0143385700009445>.
