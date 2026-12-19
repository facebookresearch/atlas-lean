# Cruz-Giusti-Itskov-Kronholm max-intersection-complete codes are open and closed convex

Codes containing every intersection of their maximal codewords can be realized both by open convex sets and by closed convex sets; open and closed convexity are nevertheless distinct classes, and adding non-maximal codewords to an open convex code keeps it open convex.

Let $\mathcal C \subseteq 2^{[n]}$ be a code on $n$ neurons. It is open (respectively closed) convex if there are convex open (respectively closed) sets $U_1, \dots, U_n \subseteq \mathbb{R}^d$ for some $d$ and a stimulus space $X \supseteq \bigcup_i U_i$ with $\mathcal C = \{\{i : x \in U_i\} : x \in X\}$, as on the page [Convex and good-cover neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/convex-and-good-cover-codes.md). The code is max-intersection-complete if it contains every intersection of two or more of its maximal codewords.

**Theorem (Cruz, Giusti, Itskov and Kronholm, 2019).** Under the hypotheses above,

$$
\mathcal C \text{ max-intersection-complete} \implies \mathcal C \text{ is open convex and closed convex} ,
$$

with an explicit upper bound on the minimal embedding dimension in terms of the number of maximal codewords. Moreover there are codes that are open convex but not closed convex, and codes that are closed convex but not open convex, so the two classes are distinct; and if $\mathcal C$ is open convex and $\mathcal C' \supseteq \mathcal C$ is obtained by adding codewords each contained in some maximal codeword of $\mathcal C$, then $\mathcal C'$ is open convex.

## Depends on

- [Neural codes and their realizations](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/neural-codes-and-their-realizations.md)
- [Convex and good-cover neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/convex-and-good-cover-codes.md)

## Proof depends on

- [Convex and good-cover neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/convex-and-good-cover-codes.md)
- [Open realizations of neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/exists-open-realization.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Open and closed convex realizations, maximal codewords and max-intersection-completeness.
2. Construction of open and of closed convex realizations of max-intersection-complete codes, with the dimension bound.
3. Separating examples between open and closed convexity, and monotonicity of open convexity under adding non-maximal codewords.

## Sources

- [J. Cruz, C. Giusti, V. Itskov and B. Kronholm, *On open and closed convex codes*, Discrete Comput. Geom. 61 (2019), 247-270](https://doi.org/10.1007/s00454-018-00050-1)
