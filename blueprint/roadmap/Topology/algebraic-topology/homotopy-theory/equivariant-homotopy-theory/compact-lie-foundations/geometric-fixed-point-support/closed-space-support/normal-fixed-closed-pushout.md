# Normal fixed points preserve closed pushouts

In a normal-quotient setting, let $A\hookrightarrow B$ be a closed inclusion of based CGWH $G$-spaces and let $f:A\to C$ be a based $G$-map. The canonical map $B^N\cup_{A^N}C^N\to(B\cup_A C)^N$ is a based $J$-homeomorphism.

## Proof sketch

The pushout remains CGWH by May's closed-pushout proposition. A point represented in $B\setminus A$ is fixed exactly when its representative is fixed; points represented in $C$ give the other fixed points. Thus the canonical map is bijective. To check the topology, take compatible closed subsets $F_B\subseteq B^N$ and $F_C\subseteq C^N$. Both are closed in the ambient spaces. Extend $F_B$ in $B$ to $F_B\cup f^{-1}(F_C)$, where the second set lies in the closed subspace $A$. This is closed and, together with $F_C$, is saturated for the pushout relation. Its fixed-point intersection is the given subset of the fixed pushout. The quotient closed-set criterion therefore proves that the bijection is a homeomorphism. All maps retain the quotient action.

## Depends on

- [The quotient action on fixed G-spaces](../normal-fixed-based-g-space.md)

## Proof depends on

- [Compactly generated weak Hausdorff spaces](../../../../based-spaces-and-maps/homotopy-products-and-retracts/compactly-generated-weak-hausdorff-space.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), III Lemma 1.6 p. 35.
- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5 §§1–2 pp. 39–41, closed diagonal, closed pushouts, closed sequential unions and exponential correspondence.
