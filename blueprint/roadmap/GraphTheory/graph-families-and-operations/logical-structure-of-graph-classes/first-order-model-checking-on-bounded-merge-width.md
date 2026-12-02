# First-order model checking is fixed-parameter tractable on bounded merge-width

Given a witnessing decomposition, first-order properties can be checked efficiently on graphs of bounded merge-width; this unifies the model-checking theorems for bounded expansion and for bounded twin-width.

**Theorem (Dreier and Toruńczyk).** Fix $q, w \in \mathbb{N}$. For each first-order sentence $\varphi$ of quantifier rank $q$ there are a radius $r \le 2^{O(q^2)}$ and an algorithm that, given a graph $G$ together with a construction sequence of $G$ of radius-$r$ width at most $w$, decides whether $G \models \varphi$ in time $f(w, q) \cdot |V(G)|^3$, for a fixed function $f$.

**Background remarks (not part of the statement).**

- The decomposition is part of the input: a construction sequence is the one-step-at-a-time form of a [merge sequence](merge-width.md) with the same widths.
- The theorem extends the result of Dvořák, Kráľ and Thomas for classes of bounded expansion, where for every fixed $r$ suitable construction sequences can be computed in time linear in $|V(G)|$, and the result of Bonnet, Kim, Thomassé and Watrigant for graphs given with a contraction sequence witnessing twin-width at most $d$, which converts in time $O_d(|V(G)|)$ into a construction sequence of radius-$r$ width $O(d^r)$. Those two earlier algorithms run in linear time, so the cubic bound here does not fully imply them.
- The proof combines local types, used for twin-width, with ideas from the rank-preserving Gaifman normal form, used for nowhere dense classes, through a new locality theorem for first-order logic extended by distance predicates, which determines the type of a vertex from its local type.

## Depends on

- [Merge-width](merge-width.md)

## Proof depends on

- [Bounded merge-width: bounded expansion and twin-width classes, and bounded flip-width](bounded-merge-width-contains-bounded-expansion-and-twin-width.md)
- [Merge-width](merge-width.md)

## Expansion

Needs a definition page for construction sequences and their representation; the proof needs the locality theorem (Theorem 4.1 of the source), local types and the dynamic-programming argument of Section 5, each a separate page.

## Sources

- J. Dreier and S. Toruńczyk, "Merge-width and first-order model checking", STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259); read in the full version [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1) (25 February 2025, [PDF](https://arxiv.org/pdf/2502.18065v1) and TeX source), whose numbering is cited here: Section 1, Theorem 1.11 and the paragraphs after it (comparison with bounded expansion and bounded twin-width, linear versus cubic time), Section 2 (overview of the proof and the locality theorem), Section 4, Theorem 4.1 (locality theorem), Section 5, Theorem 5.3 (the general form for structures with construction sequences).
