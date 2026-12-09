# Braunfeld–Laskowski: stability and NIP in hereditary relational classes

Let $\mathcal C$ be a hereditary class of structures in a purely relational signature: restricting the domain of a member and restricting each relation to that domain gives a substructure in the class, up to isomorphism. The original signature has no function or constant symbols. For graphs, this means closure under **induced** subgraphs; it does not require closure under deleting individual edges.

For either choice of property $P$ (stability or dependence), $\mathcal C$ has $P$ if and only if every unary expansion of $\mathcal C$ has $P$. Thus the theorem identifies stability with **monadic stability**, and NIP with **monadic NIP**; it does not identify stability with NIP.

The hereditary hypothesis matters: without it, a class can be dependent without being monadically dependent (Toruńczyk, §3.4).

## Depends on

- [Stability, dependence and their monadic versions](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Compactness for first-order logic](../../../Logic/model-theory/compactness-theorem-for-first-order-logic.md)

## Expansion

Separate the finite-pattern test for the common theory (Lemma 4.3) from the hereditary step: Lemma 4.4 turns failure of monadic NIP in the universal theory into bipartite graphs encoded in finite substructures. For the stability case, isolate the order-pattern alternative used in Theorem 4.5. Proposition 4.9 identifies the monadic theory formulation with the one using unary expansions of the class.

## Sources

- S. Braunfeld and M. C. Laskowski, “Existential characterizations of monadic NIP,” *Communications of the American Mathematical Society* 6 (2026), 244–267, [author version](https://arxiv.org/pdf/2209.05120v3), Theorem 1.1; §4, Lemmas 4.3–4.4, Theorem 4.5 and Proposition 4.9.
- J. Gajarský et al., [“Flipper Games for Monadically Stable Graph Classes”](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf), ICALP 2023, §1, p. 128:2 (the two equivalences for hereditary classes).
- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023, [full version](https://arxiv.org/pdf/2302.00352v3), §3.4, “Dependence” (dependence need not imply monadic dependence in general).
