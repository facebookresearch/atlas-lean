# Matroids from independence axioms

Let a matroid independence system have ground set $E$: the empty set is independent, independence is hereditary, and for every nonmaximal independent $I$ and every inclusion-maximal independent $B$, some $x\in B\setminus I$ makes $I\cup\{x\}$ independent. For every $Y\subseteq E$, each independent subset of $Y$ extends to an inclusion-maximal independent subset of $Y$. All independent sets lie in $E$. It determines a matroid with the same ground set and independent sets, and with bases its inclusion-maximal independent sets.

## Idea

Bases are the inclusion-maximal feasible sets, not necessarily a greatest one. In a rank-one matroid on two nonloop elements, each singleton is a basis, but their union is not independent.

## Statements

- [Constructing bases as maximal independent sets](constructing-bases-as-maximal-independent-sets.md) (`IndepMatroid.matroid`)
