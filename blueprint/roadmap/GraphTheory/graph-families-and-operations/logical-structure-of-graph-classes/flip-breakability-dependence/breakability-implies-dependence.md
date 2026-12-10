# Flip-breakability implies monadic dependence

If a class $\mathcal C$ of simple undirected graphs is flip-breakable, then it is monadically dependent: it does not transduce the class of all graphs.

## Proof idea

Fix a first-order formula $\varphi(x,y)$ on colored graphs. To shatter a set $W$, the traces $\{w\in W:\varphi(v,w)\}$, as $v$ varies, must realize every subset of $W$. Gaifman locality gives a radius $s$ depending only on the quantifier rank. Apply flip-breakability at radius $2s$. The resulting bound on the number of parts is now fixed, so the colors of the input and the parts of a witnessing flip can be encoded in one bounded palette. Adjacency in the original graph is recoverable without quantifiers, so the rewritten formula still has the same quantifier rank.

In the flip, locality supplies finitely many colors such that the formula on pairs at distance greater than $s$ depends only on their two colors. Choose the target side size larger than this number of colors. Each separated side contains two vertices of the same color. Shattering would give a single $v$ distinguishing the pair on each side. It would have to lie within distance $s$ of both sides, contrary to their distance being greater than $2s$. Thus no formula shatters arbitrarily large sets after coloring, which is the shattering criterion for monadic dependence.

## Depends on

- [Flip-breakability at every radius](flip-breakability.md)
- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Recovering adjacency from a colored flip](recovering-adjacency.md)

## Expansion

Supply the equivalence between absence of unbounded monadic shattering and monadic dependence (Fact 8.9), and the finite coloring of distant pairs given by Gaifman locality (Corollary 8.11). In the intervening shattering bound (Lemma 8.10), keep the locality radius independent of the flip partition; only the number of colors may grow with its size.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Proposition 8.8, Fact 8.9, Lemma 8.10 and Corollary 8.11.
