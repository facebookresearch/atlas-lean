# Accumulated bad-event probability over a query-bounded run

Let $B$ be absorbing for the stateful handler $H$, and let $\delta$ assign an extended nonnegative real to each state. For every $s\notin B$ and query $x$, suppose the probability that $H(s,x)$ returns a next state in $B$ is at most $\delta(s)$. If $s_0\notin B$ and $A$ makes at most $q$ queries on every answer path, the probability that its run from $s_0$ ends in $B$ is at most the supremum of $\sum_{i<n}\delta(s_i)$ over all state sequences $s_0,\ldots,s_n$ with $n\le q$ such that, for each $i<n$, $s_i\notin B$ and some query $x$ and answer $y$ satisfy $(y,s_{i+1})\in\operatorname{supp} H(s_i,x)$. Both probabilities are PMF outer measures.

## Sources

- Game-playing background: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6 (2023), Theorem 4.7 (Difference Lemma); M. Bellare and P. Rogaway, [full version of the EUROCRYPT 2006 paper](https://eprint.iacr.org/2004/331.pdf), introduction (fundamental lemma of game playing). The supported-prefix supremum is the formulation used here.
