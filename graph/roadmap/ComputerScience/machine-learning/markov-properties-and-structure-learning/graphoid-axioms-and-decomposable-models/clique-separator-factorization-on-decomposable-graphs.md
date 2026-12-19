# Clique-separator factorization of laws Markov to a decomposable graph

A positive law is Markov to a decomposable graph exactly when it equals the product of its clique marginals divided by the product of its separator marginals along a junction tree; consistent clique laws glue the same way.

**Theorem (clique-separator factorization).** Let $G$ be a decomposable (chordal) graph on a finite vertex set $V$, let $C_1,\dots,C_k$ be its maximal cliques in a perfect ordering (each $C_i$, $i\ge2$, attached in a junction tree to an earlier clique), and let $S_i=C_i\cap(C_1\cup\dots\cup C_{i-1})$ for $i=2,\dots,k$, listed with multiplicity. Let $\mathcal X_v$ be finite sets.

1. For a strictly positive probability mass function $p$ on $\prod_{v\in V}\mathcal X_v$, $p$ satisfies the global Markov property with respect to $G$ if and only if

$$
p(x)=\frac{\prod_{i=1}^{k}p(x_{C_i})}{\prod_{i=2}^{k}p(x_{S_i})}\quad\text{for all }x .
$$

2. Conversely, let $q_i$ be probability mass functions on $\mathcal X_{C_i}$ that agree on every separator, i.e. the margin of $q_i$ on $S_i$ equals the margin on $S_i$ of the earlier clique to which $C_i$ is attached; write $q_{S_i}$ for this common margin. Define $q(x)=\prod_iq_i(x_{C_i})/\prod_{i\ge2}q_{S_i}(x_{S_i})$ when every $q_{S_i}(x_{S_i})>0$, and $q(x)=0$ otherwise. Then $q$ is a probability mass function with clique margins $q_i$ that satisfies the global Markov property with respect to $G$; if every $q_i$ is strictly positive, so is $q$.

## Expansion

Part 1 inducts on the number of cliques: removing a leaf clique $C_k$ of the junction tree, the global Markov property gives $X_{C_k\setminus S_k}\perp\!\!\!\perp X_{V\setminus C_k}\mid X_{S_k}$, which contributes the factor $p(x_{C_k})/p(x_{S_k})$; the converse direction is a Gibbs factorization over cliques, hence Markov by the Hammersley–Clifford theorem. Part 2 builds $q$ as the sequential product of conditionals $q_i(x_{C_i\setminus S_i}\mid x_{S_i})$, which never divides by zero once zero-separator configurations are assigned mass zero. A good expansion adds pages for perfect orderings of cliques, the separator multiset and the sequential gluing of consistent margins.

## Depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Graph separation](../markov-random-fields-gibbs-factorization-and-the/separated-by.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](junction-trees-exist-exactly-for-chordal-graphs.md)

## Proof depends on

- [Gibbs factorization](../markov-random-fields-gibbs-factorization-and-the/gibbs-factorization.md)
- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)
- [Graph separation](../markov-random-fields-gibbs-factorization-and-the/separated-by.md)
- [A graph has a junction tree of its maximal cliques if and only if it is chordal](junction-trees-exist-exactly-for-chordal-graphs.md)

## Sources

- A. P. Dawid, S. L. Lauritzen, *Hyper Markov laws in the statistical analysis of decomposable graphical models*, The Annals of Statistics 21(3):1272-1317, 1993. Section 2 (Markov distributions on decomposable graphs, the clique-separator formula). <https://doi.org/10.1214/aos/1176349260>
- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 3.2 (factorization over decomposable graphs). <https://doi.org/10.1093/oso/9780198522195.001.0001>
