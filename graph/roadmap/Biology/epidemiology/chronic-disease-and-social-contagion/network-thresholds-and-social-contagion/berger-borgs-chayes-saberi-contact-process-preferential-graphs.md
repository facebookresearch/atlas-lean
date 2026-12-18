# Berger–Borgs–Chayes–Saberi contact process on preferential attachment graphs

On preferential attachment graphs the contact process has no epidemic threshold: for every infection rate $\lambda>0$, an infection started at a random vertex survives for a very long time with probability bounded below, that probability decaying in $\lambda$ faster than any power.

Let $G_n$ be the preferential attachment graph on $n$ vertices in which each new vertex attaches $m\ge 2$ edges, and let the contact process on $G_n$ have recovery rate one and infection rate $\lambda>0$ along each edge, started from a single infected vertex chosen uniformly at random. Let $p_n(\lambda)$ be the probability that the infection survives up to time $e^{n^{c}}$ for a suitable constant $c>0$.

**Theorem (Berger, Borgs, Chayes and Saberi, 2005).** Under the hypotheses above, there are constants $C_1,C_2>0$ such that for all sufficiently small $\lambda>0$ and all large $n$,

$$
\lambda^{C_1\frac{\log(1/\lambda)}{\log\log(1/\lambda)}}\le p_n(\lambda)\le\lambda^{C_2\frac{\log(1/\lambda)}{\log\log(1/\lambda)}} ,
$$

so the epidemic threshold is zero, while the survival probability from a typical vertex is smaller than every power of $\lambda$; with high probability the infection started at a hub of maximal degree survives for time exponential in a power of $n$.

## Depends on

None.

## Proof depends on

- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Preferential attachment graph, its local tree structure and the degrees of hubs.
2. Survival lemma for the contact process on stars and transfer of infection between nearby hubs.
3. Path from a typical vertex to a high-degree vertex and the matching upper bound on survival.

## Sources

- [N. Berger, C. Borgs, J. T. Chayes and A. Saberi, *Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)*, Proceedings of the Sixteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005), 301-310](https://doi.org/10.1137/1.9780898715859)
