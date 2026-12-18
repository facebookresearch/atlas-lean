# Jiang-Kearney-Li PTAS for maximum quartet consistency

Inferring a tree that satisfies the maximum number of given quartet topologies is NP-hard, but when a topology is given for every four taxa the problem admits a polynomial-time approximation scheme.

Let $X$ be a set of $n$ taxa and $Q$ a complete quartet set: for each 4-subset $\{a,b,c,d\}$ one of its three resolved topologies is given. For an unrooted binary tree $T$ on $X$ let $Q(T)$ be its set of induced quartet topologies and $\mathrm{OPT}(Q)=\max_T\lvert Q\cap Q(T)\rvert$.

**Theorem (Jiang–Kearney–Li, 2001).** Under the hypotheses above, for every fixed $\varepsilon>0$ there is an algorithm running in time polynomial in $n$ that outputs a tree $T$ with

$$
\lvert Q\cap Q(T)\rvert\ \ge\ (1-\varepsilon)\,\mathrm{OPT}(Q).
$$

The scheme exploits that complete quartet sets are dense instances, for which smooth polynomial integer programs can be approximated by sampling; maximizing quartet consistency is NP-hard.

## Depends on

- [An unrooted binary tree is determined by its quartets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)

## Proof depends on

- [An unrooted binary tree is determined by its quartets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quartet topologies and the maximum quartet consistency problem.
2. Smooth polynomial integer programming / sampling-based PTAS for dense instances.
3. Approximation guarantee and running time.

## Sources

- [T. Jiang, P. Kearney and M. Li, *A Polynomial Time Approximation Scheme for Inferring Evolutionary Trees from Quartet Topologies and Its Application*, SIAM Journal on Computing (2001)](https://doi.org/10.1137/s0097539799361683)
