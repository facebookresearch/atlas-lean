# Markov chain of weak seed-bank configurations

Fix the [space-time urn](weak-seed-bank-urn.md) with $m\ge 1$ cells per window,
$N$ slots per cell, age probabilities $b_1,\ldots,b_m$ and any initial placement
of $1\le n\le N$ balls in distinct slots. Write $X(k)$ for the vector of counts
in window order and $S$ for its [configuration space](weak-seed-bank-configuration.md).
Use the stopped-process convention: if one ball remains, retain the final
configuration at later indices.

The process $X$ is a time-homogeneous Markov chain on $S$ with respect to its
own history. For a configuration $x\in S$ with total count $|x|>1$, its
transition row $\Pi_N(x,\cdot)$ is the following distribution. Start a step at
window $k$ with $x_i$ balls in any distinct slots of cell $k+i-1$ for each
$1\le i\le m$. Then $\Pi_N(x,y)$ is the probability of counts $y\in S$ in
window $k+1$. This law depends on $x$, not on which slots were occupied.

## Depends on

- [Space-time urn for the weak seed bank](weak-seed-bank-urn.md)
- [Configuration and ancestor count in the weak seed bank](weak-seed-bank-configuration.md)
- [Markov chain with respect to a filtration](../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [Strong lumpability of finite Markov chains](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md),
  discrete-time part for the map from occupied slots to counts.

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, *Coalescent Theory for Seed Bank Models*,
  [Journal of Applied Probability 38(2) (2001), 285–300](https://www2.math.uu.se/~ingekaj/papers).
  [Authors' version of 22 September 2000](https://www2.math.uu.se/~ingekaj/preprints/sb.pdf),
  §2, pp. 3–4 (window update, uniform slots, Markov property of $X$ and stopping
  at one ancestor), §3, p. 10 (definition of $\Pi_N$ after items 1–5).
