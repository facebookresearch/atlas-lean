# Iksanov and Mohle's stable limit for root-isolation cuts of random recursive trees and Bolthausen-Sznitman collisions

The number of random edge cuts that isolate the root of a uniform random recursive tree, equal in law to the number of collisions of the Bolthausen-Sznitman coalescent, has a $1$-stable limit.

Let $n \ge 2$ and let $X_n$ be the number of merger events before the Bolthausen-Sznitman coalescent, the $\Lambda$-coalescent with $\Lambda$ the uniform law on $[0,1]$, started from $n$ blocks, reaches one block. Equivalently, $X_n$ is the number of cuts needed to isolate the root of a uniform random recursive tree on $n$ vertices when edges are cut uniformly at random and the subtree not containing the root is discarded.

**Theorem (Iksanov and Möhle, 2007).** As $n \to \infty$,

$$
\frac{(\log n)^2}{n}\,X_n - \log n - \log\log n \xrightarrow{\ d\ } S,
$$

where $S$ is a completely asymmetric $1$-stable random variable with characteristic function $\mathbb E[e^{itS}] = \exp\bigl(it\log|t| - \tfrac{\pi}{2}|t|\bigr)$.

## Depends on

- [Merger rates of the Bolthausen–Sznitman coalescent](../../coalescents/merger-rate-volume.md)
- [Exponential edge lifting constructs the finite Bolthausen–Sznitman coalescent](../../multiple-merger-coalescents/merger-rates-and-beta-coalescents/lifting-the-edges-of-a-random-recursive-tree-at.md)

## Proof depends on

- [Total merger rate of the Bolthausen–Sznitman coalescent](../../coalescents/total-merger-rate-volume.md)
- [Stable law lies in its own domain of attraction](../../../../Probability/infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/in-domain-of-attraction-self.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Goldschmidt-Martin identification of cutting random recursive trees with the Bolthausen-Sznitman coalescent.
2. Coupling of the cut count with the first-passage time of a random walk whose increments have tail $P(\xi \gt k) \sim 1/k$.
3. Stable limit theorem for first-passage times with logarithmic corrections, giving the $\log n + \log\log n$ centring.

## Sources

- [Iksanov and Möhle, *A probabilistic proof of a weak limit law for the number of cuts needed to isolate the root of a random recursive tree*, Electronic Communications in Probability (2007)](https://doi.org/10.1214/ECP.v12-1253)
