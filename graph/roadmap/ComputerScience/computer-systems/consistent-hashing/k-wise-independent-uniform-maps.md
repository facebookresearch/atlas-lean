# $k$-wise independent uniform maps to the unit interval

Let $D$ be a set and $k$ a positive integer. A random map $r:D\to[0,1]$ is a family of random variables $r(x)$, indexed by $x\in D$, on a common probability space. It is **$k$-wise independent and uniform** when both conditions hold:

- For each $x\in D$ and Borel set $A\subseteq[0,1]$, the probability that $r(x)\in A$ is the Lebesgue measure of $A$.
- The family $(r(x))_{x\in D}$ is $k$-wise independent, with distinct inputs as the indices.

For the bucket map $r_{\mathcal B}$ in nearest-point hashing, the inputs are the individual replicas: with $m$ replicas per bucket, where $m$ is a positive integer, the input set is $\mathcal B\times\{1,\ldots,m\}$ for a bucket set $\mathcal B$. For the item map $r_{\mathcal I}$ the input set is the item set $\mathcal I$.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [$k$-wise independence of random variables](k-wise-independence.md)
- [Ranged hash functions](ranged-hash-functions.md)
- [Monotonicity of nearest-point consistent hashing](monotonicity-of-nearest-point-consistent-hashing.md)

## Sources

- David Karger, Eric Lehman, Tom Leighton, Matthew Levine, Daniel Lewin and Rina Panigrahy, [*Consistent Hashing and Random Trees: Distributed Caching Protocols for Relieving Hot Spots on the World Wide Web*](https://people.csail.mit.edu/karger/Papers/web.pdf), STOC 1997, authors' copy, §4.2, PDF p. 6, right column (replica and item maps before Theorem 4.1).
- Jeanette P. Schmidt, Alan Siegel and Aravind Srinivasan, [*Chernoff-Hoeffding Bounds for Applications with Limited Independence*](https://www.cs.umd.edu/~srin/PDF/ch-bounds.pdf), *SIAM Journal on Discrete Mathematics* 8 (1995), §1, p. 2 of the authors' copy (independence for groups of at most $k$ variables).
