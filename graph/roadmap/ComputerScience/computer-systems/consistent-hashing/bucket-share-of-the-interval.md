# A bucket's share of the unit interval

Fix a nonempty view $\mathcal V$ of a finite bucket set and a bucket $b\in\mathcal V$. Give each bucket a nonempty finite set of replicas in $[0,1]$, with all replica positions distinct. For $x\in[0,1]$, let $q_{\mathcal V}(x)$ be the nearest replica in the view to $x$ in absolute distance, using the fixed order of replicas in [Monotonicity of nearest-point consistent hashing](monotonicity-of-nearest-point-consistent-hashing.md) to break ties.

The **region of $b$ in the view** and its **share of the interval** are respectively

$$
R_{\mathcal V}(b)=\{x\in[0,1]:q_{\mathcal V}(x)\text{ belongs to }b\},
\qquad \ell(R_{\mathcal V}(b)),
$$

where $\ell$ denotes Lebesgue measure on the real line.

## Depends on

- [Ranged hash functions](ranged-hash-functions.md)
- [Monotonicity of nearest-point consistent hashing](monotonicity-of-nearest-point-consistent-hashing.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Sources

- David Karger, Eric Lehman, Tom Leighton, Matthew Levine, Daniel Lewin and Rina Panigrahy, [*Consistent Hashing and Random Trees: Distributed Caching Protocols for Relieving Hot Spots on the World Wide Web*](https://people.csail.mit.edu/karger/Papers/web.pdf), STOC 1997, authors' copy, §4.2, PDF p. 6, right column (nearest replica), and p. 7, left column (the bucket region for load and the interval fraction for balance in the proof sketch of Theorem 4.1).
