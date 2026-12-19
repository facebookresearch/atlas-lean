# Balance, spread and load of nearest-point consistent hashing

Let the number of buckets in each view under consideration be less than $C$, and let the nearest-point construction give each bucket $\lceil \kappa \log C \rceil$ replicas, for a suitable constant $\kappa$, with $r_{\mathcal B}$ and $r_{\mathcal I}$ mapping points $\lceil \log C \rceil$-way independently and uniformly to $[0, 1]$. Sample the entire bucket map and the entire item map independently of one another, and break ties by one fixed order of the replicas. The resulting family $\mathcal F$ is monotone and has the following balance, spread and load properties.

1. **Balance.** For a fixed view $\mathcal V$, $\Pr[f_{\mathcal V}(i) = b] \le O(1/|\mathcal V|)$ for every item $i$ and bucket $b \in \mathcal V$, and, conditioned on the choice of $r_{\mathcal B}$, the assignments of items to buckets are $\lceil \log C \rceil$-way independent.
2. **Spread.** For views as in the definition of spread, each containing at least $C/t$ buckets, if the number of views is $V = \rho C$ for some constant $\rho$ and the number of items is $I = C$, then the spread of each item is $O(t \log C)$ with probability greater than $1 - 1/C^{\Omega(1)}$.
3. **Load.** Under the same conditions the load of each bucket is $O(t \log C)$ with probability greater than $1 - 1/C^{\Omega(1)}$.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Ranged hash functions](ranged-hash-functions.md)
- [Balance, spread and load of ranged hash families](balance-spread-and-load-of-ranged-hash-families.md)
- [Monotonicity of nearest-point consistent hashing](monotonicity-of-nearest-point-consistent-hashing.md)
- [$k$-wise independence of random variables](k-wise-independence.md)
- [$k$-wise independent uniform maps to the unit interval](k-wise-independent-uniform-maps.md)

## Proof depends on

- [A bucket's share of the unit interval](bucket-share-of-the-interval.md)
- [Functions of disjoint blocks of independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [Tail bounds for a sum under even-order independence](even-order-independence-tail-bounds.md)

## Expansion

- Check that $\lceil \kappa \log C \rceil$ replicas and independence of order $\lceil \log C \rceil$ suffice for the bounds, and how $\kappa$ has to be chosen.
- Give the fixed-view balance guarantee, distinguishing the assignment probability from the interval share. For a fixed view $\mathcal V$, check whether, with $\lceil \kappa \log C \rceil$ replicas per bucket, all buckets of the view have interval shares of at most $O(1/|\mathcal V|)$ with high probability, and specify how this bound depends on $\kappa$ and the confidence level.
- Check the dependence of the spread and load bounds and their failure probabilities on $\kappa$, $\rho$ and $t$ against a full proof.

## Sources

- David Karger, Eric Lehman, Tom Leighton, Matthew Levine, Daniel Lewin and Rina Panigrahy, [*Consistent Hashing and Random Trees: Distributed Caching Protocols for Relieving Hot Spots on the World Wide Web*](https://people.csail.mit.edu/karger/Papers/web.pdf), STOC 1997, authors' copy, §§4.1–4.2, PDF pp. 6–7, Theorem 4.1 and its proof sketch, and Corollary 4.2.
- D. Karger, E. Lehman, T. Leighton, R. Panigrahy, M. Levine and D. Lewin, "Consistent hashing and random trees: distributed caching protocols for relieving hot spots on the World Wide Web", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing*, 654–663, 1997, Section 4.2, Theorem 4.1 (properties 1–4) with its proof sketch, and Corollary 4.2 (not read; unverified).
