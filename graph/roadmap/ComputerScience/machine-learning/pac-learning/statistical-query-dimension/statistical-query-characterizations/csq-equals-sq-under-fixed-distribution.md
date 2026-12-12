# Correlational and general statistical queries coincide under a fixed distribution

Under a fixed known distribution every statistical query algorithm can be simulated with polynomial overhead by correlational queries, so distribution-specific SQ and CSQ learnability coincide.

Let $D$ be a fixed known distribution on $X$, $c^\star : X \to \{-1,+1\}$ the target, and $\psi : X \times \{-1,+1\} \to [-1,1]$ a statistical query.

**Theorem (Bshouty-Feldman).** Writing $\psi(x, y) = \frac{1 + y}{2}\psi(x, 1) + \frac{1 - y}{2}\psi(x, -1)$,

$$
\mathbb{E}_D[\psi(x, c^\star(x))] = \frac{1}{2}\mathbb{E}_D[\psi(x,1) + \psi(x,-1)] + \frac{1}{2}\mathbb{E}_D\big[(\psi(x,1) - \psi(x,-1))\, c^\star(x)\big],
$$

where the first term depends only on $D$ and the second is a correlational query of $\phi(x) = (\psi(x,1) - \psi(x,-1))/2 \in [-1,1]$. Hence an SQ algorithm under $D$ using $q$ queries of tolerance $\tau$ is simulated by a CSQ algorithm using $q$ correlational queries of tolerance $\tau/2$ together with estimates of the label-free expectations to accuracy $\tau/2$ (or exact values when they are computable); with an efficient oracle for label-free expectations under $D$ (for example sampling access to $D$), the simulation is also computationally efficient. The paper further shows that, under fixed distributions, extended statistical queries can replace membership queries in several learning algorithms.

## Expansion

The decomposition of a query into a label-free part and a correlational part is immediate from linearity because labels take two values. The remaining work is in the extended-query results: Fourier-based membership-query algorithms such as the Kushilevitz-Mansour procedure are re-expressed using statistical queries under a product distribution and its shifted versions. A good expansion adds pages for the query decomposition lemma and its use with uniform-distribution Fourier learning.

## Depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)
- [Evolvability is equivalent to correlational statistical query learning](evolvability-equals-csq-learning.md)

## Proof depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)

## Sources

- Nader H. Bshouty, Vitaly Feldman, *On using extended statistical queries to avoid membership queries*, Journal of Machine Learning Research 2 (2002), Section 3, decomposition of statistical queries into correlational queries under a fixed distribution. [https://www.jmlr.org/papers/v2/bshouty02a.html](https://www.jmlr.org/papers/v2/bshouty02a.html)
