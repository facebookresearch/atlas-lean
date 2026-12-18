# Mohle and Pitters' spectral decomposition of the Bolthausen-Sznitman block-counting process

The block-counting generator of the Bolthausen-Sznitman coalescent has eigenvalues $-(j-1)$, and its right and left eigenvector matrices are scaled Stirling numbers of the first and second kind, giving closed-form transition probabilities.

Let $n \ge 2$ and let $N_t$ be the number of blocks at time $t$ of the Bolthausen-Sznitman coalescent started from $n$ blocks, a Markov chain on $\{1,\dots,n\}$ with generator $Q = (q_{ij})$, $q_{ij} = i/((i-j)(i-j+1))$ for $j \lt i$ and $q_{ii} = -(i-1)$. Let $s(i,k)$ be the signed Stirling numbers of the first kind, defined by $x(x-1)\cdots(x-i+1) = \sum_k s(i,k)x^k$, and $S(k,j)$ the Stirling numbers of the second kind. Define lower-triangular matrices by $r_{ik} = \frac{(k-1)!}{(i-1)!}|s(i,k)|$ and $l_{kj} = (-1)^{k-j}\frac{(j-1)!}{(k-1)!}S(k,j)$ for $k \le i$ and $j \le k$.

**Theorem (Möhle and Pitters, 2014).** $L = R^{-1}$ and $Q = RDL$ with $D = \operatorname{diag}(-(k-1))_{k=1}^n$. Consequently, for $t \ge 0$ and $1 \le j \le i \le n$,

$$
P(N_t = j \mid N_0 = i) = \sum_{k=j}^{i} e^{-(k-1)t}\,\frac{(k-1)!}{(i-1)!}\,|s(i,k)|\,(-1)^{k-j}\,\frac{(j-1)!}{(k-1)!}\,S(k,j).
$$

For example $r_{i2} = 1 + \tfrac12 + \dots + \tfrac1{i-1}$. Taking $j = 1$ gives the law of the time to the most recent common ancestor, $P(N_t = 1 \mid N_0 = i) = \sum_{k=1}^{i} e^{-(k-1)t}(-1)^{k-1}|s(i,k)|/(i-1)!$.

## Depends on

- [Merger rates of the Bolthausen–Sznitman coalescent](../../coalescents/merger-rate-volume.md)
- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)

## Proof depends on

- [Stirling matrices are mutually inverse and lower triangular](../../../../Combinatorics/stirling-bell-eulerian/stirling-lah-numbers/stirling-matrices/stirling-matrices-mutual-inverse-and-low.md)
- [Kolmogorov backward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Bolthausen-Sznitman merger rates and the aggregated rates $q_{ij}$ of the block-counting chain.
2. Verification that the columns of $R$ are right eigenvectors, using the recursion of the unsigned Stirling numbers of the first kind.
3. Inversion $L = R^{-1}$ through the orthogonality of the two Stirling arrays, and the spectral formula for $e^{tQ}$ with the absorption law.

## Sources

- [Möhle and Pitters, *A spectral decomposition for the block counting process of the Bolthausen-Sznitman coalescent*, Electronic Communications in Probability (2014)](https://doi.org/10.1214/ECP.v19-3464)
