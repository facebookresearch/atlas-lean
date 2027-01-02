# Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix

Let $K \ge 2$ be an integer and let $Q = (q_{ij})_{i,j=1}^K$ be a real rate matrix with nonnegative off-diagonal entries and zero row sums. On the simplex $\Delta_{K-1} = \{x \in [0,1]^K : \sum_{i=1}^K x_i = 1\}$, the $K$-allele Wright–Fisher generator $L$ without selection acts on a real polynomial $\varphi$ on $\mathbb R^K$ by

$$L\varphi(x) = \frac12 \sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\, \partial_i \partial_j \varphi(x) + \sum_{i=1}^K \Bigl(\sum_{j=1}^K x_j q_{ji}\Bigr) \partial_i \varphi(x).$$

Here $\delta_{ij}$ is the Kronecker delta and $\partial_i$ denotes differentiation with respect to $x_i$. For every integer $n \ge 0$, $L$ maps the restrictions to $\Delta_{K-1}$ of polynomials of total degree at most $n$ into themselves.

Any two solutions of the martingale problem for $L$ on polynomials with the same initial law on $\Delta_{K-1}$ have the same finite-dimensional distributions. The problem is well posed without mutation ($Q = 0$) or with parent-independent mutation ($q_{ij}$ depends only on $j$ for $i \ne j$). No existence claim is made for other $Q$.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [The K-allele generator with parent-independent mutation](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](../../fleming-viot-processes/finite-type-fleming-viot-k-allele-wright-fisher.md)
- [Conditional polynomial-semigroup identity for martingale-problem solutions with triangular generators](conditional-polynomial-semigroup-identity-for-ma.md)
- [Semigroup-free uniqueness: conditional polynomial identities determine finite-dimensional laws](semigroup-free-uniqueness-conditional-polynomial.md)
- [Moment determinacy on compact subsets of Euclidean space](moment-determinacy-on-compact-subsets-of-r-d-sim.md)
- [Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems](../../../../../Probability/markov-chains/martingale-problems/from-one-time-marginal-uniqueness-to-fdd-uniquen.md)
- [K-allele transition kernel and canonical path measure on the simplex](../construction-of-the-neutral-wright-fisher-diffus/k-allele-transition-kernel-and-canonical-path-me.md)
- [The K-allele realization solves the K-allele martingale problem](k-allele-realization-solves-the-k-allele-marting.md)

## Sources

- S. N. Ethier, "A class of degenerate diffusion processes occurring in population genetics", *Communications on Pure and Applied Mathematics* 29(5):483–493, 1976, <https://doi.org/10.1002/cpa.3160290503> (background)
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 10, Section 2, <https://doi.org/10.1002/9780470316658> (background)
