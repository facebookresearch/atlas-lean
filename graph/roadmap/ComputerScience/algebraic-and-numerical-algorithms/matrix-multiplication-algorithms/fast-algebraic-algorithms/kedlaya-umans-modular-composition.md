# Kedlaya–Umans fast modular composition and factoring

Kedlaya and Umans compute modular composition of degree-$n$ polynomials over a finite field $\mathbb{F}_q$ in $n^{1+o(1)} \log^{1+o(1)} q$ bit operations, and thereby factor degree-$n$ polynomials over $\mathbb{F}_q$ in $O(n^{1.5+o(1)} \log^{1+o(1)} q + n^{1+o(1)} \log^{2+o(1)} q)$ bit operations.

**Theorem (Kedlaya and Umans, 2011).** Let $\mathbb{F}_q$ be a finite field with $q$ elements, represented in the standard way as $\mathbb{F}_p[y]/(E(y))$ for a prime $p$ and an irreducible $E$. *Modular composition* asks, given $f, g, h \in \mathbb{F}_q[x]$ with $h$ monic of degree $n \ge 1$ and $\deg f, \deg g < n$, for the polynomial $f(g(x)) \bmod h(x)$. There is an algorithm for modular composition using

$$
n^{1 + o(1)} \log^{1 + o(1)} q
$$

bit operations. As a consequence there is a randomized algorithm that, given a polynomial $f \in \mathbb{F}_q[x]$ of degree $n \ge 1$, always outputs its factorization into monic irreducible factors (with multiplicities, and the leading coefficient), using an expected number of

$$
O\big(n^{1.5 + o(1)} \log^{1 + o(1)} q + n^{1 + o(1)} \log^{2 + o(1)} q\big)
$$

bit operations.

## Expansion

Modular composition is reduced to multivariate multipoint evaluation: write $f$ in base $d$ with a multivariate polynomial $F(z_1, \dots, z_m)$ of degree less than $d$ in each variable, with $d^m \ge n$, so that $f(g) = F(g, g^d, \dots, g^{d^{m-1}})$; with $g_j = g^{d^j} \bmod h$, the univariate polynomial $F(g_0(x), \dots, g_{m-1}(x))$ has degree less than $mdn$, so evaluating $F$ at the points $(g_0(\alpha), \dots, g_{m-1}(\alpha))$ for that many points $\alpha$ of a suitable extension field, interpolating, and reducing modulo $h$ gives the composition. Multipoint evaluation of $F$ over $\mathbb{F}_q$ is done by lifting $F$ and the points to integers, reducing modulo many small primes (multimodular reduction, iterated a constant number of times), evaluating at all points of a small grid with multidimensional fast Fourier transforms, and recombining by the Chinese remainder theorem. Choosing $m$ slowly growing makes every overhead $n^{o(1)}$.

Factoring follows the von zur Gathen–Shoup and Kaltofen–Shoup framework (squarefree, distinct-degree and equal-degree factorization), whose bottleneck is the computation of the Frobenius powers $x^{q^i} \bmod f$ by repeated modular composition together with a baby-step giant-step strategy; plugging in the fast composition gives the stated bound, and the equal-degree step is randomized with correct output always.

Key unstated prerequisites needed before this node is ready for formalization:

- Fast univariate polynomial multiplication and division with remainder over $\mathbb{F}_q$ in $n^{1+o(1)}$ field operations.
- The reduction between modular composition and multivariate multipoint evaluation via the base-$d$ (Kronecker-type) substitution.
- Multimodular reduction: bounding the size of integer lifts and the primes needed, and recombination by the Chinese remainder theorem.
- The distinct-degree and equal-degree factorization algorithms based on Frobenius powers $x^{q^i} \bmod f$.

## Depends on

None.

## Proof depends on

- [Polynomial multiplication by evaluation and interpolation](../../fast-fourier-transform/polynomial-multiplication-by-evaluation-and.md)

## Sources

- K. S. Kedlaya and C. Umans, "Fast Polynomial Factorization and Modular Composition", SIAM Journal on Computing 40(6) (2011), 1767–1802, [https://doi.org/10.1137/08073408x](https://doi.org/10.1137/08073408x) (main results, as stated in the abstract: modular composition in $n^{1+o(1)} \log^{1+o(1)} q$ bit operations and the resulting factoring algorithm).
