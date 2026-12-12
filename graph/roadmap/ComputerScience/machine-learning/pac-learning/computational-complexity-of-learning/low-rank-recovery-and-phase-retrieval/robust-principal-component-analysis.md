# Robust principal component analysis by principal component pursuit

A low-rank incoherent matrix corrupted by sparse errors on a random support is recovered exactly by principal component pursuit, which minimizes nuclear norm plus $\ell_1$ norm with weight $1/\sqrt{n}$.

Let $M = L_0 + S_0 \in \mathbb{R}^{n_1 \times n_2}$, $n_{(1)} = \max(n_1, n_2)$, $n_{(2)} = \min(n_1, n_2)$, where $L_0 = U\Sigma V^\top$ has rank $r$ and satisfies the incoherence conditions $\max_i\|U^\top e_i\|^2 \le \mu r/n_1$, $\max_i\|V^\top e_i\|^2 \le \mu r/n_2$ and $\|UV^\top\|_\infty \le \sqrt{\mu r/(n_1n_2)}$, and the support of $S_0$ is uniformly distributed among subsets of size $s$ (signs and values arbitrary). Principal component pursuit solves $\min\|L\|_* + \lambda\|S\|_1$ subject to $L + S = M$.

**Theorem (Candes-Li-Ma-Wright).** There are absolute constants $\rho_r, \rho_s > 0$ and $c$ such that, with $\lambda = 1/\sqrt{n_{(1)}}$, if

$$
r \le \rho_r\, n_{(2)}\,\mu^{-1}(\log n_{(1)})^{-2} \quad \text{and} \quad s \le \rho_s n_1n_2,
$$

then $(L_0, S_0)$ is the unique solution with probability at least $1 - c\,n_{(1)}^{-10}$.

## Expansion

Exact recovery is certified by a dual matrix $W$ in the orthogonal complement of the tangent space of $L_0$ such that $UV^\top + W$ equals $\lambda\operatorname{sign}(S_0)$ plus a small correction on $\Omega$ and has entries bounded by $\lambda$ off $\Omega$, with $\|W\| < 1/2$. The certificate is built by combining the golfing scheme for the low-rank part with a least-squares construction for the sparse signs, using the randomness of $\Omega$ and incoherence. A good expansion adds pages for the joint subgradient optimality conditions and the two-part dual certificate.

## Depends on

- [Nuclear norm](../../../../../Analysis/approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)
- [Near-optimal exact matrix completion via the golfing scheme](matrix-completion-golfing-scheme.md)

## Proof depends on

- [Near-optimal exact matrix completion via the golfing scheme](matrix-completion-golfing-scheme.md)
- [Duality of the spectral and nuclear norms](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md)

## Sources

- Emmanuel J. Candes, Xiaodong Li, Yi Ma, John Wright, *Robust principal component analysis?*, Journal of the ACM 58(3) (2011), Theorem 1.1 and Sections 2-3 (exact recovery by principal component pursuit). <https://doi.org/10.1145/1970392.1970395>
