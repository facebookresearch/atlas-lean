# Fleming's principal-eigenvalue criterion for clines without dominance

For one-locus migration–selection without dominance on a bounded habitat with sign-changing selection, Fleming characterized the stability of the monomorphic states by a principal eigenvalue and showed that a nontrivial stable cline exists when both monomorphic states are unstable.

Let $\Omega \subset \mathbb{R}^d$ be a bounded domain with smooth boundary, let $g \in L^\infty(\Omega)$ change sign with $\int_\Omega g\,dx < 0$, let $\lambda > 0$, and let $p(x,t) \in [0,1]$ solve $p_t = \Delta p + \lambda g(x)p(1-p)$ with $\partial_\nu p = 0$ on $\partial\Omega$. Let $\lambda^{*} > 0$ be the unique positive eigenvalue of $-\Delta\varphi = \lambda g\varphi$, $\partial_\nu\varphi = 0$, that has an eigenfunction $\varphi > 0$ on $\overline\Omega$.

**Theorem (Fleming, 1975).** Under the hypotheses above, $p \equiv 0$ is linearly stable for $\lambda < \lambda^{*}$ and linearly unstable for $\lambda > \lambda^{*}$, $p \equiv 1$ is linearly unstable for all $\lambda > 0$, and

$$
\lambda > \lambda^{*} \implies \text{there is a stable stationary cline } \hat p \text{ with } 0 < \hat p < 1 \text{ on } \overline\Omega.
$$

The case $\int g > 0$ follows by exchanging the alleles. Uniqueness and global attractivity of the cline, and the behaviour at $\lambda = \lambda^{*}$, are not part of this statement.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Migration–selection reaction–diffusion model and the indefinite-weight eigenvalue problem with positive eigenfunction.
2. Linear stability of the monomorphic states.
3. Existence of a stable cline for $\lambda > \lambda^{*}$ by sub- and supersolutions.

## Sources

- [W. H. Fleming, *A selection-migration model in population genetics*, J. Math. Biol. 2 (1975), 219–233](https://doi.org/10.1007/bf00277151)
