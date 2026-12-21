# Optimal convergence rates for spectral filter regularization

A spectral filter regularization method achieving filter qualification at exponent $\nu > 0$ attains the minimax-optimal convergence rate $O(E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)})$ on the Hölder source set $\mathcal{X}_{\nu, E}$ under the a priori choice $\alpha(\delta) \asymp (\delta / E)^{2/(2\nu+1)}$.

**Theorem.** Let $T : H_1 \to H_2$ be a nonzero bounded linear operator between complex Hilbert spaces, and let $(g_\alpha)_{\alpha > 0}$ be a [spectral filter family](spectral-filter-regularization.md) with stability constant $\gamma > 0$. Fix $\nu > 0$ and assume there exists a constant $\omega_\nu < \infty$ independent of $\alpha > 0$ such that

$$
\sup_{\lambda \in (0, \|T\|^2]} \lambda^\nu |r_\alpha(\lambda)| \le \omega_\nu \alpha^\nu \qquad (\alpha > 0)
$$

(which holds automatically for every $0 < \nu < \nu_0$, and at $\nu = \nu_0$ when the qualification supremum is attained). Let $E > 0$, $\delta > 0$, $x^\dagger \in \mathcal{X}_{\nu, E}$, and $\|y^\delta - T x^\dagger\| \le \delta$.

1. For every $\alpha > 0$, the total error satisfies

$$
\|R_\alpha y^\delta - x^\dagger\| \le \gamma \frac{\delta}{\sqrt{\alpha}} + \omega_\nu \alpha^\nu E.
$$

2. Choosing $\alpha(\delta) = c (\delta / E)^{2/(2\nu+1)}$ for any fixed $c > 0$ yields the order-optimal rate

$$
\|R_{\alpha(\delta)} y^\delta - x^\dagger\| \le \bigl(\gamma c^{-1/2} + \omega_\nu c^\nu\bigr) E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)}.
$$

**Proof.** Write $R_\alpha y^\delta - x^\dagger = R_\alpha(y^\delta - T x^\dagger) + (R_\alpha T - I) x^\dagger$. For the noise error, $\|R_\alpha\|^2 = \|R_\alpha R_\alpha^*\| = \|g_\alpha(T^* T)^2 T^* T\| \le \sup_{\lambda \in (0, \|T\|^2]} \lambda g_\alpha(\lambda)^2 \le \gamma^2 / \alpha$, so $\|R_\alpha(y^\delta - T x^\dagger)\| \le \gamma \delta / \sqrt{\alpha}$. For the bias error, writing $x^\dagger = (T^* T)^\nu w$ with $\|w\| \le E$, we have $(I - R_\alpha T) x^\dagger = r_\alpha(T^* T) (T^* T)^\nu w$, whose norm is at most $\sup_\lambda |r_\alpha(\lambda)| \lambda^\nu \|w\| \le \omega_\nu \alpha^\nu E$. Substituting $\alpha = c(\delta / E)^{2/(2\nu+1)}$ equalizes the powers of $\delta$ and $E$ to give (2).

## Depends on

- [Spectral filter regularization and qualification](spectral-filter-regularization.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Minimax worst-case error lower bound on Hölder source sets](holder-source-worst-case-error-lower-bound.md)

## Proof depends on

- [Spectral filter regularization and qualification](spectral-filter-regularization.md)
- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 4.2.
