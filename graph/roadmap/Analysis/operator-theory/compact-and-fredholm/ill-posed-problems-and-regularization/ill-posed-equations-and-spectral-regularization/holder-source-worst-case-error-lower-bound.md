# Minimax worst-case error lower bound on Hölder source sets

On the Hölder source set $\mathcal{X}_{\nu, E}$, the modulus of continuity of $T^\dagger$ satisfies $\omega(\delta, \mathcal{X}_{\nu, E}) \le E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)}$, and no reconstruction method can achieve a worst-case error smaller than $\omega(\delta, \mathcal{X}_{\nu, E})$.

**Theorem.** Let $T : H_1 \to H_2$ be a bounded linear operator between complex Hilbert spaces, and let $\nu > 0$, $E > 0$, and $\delta > 0$. Define the modulus of continuity on $\mathcal{X}_{\nu, E}$ by

$$
\omega(\delta, \mathcal{X}_{\nu, E}) := \sup \bigl\{ \|x\| : x \in \mathcal{X}_{\nu, E},\ \|T x\| \le \delta \bigr\}.
$$

1. **Interpolation bound:** for every $x = (T^* T)^\nu w \in \mathcal{X}_{\nu, E}$ with $\|w\| \le E$,

$$
\|x\| \le \|w\|^{1/(2\nu+1)} \|T x\|^{2\nu/(2\nu+1)} \le E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)},
$$

so $\omega(\delta, \mathcal{X}_{\nu, E}) \le E^{1/(2\nu+1)} \delta^{2\nu/(2\nu+1)}$, with equality whenever $(\delta / E)^{2/(2\nu+1)}$ lies in the spectrum $\sigma(T^* T)$.
2. **Minimax lower bound:** for every reconstruction map $R : H_2 \to H_1$ (linear or nonlinear),

$$
\sup_{x \in \mathcal{X}_{\nu, E}} \sup_{\|y^\delta - T x\| \le \delta} \|R(y^\delta) - x\| \ge \omega(\delta, \mathcal{X}_{\nu, E}).
$$

**Proof sketch.** By the spectral theorem for $T^* T$, writing $\mu_w$ for the scalar spectral measure of $w$, Hölder's inequality with exponents $p = (2\nu + 1)/(2\nu)$ and $q = 2\nu + 1$ gives

$$
\|x\|^2 = \int \lambda^{2\nu}\, d\mu_w(\lambda) \le \left(\int \lambda^{2\nu+1}\, d\mu_w(\lambda)\right)^{2\nu/(2\nu+1)} \left(\int d\mu_w(\lambda)\right)^{1/(2\nu+1)} = \|T x\|^{4\nu/(2\nu+1)} \|w\|^{2/(2\nu+1)}.
$$

Taking square roots gives (1). For (2), because $\mathcal{X}_{\nu, E}$ is symmetric around $0$, any $x \in \mathcal{X}_{\nu, E}$ with $\|T x\| \le \delta$ satisfies $\|0 - T(\pm x)\| \le \delta$, so by the triangle inequality $\max(\|R(0) - x\|, \|R(0) + x\|) \ge \|x\|$. Taking the supremum over such $x$ yields (2).

## Depends on

- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Moore–Penrose generalized inverse of a bounded linear operator](moore-penrose-generalized-inverse.md)

## Proof depends on

- [Hölder source conditions and range equivalence](holder-source-condition.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.2.
