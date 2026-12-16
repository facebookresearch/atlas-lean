# The Arakelov $(1,1)$-form

Let $X$ be a compact connected Riemann surface of [genus](../../jacobians-of-compact-riemann-surfaces/genus.md) $g \ge 1$. The form
$(\omega, \eta) \mapsto \frac{i}{2} \int_X \omega \wedge \overline{\eta}$ is a hermitian inner
product on the space $H^0(X, \Omega^1_X)$ of holomorphic differentials. For an orthonormal basis
$(\omega_1, \ldots, \omega_g)$, the form

$$\mu = \frac{i}{2g} \sum_{k=1}^g \omega_k \wedge \overline{\omega_k}$$

does not depend on the choice of orthonormal basis; it is a smooth positive real-valued
$(1,1)$-form, and $\int_X \mu = 1$.

The independence holds because two orthonormal bases differ by a unitary matrix, and $\int_X \mu =
\frac{1}{g} \sum_{k=1}^g (\omega_k, \omega_k) = 1$.

## Depends on

- [Genus of a compact Riemann surface](../../jacobians-of-compact-riemann-surfaces/genus.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

- Prove that $(\omega, \eta) \mapsto \frac{i}{2} \int_X \omega \wedge \overline{\eta}$ is a hermitian inner product on $H^0(X, \Omega^1_X)$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that $\dim H^0(X, \Omega^1_X) = g$ (used without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that $\mu$ does not depend on the choice of the orthonormal basis $(\omega_1, \ldots, \omega_g)$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that $\mu$ is a smooth positive real-valued $(1,1)$-form on $X$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).
- Prove that $\int_X \mu = 1$ (stated without proof in Javanpeykar, 2014, arXiv:1403.6404v1, Section 2.1).

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §2.1, pp. 93–94.
- R. de Jong, *Arakelov invariants of Riemann surfaces*, Doc. Math. 10 (2005), 311–329, <https://doi.org/10.4171/dm/190>, §1, p. 312, where the independence of the basis is "verified immediately".
- arXiv:1403.6404v1 (2014), read; published as A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140. The step locators follow the arXiv version.
