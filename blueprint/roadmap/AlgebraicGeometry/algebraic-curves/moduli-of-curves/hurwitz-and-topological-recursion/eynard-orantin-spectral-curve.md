# Eynard–Orantin spectral curve

An Eynard–Orantin spectral curve is a quadruple $(\Sigma, x, y, B)$ consisting of a Riemann surface $\Sigma$, meromorphic functions $x, y$ with simple ramification of $x$ where $dy \ne 0$, and a symmetric fundamental bidifferential $B = \omega_{0,2}$ with a normalized double pole on the diagonal.

Formally, a **(regular) Eynard–Orantin spectral curve** consists of:

1. a Riemann surface $\Sigma$ (not necessarily compact or connected);
2. two meromorphic functions $x, y \colon \Sigma \to \mathbb{P}^1$ (more generally, $dx$ and $dy$ meromorphic $1$-forms) such that the ramification locus $\mathcal{R} := \{a \in \Sigma : dx(a) = 0\}$ is finite, every $a \in \mathcal{R}$ is a simple zero of $dx$ (so locally $x(z) - x(a) \sim \zeta^2$ in a local coordinate $\zeta$ near $a$), and $dy(a) \ne 0$ (regularity, ensuring $(y(z) - y(\sigma_a(z)))\,dx(z)$ has a double zero at $z = a$);
3. near each ramification point $a \in \mathcal{R}$, the unique nontrivial local holomorphic **Galois involution** $\sigma_a \colon U_a \to U_a$ satisfying $x(\sigma_a(z)) = x(z)$ and $\sigma_a(a) = a$;
4. a symmetric meromorphic bidifferential $B(z_1, z_2) = \omega_{0,2}(z_1, z_2) \in H^0(\Sigma \times \Sigma, K_\Sigma \boxtimes K_\Sigma(2\Delta))$ holomorphic away from the diagonal $\Delta \subset \Sigma \times \Sigma$ with local expansion

$$B(z_1, z_2) = \left( \frac{1}{(z_1 - z_2)^2} + O(1) \right) dz_1 \, dz_2 \qquad (z_1 \to z_2).$$

On $\Sigma = \mathbb{P}^1$, the canonical choice is $B(z_1, z_2) = \frac{dz_1 \, dz_2}{(z_1 - z_2)^2}$.

## Expansion

Statement prerequisites:

- [Genus of a compact Riemann surface](../../jacobians-of-compact-riemann-surfaces/genus.md)

Proof prerequisites:

- [Genus of a compact Riemann surface](../../jacobians-of-compact-riemann-surfaces/genus.md)

## Sources

- B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*, Commun. Number Theory Phys. 1 (2007), §4.1, Definition 4.1, pp. 347–452, [https://doi.org/10.4310/CNTP.2007.v1.n2.a4](https://doi.org/10.4310/CNTP.2007.v1.n2.a4).
- B. Eynard, *Counting Surfaces*, Progress in Mathematical Physics 70, Birkhäuser, 2016, Chapter 5, §5.1, pp. 187–196, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
