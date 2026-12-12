# Sylvester–Uhlmann uniqueness for the Schrödinger potential in $d \ge 3$

In dimension $d \ge 3$, two bounded potentials $q_1, q_2 \in L^\infty(\Omega)$ (for which $0$ is not a Dirichlet eigenvalue of $-\Delta + q_j$) having the same Schrödinger Dirichlet-to-Neumann map $\Lambda_{q_1} = \Lambda_{q_2}$ are equal almost everywhere in $\Omega$.

**Theorem (Sylvester–Uhlmann, 1987).** Let $d \ge 3$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $q_1, q_2 \in L^\infty(\Omega)$ be potentials such that $0$ is not a Dirichlet eigenvalue of $-\Delta + q_j$ on $H_0^1(\Omega)$ ($j = 1, 2$). If $\Lambda_{q_1} = \Lambda_{q_2}$, then $q_1 = q_2$ almost everywhere in $\Omega$.

**Proof.** Extend $q_1, q_2$ by $0$ outside $\Omega$. Fix any frequency $\xi \in \mathbb{R}^d$. Because $d \ge 3$, there exist two mutually orthogonal unit vectors $\eta_1, \eta_2 \in \mathbb{R}^d$ both orthogonal to $\xi$. For every sufficiently large real parameter $s > |\xi|/2$, set

$$
\zeta_1(s) := s \eta_1 + i\left(\sqrt{s^2 - \frac{|\xi|^2}{4}}\, \eta_2 - \frac{\xi}{2}\right), \qquad \zeta_2(s) := -s \eta_1 + i\left(-\sqrt{s^2 - \frac{|\xi|^2}{4}}\, \eta_2 - \frac{\xi}{2}\right).
$$

Then $\zeta_1(s) \cdot \zeta_1(s) = \zeta_2(s) \cdot \zeta_2(s) = 0$, $\zeta_1(s) + \zeta_2(s) = -i \xi$, and $|\zeta_j(s)| = \sqrt{2}\, s \to \infty$. Inserting the corresponding CGO solutions $v_j(x, \zeta_j(s)) = e^{x \cdot \zeta_j(s)}(1 + \psi_j(x, \zeta_j(s)))$ into the Schrödinger Alessandrini identity with $\Lambda_{q_1} = \Lambda_{q_2}$ gives

$$
0 = \int_\Omega (q_1 - q_2) e^{-i x \cdot \xi} \bigl(1 + \psi_1 + \psi_2 + \psi_1 \psi_2\bigr)\, dx.
$$

Because $\|\psi_j(\cdot, \zeta_j(s))\|_{L^2(\Omega)} = O(s^{-1}) \to 0$ as $s \to \infty$, letting $s \to \infty$ yields $\widehat{q_1 - q_2}(\xi) = \int_\Omega (q_1 - q_2)(x) e^{-i x \cdot \xi}\, dx = 0$ for every $\xi \in \mathbb{R}^d$, whence $q_1 = q_2$ a.e. by Fourier inversion.

## Depends on

- [Schrödinger Dirichlet-to-Neumann map and Alessandrini identity](schrodinger-dtn-map-and-alessandrini.md)
- [Existence and asymptotics of Sylvester–Uhlmann CGO solutions](complex-geometrical-optics-solutions.md)

## Proof depends on

- [Schrödinger Dirichlet-to-Neumann map and Alessandrini identity](schrodinger-dtn-map-and-alessandrini.md)
- [Existence and asymptotics of Sylvester–Uhlmann CGO solutions](complex-geometrical-optics-solutions.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 1, Theorem 0.2.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1, Theorem 3.2.
