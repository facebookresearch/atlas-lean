# Planar Euler elastica pendulum equation

Restricting a naturally straight, untwisted Kirchhoff rod free of distributed loads under axial end compression $P > 0$ to a fixed plane reduces the Kirchhoff moment balance to the exact nonlinear pendulum equation for the tangent angle $\theta(s)$.

**Theorem (Euler elastica).** Let $(\mathbf{r}, \mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3)$ be a $C^3$ naturally straight, isotropic Kirchhoff rod ($B > 0$, $C > 0$) free of distributed loads ($\mathbf{f} \equiv \mathbf{0}, \mathbf{l} \equiv \mathbf{0}$), lying in the $(x, z)$-plane with zero twist ($\tau \equiv 0$) and right-handed orthonormal director frame

$$
\mathbf{d}_1(s) = (\cos\theta(s), 0, -\sin\theta(s)), \qquad \mathbf{d}_2(s) = (0, 1, 0), \qquad \mathbf{d}_3(s) = (\sin\theta(s), 0, \cos\theta(s))
$$

for a $C^2$ tangent angle $\theta \colon [0, L] \to \mathbb{R}$ (satisfying $\mathbf{d}_1 \times \mathbf{d}_2 = \mathbf{d}_3$). Suppose the constant internal force is purely compressive along the $z$-axis: $\mathbf{n} = (0, 0, -P)$ with $P > 0$.

Then $\kappa_1 \equiv 0$, $\kappa_2(s) = \mathbf{d}_3'(s)\cdot\mathbf{d}_1(s) = \theta'(s)$, and the Kirchhoff moment balance reduces to the **Euler elastica equation**

$$
B \theta''(s) + P \sin\theta(s) = 0 \qquad \text{for all } s \in [0, L],
$$

with conserved first integral

$$
\frac{1}{2} B \bigl(\theta'(s)\bigr)^2 - P \cos\theta(s) = E_0 \qquad \text{for all } s \in [0, L].
$$

## Depends on

- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)
- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)

## Proof depends on

- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)
- [Kirchhoff rod static equilibrium equations](kirchhoff-rod-equilibrium-equations.md)

## Sources

- A. E. H. Love, *A Treatise on the Mathematical Theory of Elasticity*, 4th ed. (Cambridge University Press, 1927), Chapter XIX, Articles 262–263, [ISBN 978-1-107-61809-1](https://www.cambridge.org/9781107618091).
- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 4, Section 4.1, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Section 3.4, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
