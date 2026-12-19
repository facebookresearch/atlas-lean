# Frank–Oseen elastic free energy of a nematic liquid crystal

The Frank–Oseen continuum energy penalizes spatial distortions of a unit nematic director field $\mathbf{n} \colon \Omega \to S^2$ through four quadratic first-order invariants corresponding to splay, twist, bend, and saddle-splay deformations.

**Definition.** Let $\Omega \subset \mathbb{R}^3$ be an open domain and let $\mathbf{n} \in C^1(\Omega; S^2)$ be a unit vector field ($|\mathbf{n}(x)| = 1$ for all $x \in \Omega$) representing local nematic orientation (with head–tail symmetry $\mathbf{n} \sim -\mathbf{n}$). Given real **Frank elastic constants** $K_1, K_2, K_3, K_{24} \in \mathbb{R}$ (splay, twist, bend, and saddle-splay moduli), the **Frank–Oseen distortion free-energy density** is the quadratic form in $\nabla\mathbf{n}$ defined by

$$
f_{\mathrm{FO}}(\mathbf{n}, \nabla\mathbf{n}) = \frac{1}{2} K_1 (\nabla\cdot\mathbf{n})^2 + \frac{1}{2} K_2 \bigl(\mathbf{n}\cdot(\nabla\times\mathbf{n})\bigr)^2 + \frac{1}{2} K_3 |\mathbf{n}\times(\nabla\times\mathbf{n})|^2 + \frac{1}{2}(K_2 + K_{24})\Bigl(\operatorname{tr}\bigl((\nabla\mathbf{n})^2\bigr) - (\nabla\cdot\mathbf{n})^2\Bigr),
$$

and the total Frank–Oseen free energy is $\mathcal{F}_{\mathrm{FO}}[\mathbf{n}] = \int_\Omega f_{\mathrm{FO}}(\mathbf{n}, \nabla\mathbf{n})\, d^3 x$. For any $C^2$ unit vector field $\mathbf{n}$, the saddle-splay quadratic invariant satisfies the null-Lagrangian divergence identity

$$
\operatorname{tr}\bigl((\nabla\mathbf{n})^2\bigr) - (\nabla\cdot\mathbf{n})^2 = \nabla\cdot\bigl((\mathbf{n}\cdot\nabla)\mathbf{n} - (\nabla\cdot\mathbf{n})\mathbf{n}\bigr).
$$

In the **one-constant approximation** ($K_1 = K_2 = K_3 = K > 0$ and $K_{24} = 0$), the density simplifies to $f_{\mathrm{FO}}(\mathbf{n}, \nabla\mathbf{n}) = \frac{1}{2} K |\nabla\mathbf{n}|^2$.

## Depends on

- [Bending Hamiltonian and persistence length of the worm-like chain](../../macromolecular-physics/polymer-chain-models/worm-like-chain-bending-hamiltonian-and-persistence-length.md)

## Proof depends on

None.

## Sources

- F. C. Frank, "I. Liquid crystals. On the theory of liquid crystals", *Discussions of the Faraday Society* 25 (1958), 19–28, [doi:10.1039/DF9582500019](https://doi.org/10.1039/DF9582500019).
- P.-G. de Gennes and J. Prost, *The Physics of Liquid Crystals*, 2nd ed. (Oxford University Press, 1993), Chapter 3, Section 3.1, Eq. (3.5), [ISBN 978-0-19-851785-6](https://global.oup.com/academic/product/the-physics-of-liquid-crystals-9780198517856).
