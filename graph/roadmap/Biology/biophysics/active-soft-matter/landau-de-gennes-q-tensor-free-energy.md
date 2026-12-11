# Landau–de Gennes Q-tensor free energy for nematic liquid crystals

The Landau–de Gennes theory describes nematic order through a symmetric, traceless $3 \times 3$ tensor field $\mathbf{Q}$ that respects head–tail symmetry, captures biaxial states and half-integer defect cores, and reduces in the uniaxial limit to $\mathbf{Q} = S(\mathbf{n}\otimes\mathbf{n} - \frac{1}{3}\mathbf{I})$.

**Definition.** Let $\mathcal{S}_0^3 = \{\mathbf{Q} \in \mathbb{R}^{3\times 3} : \mathbf{Q}^{\mathsf{T}} = \mathbf{Q},\, \operatorname{tr}\mathbf{Q} = 0\}$ denote the five-dimensional space of symmetric traceless $3 \times 3$ matrices. A tensor $\mathbf{Q} \in \mathcal{S}_0^3$ is **uniaxial** if it has two equal non-zero eigenvalues, in which case it takes the form

$$
\mathbf{Q} = S\left(\mathbf{n} \otimes \mathbf{n} - \frac{1}{3}\mathbf{I}\right)
$$

for a scalar order parameter $S \in \mathbb{R} \setminus \{0\}$ and unit director $\mathbf{n} \in S^2$ (invariant under $\mathbf{n} \mapsto -\mathbf{n}$). Fix thermodynamic bulk coefficients $a \in \mathbb{R}$, $b > 0$, $c > 0$ and elastic constant $L > 0$. On an open domain $\Omega \subset \mathbb{R}^3$, the one-constant **Landau–de Gennes free-energy functional** for $\mathbf{Q} \in W^{1,2}(\Omega; \mathcal{S}_0^3)$ is $\mathcal{F}_{\mathrm{LdG}}[\mathbf{Q}] = \int_\Omega \bigl(f_{\mathrm{bulk}}(\mathbf{Q}) + f_{\mathrm{el}}(\nabla\mathbf{Q})\bigr)\, d^3 x$, where

$$
f_{\mathrm{bulk}}(\mathbf{Q}) = \frac{a}{2}\operatorname{tr}(\mathbf{Q}^2) - \frac{b}{3}\operatorname{tr}(\mathbf{Q}^3) + \frac{c}{4}\bigl(\operatorname{tr}(\mathbf{Q}^2)\bigr)^2, \qquad f_{\mathrm{el}}(\nabla\mathbf{Q}) = \frac{L}{2} |\nabla\mathbf{Q}|^2 = \frac{L}{2} \sum_{i,j,k=1}^3 (\partial_k Q_{ij})^2.
$$

## Depends on

- [Frank–Oseen elastic free energy of a nematic liquid crystal](frank-oseen-nematic-elastic-free-energy.md)

## Proof depends on

None.

## Sources

- P.-G. de Gennes and J. Prost, *The Physics of Liquid Crystals*, 2nd ed. (Oxford University Press, 1993), Chapter 2, Section 2.3, [ISBN 978-0-19-851785-6](https://global.oup.com/academic/product/the-physics-of-liquid-crystals-9780198517856).
- A. Majumdar and A. Zarnescu, "Landau–De Gennes theory of nematic liquid crystals: the Oseen–Frank limit and beyond", *Archive for Rational Mechanics and Analysis* 196 (2010), 227–280, Section 2, [doi:10.1007/s00205-009-0249-2](https://doi.org/10.1007/s00205-009-0249-2).
