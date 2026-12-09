# Exact uniaxial tension and simple shear responses of a Mooney–Rivlin solid

An incompressible Mooney–Rivlin solid with $C_1 > 0, C_2 \ge 0$ exhibits a strictly monotone uniaxial stress–stretch curve $\sigma_{11}(\lambda) = 2(\lambda^2 - \lambda^{-1})(C_1 + C_2\lambda^{-1})$ and a linear simple-shear response obeying Rivlin's universal Poynting normal-stress identity $\sigma_{11} - \sigma_{22} = \gamma \sigma_{12}$.

**Theorem (Rivlin).** Consider an incompressible Mooney–Rivlin hyperelastic solid with $C_1 > 0$, $C_2 \ge 0$, and Cauchy stress $\boldsymbol{\sigma} = -p\mathbf{I} + 2 C_1 \mathbf{B} - 2 C_2 \mathbf{B}^{-1}$.

**1. (Uniaxial extension/compression.)** Under homogeneous isochoric uniaxial stretch $\lambda > 0$, $\mathbf{F} = \operatorname{diag}(\lambda, \lambda^{-1/2}, \lambda^{-1/2})$, with traction-free lateral faces ($\sigma_{22} = \sigma_{33} = 0$), eliminating $p = 2 C_1 \lambda^{-1} - 2 C_2 \lambda$ yields the exact axial Cauchy stress

$$
\sigma_{11}(\lambda) = 2\left(\lambda^2 - \frac{1}{\lambda}\right)\left(C_1 + \frac{C_2}{\lambda}\right),
$$

which satisfies $\sigma_{11}(1) = 0$ and

$$
\sigma_{11}'(\lambda) = 2\left(2 C_1 \lambda + C_1 \lambda^{-2} + C_2 + 2 C_2 \lambda^{-3}\right) > 0
$$

for every $\lambda > 0$.

**2. (Simple shear and Rivlin's universal relation.)** Under homogeneous simple shear of amount $\gamma \in \mathbb{R}$, $\mathbf{F} = \mathbf{I} + \gamma \mathbf{e}_1 \otimes \mathbf{e}_2$ ($\det\mathbf{F} = 1$), the shear stress and first normal-stress difference satisfy

$$
\sigma_{12}(\gamma) = 2(C_1 + C_2)\gamma, \qquad \sigma_{11}(\gamma) - \sigma_{22}(\gamma) = 2(C_1 + C_2)\gamma^2 = \gamma\, \sigma_{12}(\gamma).
$$

In particular, the normal-stress difference $\sigma_{11} - \sigma_{22} = \gamma \sigma_{12}$ is independent of the material parameters (the Poynting universal relation for isotropic incompressible hyperelasticity).

## Depends on

- [Mooney–Rivlin incompressible hyperelastic strain-energy function](mooney-rivlin-incompressible-hyperelastic-strain-energy.md)
- [Hyperelastic material](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)

## Proof depends on

- [Mooney–Rivlin incompressible hyperelastic strain-energy function](mooney-rivlin-incompressible-hyperelastic-strain-energy.md)
- [Hyperelastic material](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)

## Sources

- R. S. Rivlin, "Large elastic deformations of isotropic materials. IV. Further developments of the general theory", *Philosophical Transactions of the Royal Society of London A* 241 (1948), 379–397, Section 5, [doi:10.1098/rsta.1948.0024](https://doi.org/10.1098/rsta.1948.0024).
- R. W. Ogden, *Non-Linear Elastic Deformations* (Dover, 1997), Chapter 4, Section 4.3, [ISBN 978-0-486-69648-5](https://store.doverpublications.com/products/9780486696485).
- G. A. Holzapfel, *Nonlinear Solid Mechanics: A Continuum Approach for Engineering* (Wiley, 2000), Chapter 6, Section 6.5, [ISBN 978-0-471-82319-3](https://www.wiley.com/en-us/Nonlinear+Solid+Mechanics%3A+A+Continuum+Approach+for+Engineering-p-9780471823193).
