# Classical Föppl–von Kármán nonlinear plate equations

The classical Föppl–von Kármán equations couple the transverse deflection $w$ and Airy stress potential $\Phi$ of a thin isotropic elastic plate undergoing moderately large deflections where bending and geometric in-plane stretching are of comparable order.

**Definition.** Let $\omega \subset \mathbb{R}^2$ be a bounded open midplane domain of a homogeneous isotropic plate with constant thickness $h > 0$, Young's modulus $Y > 0$, Poisson's ratio $\nu \in (-1, 1/2)$, and flexural rigidity

$$
D = \frac{Y h^3}{12(1 - \nu^2)} > 0,
$$

loaded by a transverse pressure $q \colon \omega \to \mathbb{R}$. The **classical Föppl–von Kármán equations** for the transverse deflection $w \in C^4(\omega; \mathbb{R})$ and Airy stress potential $\Phi \in C^4(\omega; \mathbb{R})$ (where the in-plane stress resultant is $N_{\alpha\beta} = h \sigma_{\alpha\beta}(\Phi)$) are the coupled fourth-order nonlinear PDE system

$$
D \Delta^2 w - h [\Phi, w] = q,
$$

$$
\frac{1}{Y} \Delta^2 \Phi = -\frac{1}{2} [w, w] = -\det D^2 w,
$$

where $\Delta^2 = (\partial_x^2 + \partial_y^2)^2$ is the planar biharmonic operator and $[\cdot, \cdot]$ is the Monge–Ampère bracket. Because $Y > 0$ and $|\nu| < 1$, the denominator $1 - \nu^2 > 0$ never vanishes and both $D > 0$ and $1/Y > 0$ are strictly positive and finite.

## Depends on

- [Monge–Ampère bracket and Airy stress potential](monge-ampere-bracket-and-airy-stress-function.md)
- [Bulk and shear moduli from Young's modulus and Poisson's ratio](../../isotropic-elastic-energy/bulk-and-shear-moduli-from-young-s-modulus-and-poisson-s-ratio.md)

## Proof depends on

None.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 14, Eqs. (14.5)–(14.7), [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Chapter 5, Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
