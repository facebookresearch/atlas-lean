# Hayes-Keer-Herrmann-Mockros indentation solution for cartilage layers

Indenting a linear elastic layer bonded to a rigid base with a rigid flat punch gives force $P=4Gaw\,\kappa(a/h,\nu)/(1-\nu)$, where the thickness correction $\kappa$ solves a Fredholm integral equation and tends to $1$ for a half-space.

Let a homogeneous isotropic linear elastic layer of thickness $h>0$, shear modulus $G>0$ and Poisson ratio $\nu\in[0,\tfrac12)$ be bonded to a rigid substrate, and let a rigid frictionless plane-ended cylindrical indenter of radius $a>0$ be pressed into its free surface to depth $w>0$ under small strain.

**Theorem (Hayes, Keer, Herrmann and Mockros, 1972).** Under the hypotheses above the mixed boundary-value problem reduces, via Hankel transforms, to a Fredholm integral equation of the second kind with a unique solution, and the indentation force is

$$
P=\frac{4Gaw}{1-\nu}\,\kappa\Bigl(\frac ah,\nu\Bigr),
$$

where $\kappa$ is determined by that solution, satisfies $\kappa\ge1$, and tends to $1$ as $a/h\to0$.

## Depends on

None.

## Proof depends on

- [Hertz contact of two elastic spheres](../../../../Physics/elasticity-and-structures/hertzian-contact/hertz-contact-of-two-elastic-spheres.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Axisymmetric elasticity of a layer bonded to a rigid substrate via Hankel transforms
2. Mixed boundary conditions under a rigid indenter reduced to dual integral equations and then a Fredholm equation
3. Force-displacement relation with the thickness correction factor and its half-space limit

## Sources

- [W. C. Hayes, L. M. Keer, G. Herrmann and L. F. Mockros, *A mathematical analysis for indentation tests of articular cartilage*, J. Biomech. 5 (1972), 541-551](https://doi.org/10.1016/0021-9290(72)90010-3)
