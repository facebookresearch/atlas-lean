# Kirkwood-Buff Mechanical Formula for Surface Tension

The surface tension of a planar liquid-vapor interface equals the integrated difference between the normal and tangential pressures, and for pair potentials it is an explicit integral of $\phi'(r)$ against the two-body density across the interface.

Consider a classical one-component fluid at temperature $T>0$ with a central pair potential $\phi\in C^1((0,\infty))$, in a planar two-phase equilibrium state whose one- and two-body densities $\rho^{(1)}(z)$ and $\rho^{(2)}(\mathbf{r}_1,\mathbf{r}_2)$ are invariant under translations in $x,y$ and rotations about the $z$ axis, so that $\rho^{(2)}$ depends only on $z_1$ and $\mathbf{r}_{12}=\mathbf{r}_2-\mathbf{r}_1$, with $r_{12}=\lvert\mathbf{r}_{12}\rvert$ and $z_{12}=z_2-z_1$. Let $p_N$ and $p_T(z)$ be the normal and tangential components of the Irving-Kirkwood pressure tensor. Assume mechanical equilibrium ($p_N$ constant, equal to the bulk pressure $p$ of both phases), that the bulk two-body densities are approached as $z_1\to\pm\infty$ fast enough that the integrals below converge absolutely, and that $\int_0^\infty r^4\lvert\phi'(r)\rvert\sup_{z_1}\lvert\rho^{(2)}\rvert\,dr<\infty$ locally in $z_1$. Then the surface tension, defined as the derivative of the Helmholtz free energy with respect to interfacial area at fixed particle number, volume and temperature, satisfies

$$
\gamma=\int_{-\infty}^{\infty}\left(p_N-p_T(z)\right)dz,
$$

and

$$
\gamma=\frac{1}{2}\int_{-\infty}^{\infty}dz_1\int_{\mathbb{R}^3}\frac{r_{12}^2-3z_{12}^2}{2r_{12}}\,\phi'(r_{12})\,\rho^{(2)}(z_1,\mathbf{r}_{12})\,d\mathbf{r}_{12}.
$$

## Context

The Kirkwood-Buff formula is the standard mechanical route to surface tension in molecular simulation and density-functional theory, and it ties the macroscopic tension to the microscopic anisotropy of intermolecular forces at the interface.

## Depends on

None.

## Proof depends on

None.

## Expansion

Kirkwood and Buff obtain the result by an affine deformation that stretches the system laterally by $1+\epsilon$ and compresses it normally by $(1+\epsilon)^{-2}$ at fixed volume; differentiating the canonical free energy at $\epsilon=0$ gives the virial expression above. Alternatively, the Irving-Kirkwood tensor $p_{\alpha\beta}=kT\rho^{(1)}\delta_{\alpha\beta}-\frac12\int\frac{r_\alpha r_\beta}{r}\phi'(r)\int_0^1\rho^{(2)}\,d\lambda\,d\mathbf{r}$ integrated over $z$ removes the contour parameter, and the rotational average $x_{12}^2\mapsto(r_{12}^2-z_{12}^2)/2$ gives the factor $(r_{12}^2-3z_{12}^2)/(2r_{12})$. Prerequisites are the canonical ensemble with differentiable dependence on box shape, the virial theorem for anisotropic deformations, the Irving-Kirkwood pressure tensor, and the existence of a translation-invariant planar coexistence state with fast approach to bulk.

## Sources

- J. G. Kirkwood and F. P. Buff, The statistical mechanical theory of surface tension, J. Chem. Phys. 17 (1949) 338-343. [doi:10.1063/1.1747248](https://doi.org/10.1063/1.1747248)
