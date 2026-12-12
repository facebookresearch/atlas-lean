# Poincaré–Wavre barotropic planetary rotation theorem

For a fluid in steady differential rotation about an axis, rotation on cylinders, a potential for the effective gravity, and coincidence of isobaric and isopycnic surfaces are equivalent.

## Statement

Let $D\subset\mathbb{R}^3$ be a connected open set invariant under rotations about the $z$-axis such that every line parallel to the $z$-axis meets $D$ in an interval or not at all (for example an axisymmetric ellipsoid), with cylindrical coordinates $(s,\phi,z)$ and unit vectors $\mathbf{e}_s,\mathbf{e}_\phi$. Let a fluid in $D$ have density $\rho\in{C^1(D)}$ with $\rho\gt0$, pressure $p\in{C^1(D)}$, and velocity $\mathbf{v}=\omega(s,z)\,s\,\mathbf{e}_\phi$ with $\omega\in{C^1}$, and let it be subject to a body force $-\nabla\Phi$ with $\Phi\in{C^2(D)}$ (for example its own Newtonian gravity). Assume the steady Euler equation

$$
-\omega^2s\,\mathbf{e}_s = -\frac{1}{\rho}\nabla p - \nabla\Phi \quad \text{in } D,
$$

and define the effective gravity $\mathbf{g}_{\mathrm{eff}}=-\nabla\Phi+\omega^2s\,\mathbf{e}_s$, so that $\nabla{p}=\rho\,\mathbf{g}_{\mathrm{eff}}$. Then the following are equivalent:

1. $\omega^2$ depends on $s$ only: $\partial(\omega^2)/\partial{z}=0$ in $D$ (rotation on cylinders);
2. $\mathbf{g}_{\mathrm{eff}}=-\nabla{U}$ for some $U\in{C^1(D)}$;
3. $\nabla\times\mathbf{g}_{\mathrm{eff}}=0$ in $D$;
4. $\mathbf{g}_{\mathrm{eff}}$ is normal to the level surfaces of $\rho$: $\nabla\rho\times\mathbf{g}_{\mathrm{eff}}=0$ in $D$;
5. the isobaric and isopycnic surfaces coincide: $\nabla\rho\times\nabla{p}=0$ in $D$.

In that case $\omega^2=F(s)$ for a function $F$ on the interval $I$ of values of $s$ attained in $D$, and for any $s_0\in I$ one may take

$$
U = \Phi - \int_{s_0}^s F(\sigma)\,\sigma\,d\sigma,
$$

and wherever $\nabla{p}\ne0$ the level surfaces of $U$, $p$ and $\rho$ coincide locally. In particular, a rigidly rotating fluid planet is barotropic in this sense, and a barotropic fluid planet in steady rotation rotates on cylinders.

## Depends on

- [Shell theorem](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Proof depends on

None.

## Sources

- H. Poincaré, *Figures d'équilibre d'une masse fluide*, Naud, Paris, 1902.
- R. Wavre, *Figures planétaires et géodésie*, Gauthier-Villars, Paris, 1932.
- J.-L. Tassoul, *Theory of Rotating Stars*, Princeton University Press, 1978.
