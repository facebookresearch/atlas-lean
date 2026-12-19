# Poincaré–Wavre barotropic planetary rotation theorem

Wavre (1932, Ch. II, §§19-20, pp. 29-33) states that, for a fluid in steady differential rotation about an axis, rotation on cylinders, a potential for the effective gravity, and coincidence of isobaric and isopycnic surfaces are equivalent.

Let $D\subset\mathbb{R}^3$ be a connected open set invariant under rotations about the $z$-axis such that every line parallel to the $z$-axis meets $D$ in an interval or not at all (for example an axisymmetric ellipsoid), with cylindrical coordinates $(s,\phi,z)$ and unit vectors $\mathbf{e}_s,\mathbf{e}_\phi$. Let a fluid in $D$ have density $\rho\in{C^1(D)}$ with $\rho\gt0$, pressure $p\in{C^1(D)}$, and velocity $\mathbf{v}=\omega(s,z)\,s\,\mathbf{e}_\phi$ with $\omega\in{C^1}$, and let it be subject to a body force $-\nabla\Phi$ with $\Phi\in{C^2(D)}$ (for example its own Newtonian gravity). Assume the steady Euler equation

$$
-\omega^2s\,\mathbf{e}_s = -\frac{1}{\rho}\nabla p - \nabla\Phi \quad \text{in } D,
$$

and define the effective gravity $\mathbf{g}_{\mathrm{eff}}=-\nabla\Phi+\omega^2s\,\mathbf{e}_s$, so that $\nabla{p}=\rho\,\mathbf{g}_{\mathrm{eff}}$. Wavre (1932, Ch. II, §19, pp. 29-31) states that then the following are equivalent:

1. $\omega^2$ depends on $s$ only: $\partial(\omega^2)/\partial{z}=0$ in $D$ (rotation on cylinders);

2. $\mathbf{g}_{\mathrm{eff}}=-\nabla{U}$ for some $U\in{C^1(D)}$;

3. $\nabla\times\mathbf{g}_{\mathrm{eff}}=0$ in $D$;

4. $\mathbf{g}_{\mathrm{eff}}$ is normal to the level surfaces of $\rho$: $\nabla\rho\times\mathbf{g}_{\mathrm{eff}}=0$ in $D$;

5. the isobaric and isopycnic surfaces coincide: $\nabla\rho\times\nabla{p}=0$ in $D$.

Wavre (1932, Ch. II, §20, pp. 31-33) states that in that case $\omega^2=F(s)$ for a function $F$ on the interval $I$ of values of $s$ attained in $D$, and for any $s_0\in I$ one may take

$$
U = \Phi - \int_{s_0}^s F(\sigma)\,\sigma\,d\sigma,
$$

and wherever $\nabla{p}\ne0$ the level surfaces of $U$, $p$ and $\rho$ coincide locally. In particular, a rigidly rotating fluid planet is barotropic in this sense, and a barotropic fluid planet in steady rotation rotates on cylinders.

## Expansion

Following Wavre (1932, Ch. II, §§19-20), break this node into planned pages for:

- the identity $\nabla\times\mathbf{g}_{\mathrm{eff}}=s\,\partial_z(\omega^2)\,\mathbf{e}_\phi$ in cylindrical coordinates, which gives the equivalence of items 1 and 3 (proof prerequisite);
- the fact that, on $D$, $\partial_z(\omega^2)=0$ makes $\omega^2$ a function $F(s)$, because each vertical line meets $D$ in an interval, and the primitive $U$ above, which gives item 2 from item 1 (proof prerequisite);
- the identity $\rho\,\nabla\times\mathbf{g}_{\mathrm{eff}}=\mathbf{g}_{\mathrm{eff}}\times\nabla\rho$, from $\nabla\times(\rho\,\mathbf{g}_{\mathrm{eff}})=\nabla\times\nabla{p}=0$, which gives the equivalence of items 3 and 4, and the equivalence of items 4 and 5 from $\nabla{p}=\rho\,\mathbf{g}_{\mathrm{eff}}$ with $\rho\gt0$ (proof prerequisites).

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Wavre, *Figures planétaires et géodésie*, Gauthier-Villars, Paris, 1932, Ch. II, §19 (equivalence of propositions 1° to 4°), pp. 29-31, and §20 ("Les rotations permanentes"), pp. 31-33 (not read; unverified).
