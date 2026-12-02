# Critical nucleus radius and homogeneous nucleation barrier

In the [spherical capillarity model](spherical-capillarity-free-energy.md), at fixed temperature and pressure with a homogeneous host, constant isotropic interfacial energy $\gamma>0$, constant bulk free-energy change per volume $\Delta G_v<0$, and no strain or compositional-depletion corrections, the free energy

$$
W(r)=\frac{4\pi r^3}{3}\,\Delta G_v+4\pi r^2\gamma,\qquad r\ge0,
$$

is strictly increasing on $[0,r^{*}]$ and strictly decreasing on $[r^{*},\infty)$, where $r^{*}=-2\gamma/\Delta G_v>0$. It has exactly one maximum on $[0,\infty)$, at $r=r^{*}$, with value $W^{*}=W(r^{*})=16\pi\gamma^3/(3\Delta G_v^2)>0$. This is an energy barrier, not a nucleation rate.

## Setting

Work in the model of [Spherical capillarity free energy of a nucleus](spherical-capillarity-free-energy.md). Temperature and pressure are fixed. The host phase is homogeneous and the interface is isotropic. There is no strain correction and no compositional-depletion correction. The two constant coefficients are:

- $\Delta G_v$, the change in bulk free energy per unit volume of nucleus formed, with $\Delta G_v<0$;
- $\gamma$, the interfacial free energy per unit area of nucleus surface, with $\gamma>0$.

The free energy of a spherical nucleus of radius $r$ is

$$
W(r)=\frac{4\pi r^{3}}{3}\,\Delta G_v+4\pi r^{2}\gamma,\qquad r\ge 0.
$$

The radius is measured in a length unit $L$. $\Delta G_v$ has units of energy per $L^{3}$ and $\gamma$ has units of energy per $L^{2}$, so $W$ is an energy.

## Statement

Assume $\gamma>0$ and $\Delta G_v<0$, and define

$$
r^{*}=-\frac{2\gamma}{\Delta G_v}.
$$

Thus $r^{*}>0$. Differentiating the polynomial (using the right derivative at $r=0$) gives

$$
W'(r)=4\pi r\,\bigl(r\,\Delta G_v+2\gamma\bigr).
$$

The derivative is positive for $0<r<r^{*}$ and negative for $r>r^{*}$. Therefore $W$ is strictly increasing on $[0,r^{*}]$ and strictly decreasing on $[r^{*},\infty)$. It attains its unique maximum on $[0,\infty)$ at $r=r^{*}$: $W(r)<W(r^{*})$ for every $r\ge0$ with $r\ne r^{*}$.

The maximum value is

$$
W^{*}=W(r^{*})=\frac{16\pi\gamma^{3}}{3\,\Delta G_v^{2}}>0.
$$

The denominator $3\Delta G_v^{2}$ is positive because $\Delta G_v\ne0$.

## Proof

**Positivity of $r^{*}$.** The numerator $2\gamma$ is positive and the denominator $\Delta G_v$ is negative. So $2\gamma/\Delta G_v<0$, and therefore $r^{*}>0$.

**Derivative.** $W$ is a polynomial in $r$. Differentiating term by term gives

$$
W'(r)=4\pi r^{2}\,\Delta G_v+8\pi r\gamma=4\pi r\,\bigl(r\,\Delta G_v+2\gamma\bigr).
$$

**Sign of the derivative.** Write $g(r)=r\,\Delta G_v+2\gamma$. Since $\Delta G_v<0$, $g$ is strictly decreasing in $r$. At the critical radius,

$$
g(r^{*})=-\frac{2\gamma}{\Delta G_v}\,\Delta G_v+2\gamma=0.
$$

Hence $g(r)>0$ for $r<r^{*}$ and $g(r)<0$ for $r>r^{*}$. For $r>0$ the factor $4\pi r$ is positive. So $W'(r)$ has the sign of $g(r)$: it is positive on $(0,r^{*})$ and negative on $(r^{*},\infty)$.

**Monotonicity and the unique maximum.** $W$ is continuous on $[0,\infty)$ and differentiable on $(0,\infty)$.

- On $(0,r^{*})$ the derivative is positive. By the mean value theorem, $W$ is strictly increasing on $[0,r^{*}]$, so $W(r)<W(r^{*})$ for $0\le r<r^{*}$.
- On $(r^{*},\infty)$ the derivative is negative. So $W$ is strictly decreasing on $[r^{*},\infty)$, and $W(r)<W(r^{*})$ for $r>r^{*}$.

Thus $r^{*}$ is the unique maximizer of $W$ on $[0,\infty)$. The endpoint $r=0$ is not a maximizer, since $W(0)=0<W(r^{*})$ by the computation below.

**Barrier value.** Substitute $r^{*}=-2\gamma/\Delta G_v$, using $(r^{*})^{2}=4\gamma^{2}/\Delta G_v^{2}$ and $(r^{*})^{3}=-8\gamma^{3}/\Delta G_v^{3}$:

$$
W(r^{*})=\frac{4\pi}{3}\cdot\Bigl(-\frac{8\gamma^{3}}{\Delta G_v^{3}}\Bigr)\Delta G_v+4\pi\cdot\frac{4\gamma^{2}}{\Delta G_v^{2}}\,\gamma=-\frac{32\pi\gamma^{3}}{3\,\Delta G_v^{2}}+\frac{48\pi\gamma^{3}}{3\,\Delta G_v^{2}}=\frac{16\pi\gamma^{3}}{3\,\Delta G_v^{2}}.
$$

Since $\gamma^{3}>0$ and $\Delta G_v^{2}>0$, this value is positive. $\blacksquare$

## Scope and conventions

- This is a statement about the model free-energy function $W$ only. It is an energy barrier, not a nucleation rate.
- It does not show that a nucleus forms or that kinetic growth occurs.
- It says nothing about how $\Delta G_v$ or $\gamma$ depend on temperature. The source's later remarks on temperature dependence and rates are intentionally not included.
- The source writes the interfacial energy as $\gamma$ in the expression for $W$ and as $\sigma$ in its later formulas. Here both are written $\gamma$.
- The sign convention $\Delta G_v<0$ expresses bulk preference for the new phase relative to the host. If $\Delta G_v\ge0$ with $\gamma>0$, the model has no positive critical-radius maximum: at $\Delta G_v=0$ the displayed quotient is undefined, and for $\Delta G_v>0$ it gives a negative radius outside the physical domain.

## Depends on

- [Spherical capillarity free energy of a nucleus](spherical-capillarity-free-energy.md)

## Proof depends on

- [Spherical capillarity free energy of a nucleus](spherical-capillarity-free-energy.md)

## Sources

- [University of Cambridge DoITPoMS, Avoidance of Crystallization in Biological Systems teaching and learning package, "Nucleation and crystallization"](https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php): displayed formulas for $W$, the critical radius $r^{*}$ and the barrier $W^{*}$. The source writes $\sigma$ for $\gamma$ in its later formulas; this page uses $\gamma$ throughout.
