# North small ice-cap instability

In the one-dimensional diffusive Budyko–Sellers energy-balance model with a step ice albedo, every equilibrium polar cap smaller than a finite critical size is unstable. A slowly warming climate therefore loses its last ice cap through a discontinuous jump to the ice-free state.

Let $x=\sin(\text{latitude})\in[0,1]$ and assume hemispheric symmetry. Let $A$ and $B>0$ be the outgoing-radiation coefficients, $D>0$ the constant diffusivity, $Q>0$ the solar constant divided by four, and $S(x)>0$ a smooth normalized insolation distribution. Let the ice-edge temperature be $T_s$. Choose co-albedos $0<a_1<a_0$ and, for an ice edge $x_s\in(0,1)$, set $a(x;x_s)=a_0$ for $x<x_s$ and $a(x;x_s)=a_1$ for $x>x_s$. Steady states with ice edge $x_s$ satisfy

$$
-\frac{d}{dx}\Big(D(1-x^2)\frac{dT}{dx}\Big)+A+BT=QS(x)a(x;x_s),\qquad T(x_s)=T_s,
$$

with $T$ bounded at $x=1$ and $T'(0)=0$. Let $\mathcal{G}$ be the inverse of $B-\frac{d}{dx}D(1-x^2)\frac{d}{dx}$ under these boundary conditions; it is positivity preserving. The equilibrium solar constant as a function of ice-edge position is

$$
Q(x_s)=\frac{T_s+A/B}{\big(\mathcal{G}[S\,a(\cdot;x_s)]\big)(x_s)}.
$$

1. (Small ice-cap instability.) There is $x_0\in(0,1)$, depending on $D/B$, $S$, $a_0$ and $a_1$, such that $Q$ is strictly decreasing on $(x_0,1)$. By the slope-stability theorem, an equilibrium with $dQ/dx_s<0$ is unstable. Hence every equilibrium whose cap is smaller than the polar cap $x>x_0$ is unstable.

2. (Discontinuous transitions.) Assume in addition that $D/B$ is small enough that $Q$ has a branch with $dQ/dx_s>0$, and let $x_c$ be the largest local maximum point of $Q$ in $(0,1)$. The largest stable small-cap state sits at this local maximum $Q_c=Q(x_c)$, and $Q_c>Q(1)$. As $Q$ increases through $Q_c$, the stable cap of edge $x_c$ merges with the unstable branch and disappears, and the climate jumps to the ice-free branch. Conversely, as $Q$ decreases on the ice-free branch, the polar temperature reaches $T_s$ at $Q=Q(1)$, but no stable infinitesimal cap exists, so the climate jumps to a cap of finite size. The model therefore has a hysteresis loop of width $Q_c-Q(1)>0$.

## Depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Cahalan–North slope-stability theorem for diffusive energy-balance models](../budyko-sellers-energy-balance/cahalan-north-slope-stability-theorem.md)

## Proof depends on

- [One-dimensional diffusive Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/one-dimensional-diffusive-budyko-sellers-ebm.md)
- [Cahalan–North slope-stability theorem for diffusive energy-balance models](../budyko-sellers-energy-balance/cahalan-north-slope-stability-theorem.md)

## Sources

- G. R. North, The small ice cap instability in diffusive climate models, *Journal of the Atmospheric Sciences* 41 (1984), no. 23, pp. 3390-3395, [DOI:10.1175/1520-0469(1984)041<3390:tsicii>2.0.co;2](https://doi.org/10.1175/1520-0469(1984)041<3390:tsicii>2.0.co;2), at the abstract and the sections that solve the model through the influence function of a point heat sink, for item 1, and the discussion of the resulting jumps between ice-free and finite-cap states, for item 2 (not read; unverified).
