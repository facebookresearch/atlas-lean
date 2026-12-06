# Reeds–Shepp shortest paths with reversals

Allowing both forward and reverse motion ($v \in \{-1, +1\}$) on a planar car with minimum turning radius $\rho > 0$ yields a symmetric shortest-path family in which every pair of poses in $\mathrm{SE}(2)$ is joined by a minimum-length trajectory from a finite sufficient list of 48 canonical word patterns.

Consider the **Reeds–Shepp car** on $\mathrm{SE}(2)$ with minimum turning radius $\rho > 0$, bidirectional velocity $v \in [-1, 1]$, and steering curvature $u \in [-1/\rho, 1/\rho]$:

$$
\dot x = v\cos\theta, \qquad \dot y = v\sin\theta, \qquad \dot\theta = v u,
$$

minimizing total path length $\int_0^{T_f} |v(t)|\,dt$ between prescribed poses $q_0, q_1 \in \mathrm{SE}(2)$. Denote left/right circular arcs by $L, R$ (collectively $C$), straight segments by $S$, direction cusps (reversals where $v$ flips sign) by $|$, and equal-length or $\pi/2$-constrained arcs by subscripts.

**Theorem (Reeds–Shepp, 1990).** For every pair of poses $q_0, q_1 \in \mathrm{SE}(2)$, a minimum-length Reeds–Shepp trajectory exists and belongs to a finite sufficient set of **48 canonical motion words** organized into nine base families (covering at most five elementary segments and at most two reversals, such as $C|C|C$, $CC|C$, $C|CC$, $CSC$, $CC_\beta|C_\beta C$, $C|C_\beta C_\beta|C$, $C|C_{\pi/2}SC$, $CSC_{\pi/2}|C$, and $C|C_{\pi/2}SC_{\pi/2}|C$; later geometric refinement reduces the minimal sufficient list to 46 words).

## Proof route

Existence follows from compactness of unit-speed piecewise-$C^1$ bounded-curvature paths. Applying the Pontryagin maximum principle on $\mathrm{SE}(2)$ with constant translational costates $(\lambda_x, \lambda_y)$ and steering costate $\lambda_\theta$ gives Hamiltonian

$$
H = v(\lambda_x\cos\theta + \lambda_y\sin\theta + \lambda_\theta u) - \nu_0 |v|,
$$

so $|v| = 1$ with direction reversals where the full switching function $\lambda_x\cos\theta + \lambda_y\sin\theta + \lambda_\theta u$ changes sign, while $u \in \{-1/\rho, 0, +1/\rho\}$ is piecewise constant. Symmetry reductions under time reversal and reflection together with geometric shortening eliminate all sequences outside the nine canonical families (Reeds and Shepp 1990; LaValle 2006, Chapter 15).

## Depends on

- [Dubins shortest bounded-curvature paths](dubins-shortest-bounded-curvature-paths.md)
- [Car-like robot with steering is globally controllable](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/kinematics-turning-radius-and-controllability-of-a-car-like-robot.md)

## Proof depends on

- [Dubins shortest bounded-curvature paths](dubins-shortest-bounded-curvature-paths.md)
- [Car-like robot with steering is globally controllable](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/kinematics-turning-radius-and-controllability-of-a-car-like-robot.md)

## Sources

- J. A. Reeds and L. A. Shepp, *Optimal Paths for a Car That Goes Both Forwards and Backwards*, Pacific Journal of Mathematics 145(2) (1990), 367–393, [doi:10.2140/pjm.1990.145.367](https://doi.org/10.2140/pjm.1990.145.367), optimal paths for a car going both forwards and backwards.
- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, [doi:10.1017/CBO9780511546877](https://doi.org/10.1017/CBO9780511546877), Chapter 15 (System Theory and Analytical Techniques), Reeds–Shepp curves.
