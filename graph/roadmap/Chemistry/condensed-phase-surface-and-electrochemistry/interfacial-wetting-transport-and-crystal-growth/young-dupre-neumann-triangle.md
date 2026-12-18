# Young–Dupré Contact-Angle Balance and Neumann Triangle

Minimizing the interfacial free energy of a sessile drop at fixed volume forces Young's law $\cos\theta=(\gamma_{SV}-\gamma_{SL})/\gamma_{LV}$ at the contact line, giving work of adhesion $W=\gamma_{LV}(1+\cos\theta)$; for three fluid phases the tensions must close a Neumann triangle.

Let $\gamma_{SV},\gamma_{SL},\gamma_{LV}$ be real constants with $\gamma_{LV}>0$, the surface tensions of an ideal smooth, flat, rigid, chemically homogeneous solid $S$ in contact with a liquid $L$ and its vapor $V$. Let $E\subset\mathbb{R}^3$ be a bounded set of finite perimeter lying in the half-space $\{x_3>0\}$ above the solid plane $\Pi=\{x_3=0\}$, with prescribed volume $|E|=v>0$, wetted area $A_{SL}(E)$ on $\Pi$ and free (liquid–vapor) area $A_{LV}(E)$. Gravity is neglected and the free energy is

$$
\mathcal{F}(E)=\gamma_{LV}A_{LV}(E)+(\gamma_{SL}-\gamma_{SV})A_{SL}(E).
$$

(i) If $|\gamma_{SV}-\gamma_{SL}|<\gamma_{LV}$ (partial wetting), then $\mathcal{F}$ has a minimizer among sets of volume $v$; it is a spherical cap meeting $\Pi$ at the unique contact angle $\theta\in(0,\pi)$ with

$$
\gamma_{LV}\cos\theta=\gamma_{SV}-\gamma_{SL},
$$

and the reversible work needed to separate unit area of liquid from the solid is $W=\gamma_{SV}+\gamma_{LV}-\gamma_{SL}=\gamma_{LV}(1+\cos\theta)$. (ii) If $\gamma_{SV}-\gamma_{SL}\ge\gamma_{LV}$ (spreading coefficient $S=\gamma_{SV}-\gamma_{SL}-\gamma_{LV}\ge 0$), no drop meeting $\Pi$ at an angle in $(0,\pi)$ is a minimizer and the liquid tends to spread (complete wetting); if $\gamma_{SL}-\gamma_{SV}\ge\gamma_{LV}$, the infimum is approached by drops detaching from $\Pi$ (complete drying, $\theta=\pi$).

(iii) Neumann triangle. Let three fluid phases $1,2,3$ meet along a smooth triple line, with interfacial tensions $\gamma_{12},\gamma_{23},\gamma_{31}>0$, and let $t_{12},t_{23},t_{31}$ be the unit conormals at a point of the line, each tangent to its interface, normal to the line, and pointing away from it. Stationarity of the total interfacial energy under deformations moving the triple line requires

$$
\gamma_{12}t_{12}+\gamma_{23}t_{23}+\gamma_{31}t_{31}=0.
$$

Such unit vectors, no two of them parallel or antiparallel, exist if and only if each tension is strictly less than the sum of the other two. In that case the angle $\theta_1\in(0,\pi)$ occupied by phase $1$ between interfaces $12$ and $31$ satisfies $2\gamma_{12}\gamma_{31}\cos\theta_1=\gamma_{23}^2-\gamma_{12}^2-\gamma_{31}^2$, and cyclically for $\theta_2,\theta_3$, with $\theta_1+\theta_2+\theta_3=2\pi$.

## Context

Young's law is the boundary condition of every capillary free-boundary problem and the basic quantitative link between measured contact angles and interfacial free energies in surface chemistry. The Neumann triangle is its analogue for deformable fluid–fluid–fluid junctions such as lenses floating on liquids and emulsion droplets.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence of minimizers for the volume-constrained capillary functional with a contact term follows from the direct method in the class of sets of finite perimeter, using the trace inequality $A_{SL}\le A_{LV}$ for subsets of the half-space, which makes $\mathcal{F}$ coercive and lower semicontinuous exactly when $|\gamma_{SV}-\gamma_{SL}|<\gamma_{LV}$. The first variation of $\mathcal{F}$ with a Lagrange multiplier for the volume gives constant mean curvature in the interior and, at the contact line, the natural boundary condition $\gamma_{LV}\cos\theta=\gamma_{SV}-\gamma_{SL}$; a symmetrization or moving-plane argument then identifies the minimizer as a spherical cap. The Dupré identity is the algebraic substitution of Young's law into $W=\gamma_{SV}+\gamma_{LV}-\gamma_{SL}$. The Neumann condition follows from the first variation of the three-phase energy under a tangential displacement of the triple line, and the existence criterion is the closure condition for a triangle with side lengths $\gamma_{12},\gamma_{23},\gamma_{31}$, the phase angles being supplements of its interior angles by the law of cosines. Prerequisites are the finite-perimeter theory with boundary traces, the first variation formula with a free contact line, and the regularity of capillary surfaces up to the contact line.

## Sources

- [T. Young, An essay on the cohesion of fluids, Phil. Trans. R. Soc. Lond. 95 (1805) 65–87](https://doi.org/10.1098/rstl.1805.0005)
- [P.-G. de Gennes, F. Brochard-Wyart, D. Quéré, Capillarity and Wetting Phenomena, Springer (2004), Ch. 1](https://doi.org/10.1007/978-0-387-21656-0)
