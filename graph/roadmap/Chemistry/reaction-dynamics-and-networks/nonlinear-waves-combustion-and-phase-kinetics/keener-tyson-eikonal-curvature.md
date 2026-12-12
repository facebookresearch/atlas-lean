# Keener–Tyson Eikonal Curvature Relation for Excitable Waves

In singularly perturbed excitable media, thin wavefronts move with normal velocity equal to the planar speed at the local recovery level minus the small diffusion parameter times the front curvature.

Let $\Omega \subset \mathbb{R}^d$, $d \in \{2,3\}$, and consider for small $\varepsilon>0$

$$
\varepsilon u_t = \varepsilon^2 \Delta u + f(u,v), \qquad v_t = g(u,v),
$$

where $f,g$ are smooth, for each fixed $v$ in an interval $J$ the cubic-like function $f(\cdot,v)$ has three zeros $h_-(v)<h_0(v)<h_+(v)$ with $f_u(h_\pm(v),v)<0$, and $c(v)$ denotes the unique speed of the planar front $U'' + c(v)U' + f(U,v) = 0$, $U(-\infty)=h_+(v)$, $U(+\infty)=h_-(v)$. Suppose a solution has a smooth moving interface $\Gamma(t)$ separating regions where $u$ is near $h_+(v)$ and near $h_-(v)$, oriented by the unit normal $\mathbf{n}$ pointing in the direction of propagation (from excited to resting medium), and let $\kappa = \nabla\cdot\mathbf{n}$ evaluated on $\Gamma(t)$, with $\mathbf{n}$ extended as the gradient of the signed distance, the mean curvature (sum of principal curvatures), positive for a front convex in the direction of propagation, so that an expanding circle of radius $R$ has $\kappa = 1/R$.

Eikonal relation. In the formal matched asymptotic expansion as $\varepsilon\to0$, the normal velocity of $\Gamma(t)$ satisfies

$$
N = c(v) - \varepsilon\kappa + O(\varepsilon^2),
$$

where $v$ is the value of the recovery variable on $\Gamma(t)$, and across the front $u$ is given to leading order by the planar profile $U$ in the stretched normal coordinate.

Spiral consequence. Coupling this relation with the dispersion relation $c = C(T)$ of periodic wave trains of period $T$ determines the angular frequency $\omega$ of a rigidly rotating spiral, and far from the core the spiral front is asymptotically the Archimedean spiral $r = (C(2\pi/\omega)/\omega)\,\vartheta + \text{const}$ in polar coordinates $(r,\vartheta)$, with pitch $2\pi\,C(2\pi/\omega)/\omega$.

## Context

The eikonal-curvature law is the kinematic backbone of the theory of chemical waves in the Belousov–Zhabotinsky reaction and of cardiac and neural excitation. It reduces a reaction-diffusion system to a geometric front-propagation problem and explains why spiral and target waves have well-defined speeds and wavelengths.

## Depends on

None.

## Proof depends on

None.

## Expansion

Introduce the signed distance to $\Gamma(t)$ and the stretched variable $z = \operatorname{dist}/\varepsilon$; then $\varepsilon u_t = -N u_z$ and $\varepsilon^2\Delta u = u_{zz} + \varepsilon(\nabla\cdot\mathbf{n})u_z + O(\varepsilon^2)$ with the stated orientation. The inner equation becomes $u_{zz} + (N + \varepsilon\kappa)u_z + f(u,v) = O(\varepsilon^2)$, and solvability of the planar front problem forces $N + \varepsilon\kappa = c(v)$ up to higher order. The spiral statement follows by writing a rigidly rotating front as $\vartheta = \omega t + \psi(r)$, imposing the eikonal relation along it, and observing that curvature vanishes like $1/r$, so far from the core the front moves radially with speed $C(2\pi/\omega)$. A rigorous version requires uniform-in-$\varepsilon$ existence of the interface, a spectral estimate for the linearization about the planar front, and an error analysis of the inner and outer expansions, which is available in restricted settings such as the Allen–Cahn limit; the core frequency selection additionally needs matching to an inner core problem.

## Sources

- [J. P. Keener and J. J. Tyson, Spiral waves in the Belousov–Zhabotinskii reaction, Physica D 21 (1986) 307–324](https://doi.org/10.1016/0167-2789%2886%2990007-2)
- [J. P. Keener, A geometrical theory for spiral waves in excitable media, SIAM J. Appl. Math. 46 (1986) 1039–1056](https://doi.org/10.1137/0146062)
