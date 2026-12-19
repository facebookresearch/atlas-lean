# Pierre–Schmitt Blow-Up in Mass-Dissipating Reaction–Diffusion Systems

Positivity preservation and dissipation of total mass do not ensure global classical solutions: some two-component reaction–diffusion systems with these properties and unequal diffusivities blow up in finite time.

Consider, on a bounded smooth domain $\Omega \subset \mathbb{R}^N$,

$$
u_t = d_1\Delta u + f(u,v), \qquad v_t = d_2\Delta v + g(u,v), \qquad x\in\Omega,\ t>0,
$$

with homogeneous boundary conditions and initial data $u_0, v_0 \ge 0$, where $d_1,d_2>0$ and $f,g:[0,\infty)^2\to\mathbb{R}$ are locally Lipschitz and satisfy

- quasi-positivity: $f(0,v) \ge 0$ and $g(u,0) \ge 0$ for all $u,v \ge 0$, so nonnegative data give nonnegative solutions;
- mass dissipation: $f(u,v) + g(u,v) \le 0$ for all $u,v \ge 0$.

Under these hypotheses every classical solution satisfies $\int_\Omega (u+v)(t)\,dx \le \int_\Omega (u_0+v_0)\,dx$ for as long as it exists. Then:

(i) Blow-up. There exist $N \ge 1$, a ball $\Omega \subset \mathbb{R}^N$, a choice of homogeneous boundary condition, diffusion coefficients $d_1 \ne d_2$, nonlinearities $f,g$ satisfying both conditions above, and smooth nonnegative initial data such that the maximal classical solution exists on $[0,T^*)$ with $T^*<\infty$ and

$$
\lim_{t \to T^*} \left( \|u(t)\|_{L^\infty(\Omega)} + \|v(t)\|_{L^\infty(\Omega)} \right) = +\infty,
$$

while the $L^1(\Omega)$ norms of $u$ and $v$ stay bounded on $[0,T^*)$.

(ii) Necessity of unequal diffusion. If $d_1 = d_2$, then under the same hypotheses and either homogeneous Dirichlet or homogeneous Neumann conditions, $w = u+v$ satisfies $w_t - d_1\Delta w \le 0$, hence $\|u(t)\|_\infty + \|v(t)\|_\infty \le \|u_0+v_0\|_\infty$ and the solution is global.

## Context

Mass-action reaction networks with diffusion automatically preserve positivity and, when they dissipate mass, keep the total amount of matter bounded, so global existence was long expected. This example shows that the global theory of chemical reaction–diffusion systems needs more structure, such as entropy or duality estimates, than these two physical properties.

## Depends on

None.

## Proof depends on

None.

## Expansion

The mass bound follows by integrating the sum of the equations and using the boundary condition and $f+g\le0$. For (ii), the parabolic maximum principle applied to $w$ gives the uniform bound, and local existence plus an $L^\infty$ a priori bound gives global existence. For (i), the construction prescribes an explicit nonnegative pair that becomes singular at the center of the ball at a finite time and has bounded mass, and then defines $f$ and $g$ so that this pair is a solution, checking quasi-positivity and $f+g\le0$; the different diffusivities are what allow mass to be moved into a shrinking region faster than diffusion can spread it. Prerequisites are local well-posedness and the blow-up alternative for semilinear parabolic systems, invariance of the nonnegative cone under quasi-positivity, and the explicit verification that the constructed profiles satisfy the equations with nonlinearities meeting all structural conditions.

## Sources

- [M. Pierre and D. Schmitt, Blowup in reaction-diffusion systems with dissipation of mass, SIAM J. Math. Anal. 28 (1997) 259–269](https://doi.org/10.1137/s0036141095295437)
