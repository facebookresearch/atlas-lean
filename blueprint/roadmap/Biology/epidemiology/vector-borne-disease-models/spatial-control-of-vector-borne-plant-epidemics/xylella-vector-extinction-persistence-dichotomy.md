# Xylella vector extinction-persistence dichotomy

This page concerns the total density of the insect vectors of Xylella fastidiosa. The vectors diffuse on a habitat and reproduce on host weeds, while culling and weed removal act on a subregion. It asks when the vectors die out and when they settle to a positive steady state, in terms of the sign of a principal eigenvalue.

**Model.** On a habitat $\Omega \subset \mathbb R^2$ that is a bounded domain with smooth boundary, with no-flux boundary conditions, insect vectors (susceptible $s_1$, infective $i_1$, total $C_I = s_1 + i_1$) diffuse with coefficient $d > 0$ and reproduce logistically on host weeds of spatial density $M \in L^\infty(\Omega)$, $M(x) \ge 0$ almost everywhere. Controls act on a subregion $\omega \subseteq \Omega$ with indicator $I_\omega$: extra vector mortality $\gamma_1 \ge 0$ and weed removal $\gamma_{21} \in [0,1]$, both constants. The total vector density satisfies

$$\partial_t C_I = d\,\Delta C_I + r\big[M(x)(1 - \gamma_{21}I_\omega(x)) - \chi C_I\big] C_I - \big(n + \gamma_1 I_\omega(x)\big) C_I, \qquad \partial_\nu C_I = 0,$$

Here $r > 0$ is the vector birth rate, $\chi > 0$ the vector intraspecific competition rate and $n > 0$ the vector mortality rate. The initial density $C_I(\cdot, 0) = s_1(\cdot, 0) + i_1(\cdot, 0)$ is nonnegative and in $L^\infty(\Omega)$. These are the source's standing assumptions ("$\Omega \subset \mathbb R^2$ is a bounded domain with a smooth boundary; $M \in L^\infty(\Omega)$"), under which Proposition 1 is proved; the source does not treat other dimensions or rougher domains.

**Stationary problem.** The stationary problem for the total vector density is

$$-d\,\Delta C_I - \big[r M(x)(1 - \gamma_{21}I_\omega(x)) - (n + \gamma_1 I_\omega(x))\big] C_I + r\chi\, C_I^2 = 0 \ \text{in } \Omega, \qquad \partial_\nu C_I = 0.$$

**Vector threshold.** Let $\tilde\lambda_1$ be the principal eigenvalue of

$$-d\,\Delta\varphi - \big[r M(x)(1 - \gamma_{21}I_\omega(x)) - (n + \gamma_1 I_\omega(x))\big]\varphi = \lambda\varphi \ \text{in } \Omega, \qquad \partial_\nu \varphi = 0.$$

$\tilde\lambda_1$ increases with $\gamma_1$, $\gamma_{21}$ and, by inclusion, with $\omega$ (Rayleigh's principle).

**Proposition.** (1) If $\tilde\lambda_1 \ge 0$, the stationary problem has only the trivial solution and $C_I(\cdot, t) \to 0$ in $L^\infty(\Omega)$ for every initial condition: the vectors are eradicated. (2) If $\tilde\lambda_1 < 0$, there is a unique positive stationary solution $C_I^\ast$, the maximal nonnegative one, and $C_I(\cdot,t) \to C_I^\ast$ in $L^\infty(\Omega)$ whenever $C_I(\cdot,0) \not\equiv 0$.

## Expansion

The equation for the total vector density is a diffusive logistic equation with spatially varying growth rate. For it, the sign of the principal eigenvalue of the linearization at $0$ is the classical persistence criterion: if the linear operator is nonnegative, every solution decays; if it has a negative eigenvalue, the zero state is unstable and sub- and supersolution arguments yield a unique positive steady state attracting all nontrivial data. Since controls enter only through the potential, increasing culling, weed removal or the controlled area raises $\tilde\lambda_1$, so eradication of vectors can be achieved by acting on a sufficiently large subregion.

## Sources

- S. Aniţa, V. Capasso, S. Scacchi, "Controlling the Spatial Spread of a Xylella Epidemic", Bulletin of Mathematical Biology 83(4) (2021) 32, Section 3, Proposition 1, <https://doi.org/10.1007/s11538-021-00861-z>, PMCID PMC7886609.
