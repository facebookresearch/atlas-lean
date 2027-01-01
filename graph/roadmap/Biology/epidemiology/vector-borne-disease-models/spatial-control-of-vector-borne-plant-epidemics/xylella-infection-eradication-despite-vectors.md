# Xylella infection eradication despite vectors

This page concerns a spatial model of Xylella fastidiosa spread between diffusing insect vectors and fixed olive-tree canopy. Culling and weed removal act on a subregion, and the transmission-reducing controls act on the whole habitat. It asks when the infection dies out even though the vector population survives.

**Model.** On a habitat $\Omega \subset \mathbb R^2$ that is a bounded domain with smooth boundary, with no-flux boundary conditions, insect vectors (susceptible $s_1$, infective $i_1$, total $C_I = s_1 + i_1$) diffuse with coefficient $d > 0$ and reproduce logistically on host weeds of spatial density $M \in L^\infty(\Omega)$, $M(x) \ge 0$ almost everywhere; olive-tree canopy (healthy $s_2$, infected $i_2$, total $C_T = s_2 + i_2$) does not move. Controls act on a subregion $\omega \subseteq \Omega$ with indicator $I_\omega$: extra vector mortality $\gamma_1 \ge 0$ and weed removal $\gamma_{21} \in [0,1]$. The transmission-reducing controls $\gamma_{22}, \gamma_{23}, \gamma_3 \in [0,1]$ act on the whole habitat. All controls are constants. The total vector density satisfies

$$\partial_t C_I = d\,\Delta C_I + r\big[M(x)(1 - \gamma_{21}I_\omega(x)) - \chi C_I\big] C_I - \big(n + \gamma_1 I_\omega(x)\big) C_I, \qquad \partial_\nu C_I = 0,$$

Here $r > 0$ is the vector birth rate, $\chi > 0$ the vector intraspecific competition rate and $n > 0$ the vector mortality rate. With the transmission-reducing controls, the four classes obey, with $\partial_\nu s_1 = \partial_\nu i_1 = 0$ on $\partial\Omega$,

$$\begin{aligned}
\partial_t s_1 &= d\,\Delta s_1 + r C_I\big[M(x)(1 - \gamma_{21}I_\omega(x)) - \chi s_1\big] - \big(n + \gamma_1 I_\omega(x)\big) s_1 - \beta(1 - \gamma_{23})\, s_1 \int_\Omega k(x, x')\, i_2(x', t)\,dx',\\
\partial_t i_1 &= d\,\Delta i_1 - \big(n + \gamma_1 I_\omega(x)\big) i_1 - r\chi\, i_1 C_I + \beta(1 - \gamma_{23})\, s_1 \int_\Omega k(x, x')\, i_2(x', t)\,dx',\\
\partial_t s_2 &= (q - \ell) s_2 - \frac{s_2 C_T}{C} - \big(\zeta(1 - \gamma_{22})\, i_1 + b(1 - \gamma_3)\ell\, i_2\big) s_2 + \alpha\, i_2,\\
\partial_t i_2 &= -(\mu + \ell + \alpha)\, i_2 - \frac{i_2 C_T}{C} + \big(\zeta(1 - \gamma_{22})\, i_1 + b(1 - \gamma_3)\ell\, i_2\big) s_2,
\end{aligned}$$

where $q$ is the canopy regrowth rate, $C$ the tree carrying-capacity parameter, $\ell$ the elimination rate of trees by pruning or logging, $\mu$ the infected-tree mortality rate, $\alpha$ the infected-tree recovery rate, $\beta$ the vector infection rate by infected trees, $\zeta$ the tree infection rate by infected vectors, $b$ the infection rate of trees by infected tools; all these constants are positive. The kernel satisfies $k \in L^\infty(\Omega \times \Omega)$ and $k \ge 0$ almost everywhere. The initial data $s_1, i_1, s_2, i_2$ at $t = 0$ are nonnegative and in $L^\infty(\Omega)$. These are the source's standing assumptions ("$\Omega \subset \mathbb R^2$ is a bounded domain with a smooth boundary; $M \in L^\infty(\Omega)$"), under which Theorem 2 is proved; the source does not treat other dimensions or rougher domains. Summing the last two equations gives $\partial_t C_T = (q - \ell) C_T - C_T^2/C - (\mu + q) i_2$, so $\limsup C_T \le C(q - \ell)^+$, where $(q - \ell)^+ = \max\{q - \ell, 0\}$. Here $\|\cdot\|_p$ denotes the usual $L^p$ norm (over $\Omega$, and over $\Omega \times \Omega$ for $k$).

**Thresholds.** Let $\tilde\lambda_1$ be the principal eigenvalue of

$$-d\,\Delta\varphi - \big[r M(x)(1 - \gamma_{21}I_\omega(x)) - (n + \gamma_1 I_\omega(x))\big]\varphi = \lambda\varphi \ \text{in } \Omega, \qquad \partial_\nu \varphi = 0.$$

Let $C_I^\ast$ be the maximal nonnegative solution of the stationary problem

$$-d\,\Delta C_I - \big[r M(x)(1 - \gamma_{21}I_\omega(x)) - (n + \gamma_1 I_\omega(x))\big] C_I + r\chi\, C_I^2 = 0 \ \text{in } \Omega, \qquad \partial_\nu C_I = 0;$$

when $\tilde\lambda_1 < 0$ it is the unique positive stationary solution. Let $\lambda_1$ be the principal eigenvalue of

$$-d\,\Delta\varphi + \big(n + \gamma_1 I_\omega(x)\big)\varphi + r\chi\, C_I^\ast(x)\,\varphi = \lambda\varphi \ \text{in } \Omega, \qquad \partial_\nu\varphi = 0;$$

so $\lambda_1 \ge n$, and it can be made arbitrarily large by strong culling over a large enough region.

**Theorem.** When the transmission-reducing controls $\gamma_{22}, \gamma_{23}, \gamma_3$ act on the whole habitat, if $\tilde\lambda_1 < 0$, $q > \ell$, $C_I(\cdot, 0) \not\equiv 0$ and

$$\Big[\beta(1 - \gamma_{23})\|C_I^\ast\|_\infty \|k\|_2 + \zeta(1 - \gamma_{22})\, C(q-\ell)^+\Big]^2 < \lambda_1\Big[\mu + \ell + \alpha - b(1 - \gamma_3)\ell\, C(q - \ell)^+\Big],$$

then $i_1(\cdot, t) \to 0$ and $i_2(\cdot, t) \to 0$ in $L^1(\Omega)$.

Eq. (25) prints $(1-\gamma_{23})\|C_I^\ast\|_\infty\|k\|_2$ for a kernel "normalized to $\beta$"; Eqs. (21)–(22) use $\beta k$, giving the explicit factor $\beta$ for the kernel used here.

## Remarks

**The source’s claims beyond the statement above.** Summing the vector equations removes infection and leaves a diffusive logistic equation with spatially varying growth rate (Aniţa, Capasso and Scacchi, Equations (6)–(25)).

## Sources

- S. Aniţa, V. Capasso, S. Scacchi, "Controlling the Spatial Spread of a Xylella Epidemic", Bulletin of Mathematical Biology 83(4) (2021) 32, Section 3, Equations (6)-(25) and Theorem 2, <https://doi.org/10.1007/s11538-021-00861-z>, PMCID PMC7886609.
