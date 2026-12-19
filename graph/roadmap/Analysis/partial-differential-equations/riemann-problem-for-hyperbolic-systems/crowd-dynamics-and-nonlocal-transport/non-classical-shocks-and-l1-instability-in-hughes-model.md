# Rankine–Hugoniot condition at the turning curve and vacuum formation in the 1D Hughes model

At the turning point $x_m(t)$ of the one-dimensional Hughes model the flux changes sign, and the Rankine–Hugoniot condition there leaves two possibilities: vacuum on both sides, or a jump whose speed is fixed by the two traces. In particular, a solution that is continuous across the turning point has a vacuum there.

Let $v$, $f(\rho) = \rho\, v(\rho)$ and $c = 1/v$ be as on the turning-curve page: $v \in C^2([0, 1])$, $v' < 0$, $v(0) = 1$, $v(1) = 0$, and $f$ strictly concave. Let $\delta \in (0, 1)$ and let $\rho$ be a BV weak entropy solution of the one-dimensional Hughes model on $[-1, 1]$ in the sense of Amadori–Di Francesco, Definition 1, with an initial datum in $\mathrm{BV} \cap L^\infty([-1, 1])$ taking values in $[0, 1 - \delta]$: $\rho$ takes values in $[0, 1 - \delta]$, satisfies the weak form of $\rho_t - f(\rho)_x = 0$ for $x < x_m(t)$ and $\rho_t + f(\rho)_x = 0$ for $x > x_m(t)$, with $x_m(t)$ the turning point given by the equal-cost condition on the turning-curve page, has boundary traces at $x = \pm 1$ in $[0, \bar{\rho}]$, where $\bar{\rho}$ is the maximum point of $f$, and satisfies entropy inequalities on each side of $x_m(t)$.

**Proposition (Amadori–Di Francesco).** Let $\rho$ be such a solution, possibly discontinuous along a Lipschitz turning curve $[t_1, t_2] \ni t \mapsto x_m(t)$, and for $t \in [t_1, t_2]$ let $\rho_L$ and $\rho_R$ be the left and right limits of $\rho(t, \cdot)$ at $x_m(t)$. Then at every $t \in (t_1, t_2)$ at which $\dot{x}_m(t)$ exists, one of the following holds:

1. $\rho_L = \rho_R = 0$, and the Rankine–Hugoniot condition does not determine $\dot{x}_m(t)$;
2. $\rho_L \ne \rho_R$ and

    $$
    \dot{x}_m(t) = \frac{f(\rho_R) + f(\rho_L)}{\rho_R - \rho_L}.
    $$

In particular, if $\rho_L = \rho_R$ then $\rho_L = \rho_R = 0$. For an even initial datum $\bar{\rho} \in L^\infty((-1, 1); [0, 1))$ with $\|\bar{\rho}\|_\infty < 1$, the vacuum at the stationary turning curve $\xi \equiv 0$ and the vacuum cone around it are stated on [Existence of weak entropy solutions for the one-dimensional Hughes model](one-dimensional-hughes-riemann-and-wave-front-existence.md).

## Remarks

The source's claims beyond the statement above. Amadori and Di Francesco: "we can see from Proposition 2 that the only possibility for a continuous solution around the turning point is that of a vacuum formation" (Section 2.2), and, after their Theorem 1 on Riemann-type data around the turning point, "Note also that an increase of the total variation occurs in cases (b), (c) and (d)" (Section 3). Amadori, Goatin and Rosini: "when two wavefronts interact or a wavefront interacts with the turning curve, several new fronts may arise from the turning curve, and the total variation of the solution may generically increase" (Section 1), about the wave-front tracking approximations of the model.

## Depends on

- [Turning-curve reduction of the one-dimensional Hughes pedestrian model](one-dimensional-hughes-turning-curve-formulation.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Turning-curve reduction of the one-dimensional Hughes pedestrian model](one-dimensional-hughes-turning-curve-formulation.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Sources

- [D. Amadori and M. Di Francesco, The one-dimensional Hughes model for pedestrian flow: Riemann-type solutions, *Acta Math. Sci.* 32 (2012), 259–280](https://doi.org/10.1016/S0252-9602(12)60016-2), Section 2.2: Definition 1, eq. (25) and Proposition 2, and Section 3, Theorem 1; the source writes $f$ for the speed and $g$ for the flux.
- [D. Amadori, P. Goatin, and M. D. Rosini, Existence results for Hughes' model for pedestrian flows, *J. Math. Anal. Appl.* 420 (2014), 387–406](https://doi.org/10.1016/j.jmaa.2014.05.072), Section 1 (numbering of hal-00872851v1).
