# Export normalization and the advective variance contribution

Consider a nonempty finite periodic grid of equal-area atmospheric columns.
At one time let $H_i$ be column moist static energy per unit area in column
$i$, with the same energy convention in every column. Let $D_i$ be the net
horizontal export of that energy per unit area and time, positive outward.
The advective tendency of $H_i$ is $-D_i$. Fix a circulation measure $M_i\ge0$,
the magnitude of a specified mass flux per unit area. Use the same circulation
and flux convention throughout the grid.

Define gross moist stability for this choice by $\Gamma_i=D_i/M_i$ only
when $M_i>0$. At zero mass flux the ratio is undefined, even if $D_i=0$.
Write $\langle X\rangle$ for the arithmetic mean over all columns and put
$\bar H=\langle H\rangle$. For a real time increment $\tau$, vary the energy
in the direction $-D$. The advective contribution to the rate of half the
spatial variance is

$$
\left.\frac{d}{d\tau}\right|_{\tau=0}
\frac12\left\langle
  \bigl(H-\tau D-\langle H-\tau D\rangle\bigr)^2
\right\rangle
=-\langle (H-\bar H)D\rangle.
$$

The local budget term inside this last average is $-(H_i-\bar H)D_i$.
It equals $-(H_i-\bar H)\Gamma_i M_i$ for $M_i>0$, and it vanishes for a
motionless column with zero export. Positive export contributes a negative
tendency to column energy, but its local budget term is negative above the
mean and positive below it.
The derivative of half the squared anomaly in a single column instead uses
$D_i-\langle D\rangle$ in place of $D_i$.

## Depends on

- [Moist static energy and dry static energy](moist-static-energy-conservation.md)
- [Advective contribution to the self-aggregation variance budget](self-aggregation-advection.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Derivative of a finite sum within a set](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-of-a-finite-sum.md)
- [Product rule for derivatives](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Expansion

Separate the change in a column's energy from the change in its departure
from the spatial mean. A variance-budget residual divided by variance is
a diagnostic of the evolving field, not by itself a linear mode growth rate.

## Remarks

The source's claims beyond the statement above.

Wing and Emanuel report a nonrotating simulation over a 305 K sea surface
in a square 768 km on a side. Their column energy includes ice. They inferred
the domain-mean advective contribution as a residual, divided each day's
residual by that day's spatial variance, then applied a five-day running
mean. They report damping early on and amplification over days 25–60.
See §3, paragraph 16 (not read; unverified), §5.3, paragraph 27 (not read; unverified),
and §6, paragraphs 29–30 and Fig. 5 (not read; unverified).

Wing and Cronin report generally damping transport in nonrotating channels
12,288 km long and 192 km wide, with sea surface temperatures from 280 to
310 K. In the 310 K run the contribution fluctuated around zero after the
midpoint. See §3, PDF pp. 2–3 (not read; unverified), and §5.3, PDF pp. 6–7,
Fig. 4(g) (not read; unverified).

## Sources

- The finite-grid identity is derived here with the stated export convention.
- A. A. Wing and K. A. Emanuel,
  [*Physical mechanisms controlling self-aggregation of convection in idealized numerical modeling simulations*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_Emanuel_2014.pdf),
  Journal of Advances in Modeling Earth Systems, 14-page accepted PDF,
  §3, paragraphs 15–16, PDF pp. 3–4 (not read; unverified), for the square
  domain; §5.1, (9), PDF p. 6 (not read; unverified), for the variance budget;
  §5.3, paragraph 27, PDF p. 7 (not read; unverified), for daily averaging;
  §6, paragraphs 29–30 and Fig. 5 with caption, PDF pp. 7–8 (not read; unverified),
  for normalization, smoothing and the sign of the residual.
- A. A. Wing and T. W. Cronin,
  [*Self-aggregation of convection in long channel geometry*](https://web.mit.edu/~twcronin/www/document/WingCronin2015.pdf),
  Quarterly Journal of the Royal Meteorological Society 142 (2016), 15-page
  author PDF dated 2015, §3, PDF pp. 2–3 (not read; unverified), for the
  channel design; §5.1, (3)–(4), PDF pp. 4–5 (not read; unverified), for the
  normalized variance budget; §5.3, PDF pp. 6–7, Fig. 4(a)–(g) (not read; unverified),
  for the transport contribution including the warmest case.
- A. A. Wing, K. Emanuel, C. E. Holloway and C. Muller,
  [*Convective Self-Aggregation in Numerical Simulations: A Review*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_etal_2017.pdf),
  Surveys in Geophysics (2017), §3.4, PDF pp. 15–16 (not read; unverified),
  for differing signs of the advective feedback.
