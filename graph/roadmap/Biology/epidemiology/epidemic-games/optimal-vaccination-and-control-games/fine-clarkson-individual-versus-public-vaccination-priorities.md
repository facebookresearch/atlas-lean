# Fine–Clarkson individual versus public priorities in vaccination

When vaccination carries a small risk, individuals stop vaccinating once their infection risk falls to that level, so voluntary coverage stays strictly below the herd-immunity threshold and, under a convexity condition, strictly below the coverage that minimizes total morbidity.

Let an endemic infection have $R_0>1$ and herd-immunity threshold $p_H=1-1/R_0$, let the infection probability $\pi(p)$ of an unvaccinated individual be continuous on $[0,1]$, differentiable and strictly decreasing on $[0,p_H]$ with $\pi(p)=0$ for $p\ge p_H$, and let vaccination carry morbidity risk $r_v>0$ and infection morbidity $r_I>r_v$. The individual equilibrium coverage is $p_{\mathrm{ind}}=0$ if $r_I\pi(0)\le r_v$ and otherwise the unique root of $r_I\pi(p)=r_v$; the public coverage $p_{\mathrm{pub}}$ minimizes $M(p)=r_vp+r_I(1-p)\pi(p)$ on $[0,1]$.

**Theorem (Fine and Clarkson, 1986).** Under the hypotheses above, $p_{\mathrm{ind}}<p_H$ and $p_{\mathrm{pub}}\le p_H$; if $r_I\pi(0)>r_v$, $\pi'(p_{\mathrm{ind}})<0$ and $M$ is convex on $[0,p_H]$, then

$$
0<p_{\mathrm{ind}}<p_{\mathrm{pub}}\le p_H=1-\frac{1}{R_0},
$$

since $M'(p_{\mathrm{ind}})=r_I(1-p_{\mathrm{ind}})\pi'(p_{\mathrm{ind}})<0$; if $r_I\pi(0)\le r_v$ then $p_{\mathrm{ind}}=0\le p_{\mathrm{pub}}$. In every case voluntary vaccination cannot eradicate the infection when the vaccine carries positive risk.

## Depends on

None.

## Proof depends on

- [Payoff in the Bauch–Earn vaccination game](../adaptive-dynamics-of-vaccination-games/payoff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Endemic model and the infection probability of unvaccinated individuals as a function of coverage.
2. Individual equilibrium coverage and the public morbidity-minimizing coverage.
3. Ordering of the coverages relative to the herd-immunity threshold.

## Sources

- [P. E. M. Fine and J. A. Clarkson, *INDIVIDUAL VERSUS PUBLIC PRIORITIES IN THE DETERMINATION OF OPTIMAL VACCINATION POLICIES*, American Journal of Epidemiology 124 (1986), 1012-1020](https://doi.org/10.1093/oxfordjournals.aje.a114471)
