# Eradication threshold under pulse vaccination with distributed delay

**Model.** Time is scaled so that infected individuals leave infection at rate $1$. Let $\mu>0$
be the birth and death rate, $R_0>0$ the basic reproduction number, $h>0$ the maximal delay,
and let $f\ge0$ be integrable on $[0,h]$ with $\int_0^h f(s)\,ds=1$, describing the delay
between infection and infectiousness, including survival through the delay by the factor
$e^{-\mu s}$. A fraction $\theta\in(0,1)$ of susceptible individuals is vaccinated every
$\tau>0$ time units. A solution has $S$ continuous on $[-h,0]$ and left-continuous at
$\tau,2\tau,\ldots$, $I$ continuous on $[-h,\infty)$, and on each interval
$(k\tau,(k+1)\tau)$ for $k=0,1,2,\ldots$ satisfies

$$
\dot S(t)=\mu-R_0\int_0^h f(s)S(t-s)I(t-s)e^{-\mu s}\,ds-\mu S(t),
$$

$$
\dot I(t)=R_0\int_0^h f(s)S(t-s)I(t-s)e^{-\mu s}\,ds-I(t),
$$

and at $t=k\tau$ for $k=0,1,2,\ldots$,

$$
S(k\tau^+)=(1-\theta)S(k\tau),
\qquad
I(k\tau^+)=I(k\tau).
$$

In the absence of infection, the susceptible fraction has the periodic solution

$$
\widetilde S_e(t)=1-
 \frac{\theta e^{-\mu(t-k\tau)}}{1-(1-\theta)e^{-\mu\tau}}
 \qquad(k\tau<t\le(k+1)\tau).
$$

Its maximum over a period gives the eradication number

$$
R^*=R_0\frac{1-e^{-\mu\tau}}{1-(1-\theta)e^{-\mu\tau}}.
$$

**Theorem.** If $S(t)\ge0$ and $I(t)\ge0$ for all $t\ge-h$ and $R^*<1$, then the solution
approaches the infection-free periodic solution:

$$
S(t)-\widetilde S_e(t)\longrightarrow0,
\qquad
I(t)\longrightarrow0
\qquad(t\to\infty).
$$

## Remarks

The impulsive linear equation, its periodic solution and convergence to that solution are stated on
[Periodic solution](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/periodic-solution-eq.md),
[Periodic solution is a solution](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-periodic-solution.md), and
[Convergence to the periodic solution](../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-sub-periodic-solution.md).
The susceptible periodic function and the infection-free solution are stated on
[Periodic susceptible fraction](../periodic-susceptible-eq.md) and
[The infection-free periodic solution](../is-solution-infection-free.md).

The threshold corollaries for $R_0\le1$, the vaccinated fraction and the pulse period are stated on
[the $R_0$ page](../tendsto-of-r-le-one.md),
[the vaccinated-fraction page](../tendsto-of-eradication-fraction-lt.md), and
[the pulse-period page](../tendsto-of-lt-eradication-period.md). Persistence when
$R_*=(1-\theta)e^{-\mu h}R^*>1$, and permanence when moreover $\mu>R_0$, for solutions with
$0\le S,I\le1$ and $I(0)>0$, are stated on the
[persistence page](../exists-eventually-le-infected.md) and the
[permanence page](../exists-eventually-le-susceptible-infecte.md). The strict inequality between
the persistence and eradication numbers is on
[its own page](../persistence-number-lt-eradication-number.md).

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", *Journal of Biomedicine and Biotechnology* 2007
  (2007), 64870, Section 3, Theorem 1 and the Appendix,
  <https://doi.org/10.1155/2007/64870>.
