# Eradication threshold under pulse vaccination with distributed delay

**Model.** Time is scaled so that infected individuals leave infection at rate $1$. Let $\mu>0$
be the birth and death rate, $R_0>0$ the basic reproduction number, and let $f\ge0$ be a
probability density on $[0,h]$ describing the delay between infection and infectiousness, including
survival through the delay by the factor $e^{-\mu s}$. A fraction $\theta\in(0,1)$ of susceptible
individuals is vaccinated every $\tau>0$ time units. Between pulses,

$$
\dot S(t)=\mu-R_0\int_0^h f(s)S(t-s)I(t-s)e^{-\mu s}\,ds-\mu S(t),
$$

$$
\dot I(t)=R_0\int_0^h f(s)S(t-s)I(t-s)e^{-\mu s}\,ds-I(t),
$$

and at $t=k\tau$,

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

**Theorem.** If $R^*<1$, every solution that is nonnegative on its delay history approaches the
infection-free periodic solution:

$$
S(t)-\widetilde S_e(t)\longrightarrow0,
\qquad
I(t)\longrightarrow0
\qquad(t\to\infty).
$$

## Remarks

The threshold corollaries for $R_0\le1$, the vaccinated fraction and the pulse period are stated on
[the $R_0$ page](../tendsto-of-r-le-one.md),
[the vaccinated-fraction page](../tendsto-of-eradication-fraction-lt.md), and
[the pulse-period page](../tendsto-of-lt-eradication-period.md). Persistence and permanence when
the persistence number exceeds one are stated on the
[persistence page](../exists-eventually-le-infected.md) and the
[permanence page](../exists-eventually-le-susceptible-infecte.md).

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", *Journal of Biomedicine and Biotechnology* 2007
  (2007), 64870, Section 3, Theorem 1 and the Appendix,
  <https://doi.org/10.1155/2007/64870>.
