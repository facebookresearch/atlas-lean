# Positive coefficients and a decreasing Hurwitz determinant on the squid branch for 0 ≤ V ≤ 6

Let $V$ be the depolarization from rest in mV, $I_\infty(V)$ the squid steady-state current in µA/cm² with the leak reversal potential that gives $I_\infty(0)=0$, $p_1(V),\dots,p_4(V)$ the coefficients of the characteristic quartic $z^4+p_1z^3+p_2z^2+p_3z+p_4$ of the Jacobian at the equilibrium at voltage $V$, and $\Delta_3=p_1p_2p_3-p_3^2-p_1^2p_4$.

For every $V$ with $0\le V\le6$,

$$
p_1(V)>0,\quad p_2(V)>0,\quad p_3(V)>0,\quad p_4(V)>0,\qquad \Delta_3'(V)<-\tfrac12 .
$$

## Depends on

- [Squid steady-state current–voltage relation](../hodgkin-huxley-equilibria-under-an-applied-curre/iss.md)
- [Leak reversal potential fixed by rest](../hodgkin-huxley-model/squid-el.md)
- [Arrowhead entries along the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/arrow-at.md)
- [Characteristic quartic](../hodgkin-huxley-equilibria-under-an-applied-curre/char-q.md)
- [Third Hurwitz determinant](../hodgkin-huxley-equilibria-under-an-applied-curre/hdet.md)

## Proof depends on

- [Taylor enclosure of the exponential](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md)

## Expansion

The derivative $\Delta_3'$ is an explicit expression in the rates, their first and second derivatives and $V$. Interval evaluation of the four coefficients and of $\Delta_3'$ on the $600$ intervals $[\frac j{100},\frac{j+1}{100}]$, with the Taylor enclosure of the exponential, gives $p_1>4.88$, $p_2>0.6$, $p_3>1.11$, $p_4>0.104$ and $\Delta_3'<-0.63$ on $[0,6]$. What is left is a formal proof of this evaluation.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definitions `Iss`, `arrowAt`, `Arrow.charQ` and `Arrow.hdet`, for the model and polynomial conventions.
- W. Zhang, V. Kirk, J. Sneyd and M. Wechselberger, [*Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3520151/), Journal of Mathematical Neuroscience 1 (2011), article 9, §2.1, discussion after (10), for the bifurcation reported at $I\approx 9.8$, as background.
- The bounds are derived here by interval arithmetic with outward rounding.
