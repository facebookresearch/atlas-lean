# Signs of the squid Hurwitz determinant at the ends of the Hopf bracket

Let $V$ be the depolarization from rest in mV, $I_\infty(V)$ the squid steady-state current in µA/cm² with the leak reversal potential that gives $I_\infty(0)=0$, $p_1(V),\dots,p_4(V)$ the coefficients of the characteristic quartic $z^4+p_1z^3+p_2z^2+p_3z+p_4$ of the Jacobian at the equilibrium at voltage $V$, and $\Delta_3=p_1p_2p_3-p_3^2-p_1^2p_4$.

Then

$$
\Delta_3(5.34585639)>0>\Delta_3(5.34585640).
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

Interval evaluation of $\Delta_3$ at the two rational voltages, with the Taylor enclosure of the exponential, gives

$$
2.88\cdot10^{-8}<\Delta_3(5.34585639)<2.89\cdot10^{-8},\qquad -1.24\cdot10^{-8}<\Delta_3(5.34585640)<-1.23\cdot10^{-8}.
$$

The values are close to zero, so the evaluation needs an absolute accuracy well below $10^{-8}$. What is left is a formal proof of this evaluation.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definitions `Iss`, `arrowAt`, `Arrow.charQ` and `Arrow.hdet`, for the model and polynomial conventions.
- W. Zhang, V. Kirk, J. Sneyd and M. Wechselberger, [*Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3520151/), Journal of Mathematical Neuroscience 1 (2011), article 9, §2.1, discussion after (10), for the bifurcation reported at $I\approx 9.8$, as background.
- The signs are derived here by interval arithmetic with outward rounding.
