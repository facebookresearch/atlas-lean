# The squid steady-state current on the Hopf bracket

Let $V$ be the depolarization from rest in mV and $I_\infty(V)$ the [squid steady-state current](../hodgkin-huxley-equilibria-under-an-applied-curre/iss.md) in µA/cm², with the leak reversal potential that gives $I_\infty(0)=0$. For every $V$ with $5.34585639\le V\le5.34585640$,

$$
9.77966<I_\infty(V)<9.77967 .
$$

## Depends on

- [Squid steady-state current–voltage relation](../hodgkin-huxley-equilibria-under-an-applied-curre/iss.md)
- [Leak reversal potential fixed by rest](../hodgkin-huxley-model/squid-el.md)

## Proof depends on

- [Taylor enclosure of the exponential](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exp-interval.md)

## Expansion

Interval evaluation of $I_\infty$ on the whole voltage interval, with the Taylor enclosure of the exponential, gives $9.779661<I_\infty(V)<9.779662$; the leak reversal potential satisfies $10.59892<E_L<10.59893$. What is left is a formal proof of this evaluation.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definitions `Iss`, `arrowAt`, `Arrow.charQ` and `Arrow.hdet`, for the model and polynomial conventions.
- W. Zhang, V. Kirk, J. Sneyd and M. Wechselberger, [*Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3520151/), Journal of Mathematical Neuroscience 1 (2011), article 9, §2.1, discussion after (10), for the bifurcation reported at $I\approx 9.8$, as background.
- The enclosure is derived here by interval arithmetic with outward rounding.
