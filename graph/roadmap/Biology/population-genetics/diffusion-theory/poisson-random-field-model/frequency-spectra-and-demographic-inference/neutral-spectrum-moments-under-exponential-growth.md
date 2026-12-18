# Moments of the neutral frequency spectrum under exponential growth

Let $\theta > 0$ and $R > 0$, and let $\mu_n(t) = \int_0^1 x^{n+1}(1 - x) f(x, t)\, dx$, $n = 0, 1, 2, \ldots$, be the [moments](moment-equations-for-the-frequency-spectrum.md) of the frequency spectrum $f$ of the neutral Wright–Fisher diffusion with exponentially growing relative population size $\rho(t) = e^{Rt}$, with drift $0$ and infinitesimal variance $x(1 - x)e^{-Rt}$, started with no derived allele at any locus, so that $\mu_n(0) = 0$ for every $n$. For $x > 0$ let $\mathrm{Ei}(-x) = -\int_x^\infty u^{-1} e^{-u}\, du$, write $a_k = \binom{k + 2}{2}$, and for $k \ge 0$ and $t \ge 0$ put

$$h_k(t) = \exp\Bigl(a_k\, \frac{e^{-Rt}}{R}\Bigr) \Bigl[\mathrm{Ei}\Bigl(-\frac{a_k}{R}\Bigr) - \mathrm{Ei}\Bigl(-a_k\, \frac{e^{-Rt}}{R}\Bigr)\Bigr].$$

Then $\mu_0 = \frac{\theta}{2R}\, h_0$, that is

$$\mu_0(t) = \frac{\theta}{2R}\, e^{e^{-Rt}/R} \Bigl[\mathrm{Ei}\Bigl(-\frac1R\Bigr) - \mathrm{Ei}\Bigl(-\frac{e^{-Rt}}{R}\Bigr)\Bigr],$$

and for every $n \ge 0$

$$\mu_n(t) = \sum_{k=0}^n c_{n,k}\, h_k(t),$$

where $c_{0,0} = \theta/(2R)$ and, for $n \ge 1$,

$$c_{n,k} = \frac{\binom{n + 1}{2}}{a_n - a_k}\, c_{n-1,k} \quad (0 \le k \le n - 1), \qquad c_{n,n} = -\sum_{k=0}^{n-1} c_{n,k}.$$

## Depends on

- [Forward equation and influx boundary condition for the allele frequency spectrum](forward-equation-for-the-frequency-spectrum.md)
- [Moment equations for the Wright–Fisher frequency spectrum under changing population size](moment-equations-for-the-frequency-spectrum.md)

## Proof depends on

- [Moments of the neutral frequency spectrum under changing population size](neutral-spectrum-moments-under-changing-size.md)

## Proof sketch

With $\rho(t) = e^{Rt}$ and $\mu_{n-1}$ given, the neutral solution for $\mu_n$ started at $0$ is $\Phi_n\mu_{n-1}$, where

$$\Phi_n h(t) = \binom{n + 1}{2}\, \frac{\int_0^t e^{-Rs} h(s) \exp\bigl(a_n \int_0^s e^{-Ru}\, du\bigr)\, ds}{\exp\bigl(a_n \int_0^t e^{-Rs}\, ds\bigr)},$$

so $\mu_n = \Phi_n \Phi_{n-1} \cdots \Phi_1 \mu_0$ (Section 6, (40)). The source states that a direct integration gives

$$\Phi_n h_k = \frac{\binom{n + 1}{2}}{a_n - a_k}\, [h_k - h_n] \qquad (k < n),$$

its (42), and hence (43)–(45).

## Remarks

In the source's model of recent human history (Section 9), time is measured in units of $2N_0 = 20{,}000$ generations, growth starts at $t = 0$ at the scaled rate $R = 40$, and the present is $t = 0.3$. With the neutral equilibrium spectrum $g(x, 0) = \theta(1 - x)$ at time $0$, (54), the source splits $\mu_0$, half the expected total heterozygosity, into the part from the alleles present at time $0$, which solves $\mu_0' = -e^{-Rt}\mu_0$ from $\theta/2$, (56), and the part from the mutations arising after time $0$, which solves $\mu_0' = \theta/2 - e^{-Rt}\mu_0$ from $0$, (57). At $t = 0.3$ it finds about $0.49\theta$ and $0.15\theta$, and its abstract states that approximately 30% of the expected total heterozygosity of neutral loci is attributable to the mutations that arose since the onset of growth.

The source writes $\mu_0 = \frac{1}{2R} h_0$ and $c_{0,0} = \frac{1}{2R}$ after (41) and (43), without the factor $\theta$ of its (39), and gives the range of (44) as "$1 \le i \le n - 1$"; its examples (46) and (47) compute $c_{1,0}$ and $c_{2,0}$ from the recursion with $k = 0$, and their values carry no factor $\theta$ either.

## Expansion

Derived on this page, not stated in the source:

- Each $h_k$ is the solution of $h_k' = R - a_k e^{-Rt} h_k$ with $h_k(0) = 0$, from which (42) can be checked by differentiation.
- With $c_{0,0} = \theta/(2R)$, as (39) requires, the recursion gives $c_{1,0} = \theta/(4R)$, $c_{1,1} = -\theta/(4R)$, $c_{2,0} = 3\theta/(20R)$, $c_{2,1} = -\theta/(4R)$ and $c_{2,2} = \theta/(10R)$, the values of (46) and (47) multiplied by $\theta$.
- The equation (57) from $0$ is that of $\mu_0$ above with $R = 40$, so the second part of the split is $\mu_0$ above. The source's values give the ratio $0.15/0.49 \approx 0.31$ of the second part to the first, with which the abstract's "approximately 30%" agrees; the share of the second part in the total is $0.15/0.64 \approx 0.23$.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, abstract, Section 6, (38)–(47), and Section 9, (54), (56) and (57). Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
