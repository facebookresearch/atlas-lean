# Itô's theorem on the Poisson point process of Brownian excursions

The Brownian excursion point process $(s, e_s)_{s > 0}$ is a Poisson point process on $(0, \infty) \times U$ with intensity $ds \otimes n(de)$, where Itô's $\sigma$-finite excursion measure $n$ gives $n(\zeta \in dt) = (2\pi t^3)^{-1/2}\,dt$ and $n(\sup |e| > x) = 1/x$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ and excursion point process $\mathcal{N} = \sum_{s > 0 : \tau_s > \tau_{s-}} \delta_{(s, e_s)}$ on $(0, \infty) \times U$. Then there exists a unique $\sigma$-finite measure $n$ on $(U, \mathcal{U})$, called **Itô's excursion measure**, such that:

1. **Poisson point process:** $\mathcal{N}$ is a Poisson random measure on $(0, \infty) \times U$ with intensity measure $\operatorname{Leb}_{(0, \infty)} \otimes n$, and $n$ is symmetric under sign reflection $e \mapsto -e$.

2. **Exact lifetime and maximum laws:** for every $t > 0$ and $x > 0$ (under Tanaka local-time normalization $L_t^0$),

    $$
    n(\zeta > t) = \sqrt{\frac{2}{\pi t}}, \qquad n(\zeta \in dt) = \frac{dt}{\sqrt{2\pi t^3}}, \qquad n\Bigl(\sup_{u \ge 0} |e(u)| > x\Bigr) = \frac{1}{x}.
    $$

3. **Markov entrance law:** under $n$, given $e(\varepsilon)$ at $\varepsilon > 0$ on $\{\zeta > \varepsilon\}$, $(e(\varepsilon + u))_{u \ge 0}$ evolves as a Brownian motion killed upon hitting $0$.

## Depends on

- [Counting measure of a finite tuple of points](../../../point-processes/poisson-point-processes/counting-measure.md)
- [Point counts of a Poisson point process are Poisson](../../../point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)

## Proof depends on

- [Counting measure of a finite tuple of points](../../../point-processes/poisson-point-processes/counting-measure.md)
- [Point counts of a Poisson point process are Poisson](../../../point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Strong Markov property of Brownian motion](../../strong-markov-property-and-reflection-principle/strong-markov.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)
- [Brownian excursion space and excursion point process](ito-excursion-point-process.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 2, Theorem 2.4 and Section 4, Theorem 4.2 (pp. 481–496).
- K. Itô, *Poisson point processes attached to Markov processes*, Proc. Sixth Berkeley Symp. Math. Statist. Probab. Vol. 3 (1972), 225–239.
