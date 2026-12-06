# Williams's description of Itô's Brownian excursion measure

Under Itô's excursion measure restricted to positive excursions $n_+$, selecting the maximum height $M$ according to $(2M^2)^{-1}\,dM$ and running two independent $\mathrm{BES}^3$ processes up to height $M$ glued back-to-back reproduces $n_+$.

Let $n_+$ denote Itô's Brownian excursion measure restricted to positive excursions $U_+ = \{e \in U : e(u) > 0 \text{ for } 0 < u < \zeta(e)\}$, and let $M(e) = \sup_{0 \le u \le \zeta(e)} e(u)$ be the maximum height of an excursion $e \in U_+$. Then:

1. The pushforward of $n_+$ under $M$ has density $n_+(M \in dm) = \frac{1}{2 m^2}\, dm$ on $(0, \infty)$ (matching $n_+(M > x) = \frac{1}{2x}$ and $n(\sup |e| > x) = \frac{1}{x}$).

2. Conditionally on $M(e) = m > 0$, the excursion $e$ has the law obtained by taking two independent three-dimensional Bessel processes ($\mathrm{BES}^3$, defined as the Euclidean norm $\|W_t\|$ of a standard three-dimensional Brownian motion started at $0$) $R^{(1)}, R^{(2)}$, stopping each at its first hitting time $T_m^{(i)} = \inf\{t : R_t^{(i)} = m\}$, and concatenating $(R_t^{(1)})_{0 \le t \le T_m^{(1)}}$ with the time-reversed path $(R_{T_m^{(2)} - s}^{(2)})_{0 \le s \le T_m^{(2)}}$.

## Depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [First Ray–Knight theorem for Brownian local time at a hitting time](ray-knight-first-theorem.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../strong-markov-property-and-reflection-principle/strong-markov.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](ito-excursion-theorem-poisson-point-process.md)
- [First Ray–Knight theorem for Brownian local time at a hitting time](ray-knight-first-theorem.md)

## Expansion

Decompose Williams's theorem into three self-contained steps following Revuz–Yor Chapter XII:
1. **Bessel-3 definition and Doob $h$-transform:** identify $\mathrm{BES}^3$ as Brownian motion conditioned to stay positive via the harmonic function $h(x) = x$.
2. **Time reversal at the last exit / first hitting time:** prove Williams's time-reversal theorem equating $\mathrm{BES}^3$ up to $T_m$ with Brownian motion started at $m$ and killed upon hitting $0$, run backwards.
3. **Decomposition at the unique maximum:** apply the strong Markov property under the entrance law of $n_+$ to split positive excursions into independent pre-maximum and post-maximum $\mathrm{BES}^3$ segments.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 4, Theorem 4.5 (p. 499).
- D. Williams, *Path decomposition and continuity of local time for one-dimensional diffusions I*, Proc. London Math. Soc. (3) 28 (1974), 738–768, [DOI](https://doi.org/10.1112/plms/s3-28.4.738).
