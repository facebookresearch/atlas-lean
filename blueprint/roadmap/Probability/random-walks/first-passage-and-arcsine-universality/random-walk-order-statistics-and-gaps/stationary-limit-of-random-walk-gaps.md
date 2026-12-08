# Stationary limit of the first gap for finite-variance symmetric random walks

For any continuous symmetric i.i.d. random walk with finite step variance $\sigma^2 \in (0, \infty)$, the first gap $d_{1,n} = M_{1,n} - M_{2,n}$ converges in distribution as $n \to \infty$ to a non-degenerate stationary random variable $d_1^{\infty}$ expressed explicitly through the Pollaczek–Spitzer renewal function.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with continuous symmetric density $f$, characteristic function $\hat{f}(k)$, and finite variance $0 < \sigma^2 = \mathbb{E}[X_1^2] < \infty$. Let $U : [0, \infty) \to [0, \infty)$ be the right-continuous nondecreasing function with $U(0^-) = 0$ and atom $U(0) = 1$ uniquely characterized by the Laplace–Stieltjes transform

$$
\int_{[0, \infty)} e^{-\lambda y}\,dU(y) = \exp\!\left(-\frac{\lambda}{\pi} \int_0^{\infty} \frac{\ln\bigl(1 - \hat{f}(k)\bigr)}{\lambda^2 + k^2}\,dk\right) \qquad (\lambda > 0).
$$

At every continuity point $y \ge 0$, $U$ equals the Abelian limit

$$
U(y) = \lim_{s \to 1^-} \sqrt{1 - s} \sum_{m=0}^{\infty} s^m \,\mathbb{P}(M_m \le y),
$$

and grows linearly as $U(y) \sim \frac{\sqrt{2}}{\sigma} y$ as $y \to \infty$. Then for every $\delta \ge 0$,

$$
\lim_{n \to \infty} \mathbb{P}(d_{1,n} > \delta) = \left(\int_0^{\infty} f(\delta + y)\,U(y)\,dy\right)^2,
$$

defining a proper probability distribution on $(0, \infty)$ (since $c(0) = \int_0^{\infty} f(y) U(y)\,dy = 1$ and $c(\delta) \to 0$ as $\delta \to \infty$). Thus, unlike $M_{1,n}$ which grows as $\sqrt{n}$, the gap $d_{1,n}$ remains $O(1)$ as $n \to \infty$ and retains a non-universal law depending on the full jump density $f$.

## Depends on

- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)

## Proof depends on

- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)
- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013), 070601, [APS](https://doi.org/10.1103/PhysRevLett.111.070601).
- G. Schehr and S. N. Majumdar, *Universal order statistics of random walks*, Phys. Rev. Lett. 108 (2012), 040601, [APS](https://doi.org/10.1103/PhysRevLett.108.040601).
- G. Schehr and S. N. Majumdar, *Exact record and order statistics of random walks via first-passage ideas*, in *First-Passage Phenomena and Their Applications*, World Scientific (2014), Chapter 10, [World Scientific](https://doi.org/10.1142/9789814590297_0010).
