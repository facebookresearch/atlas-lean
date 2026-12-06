# Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials

For a continuous local martingale $M$ with $M_0 = 0$, either Novikov's condition $\mathbb{E}[\exp(\frac{1}{2}\langle M \rangle_\infty)] < \infty$ or Kazamaki's weaker condition ensures that $\mathcal{E}(M)$ is a uniformly integrable martingale.

Let $M$ be a continuous local martingale with $M_0 = 0$ on a filtered probability space satisfying the usual conditions, and let $\mathcal{E}(M)$ be its Doléans–Dade stochastic exponential.

1. **Kazamaki's criterion:** If $\exp(\frac{1}{2} M)$ is a submartingale of class (D) (equivalently, $\{\exp(\frac{1}{2}M_\tau) : \tau \text{ finite stopping time}\}$ is uniformly integrable), then $\mathcal{E}(M)$ is a uniformly integrable martingale.

2. **Novikov's criterion:** If

    $$
    \mathbb{E}\left[\exp\left(\frac{1}{2}\langle M \rangle_\infty\right)\right] < \infty,
    $$

    then $\mathcal{E}(M)$ is a uniformly integrable martingale (and in particular, if $\mathbb{E}[\exp(\frac{1}{2}\langle M \rangle_T)] < \infty$ for a finite horizon $T > 0$, then $(\mathcal{E}(M)_t)_{0 \le t \le T}$ is a true martingale with $\mathbb{E}[\mathcal{E}(M)_T] = 1$). The constant $\frac{1}{2}$ in the exponent is sharp.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](doleans-dade-stochastic-exponential.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Doléans–Dade stochastic exponential of a continuous local martingale](doleans-dade-stochastic-exponential.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VIII, Section 1, Proposition 1.14 and Proposition 1.15.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.5, Proposition 3.5.12.
- A. A. Novikov, *On an identity for stochastic integrals*, Theory Probab. Appl. 17 (1972), 717–720, [DOI](https://doi.org/10.1137/1117088).
