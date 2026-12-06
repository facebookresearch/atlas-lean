# Itô versus Stratonovich integral of Brownian motion

Combining uniform-mesh Brownian quadratic variation with the discrete telescoping identities gives the exact $L^2$ limits $\int_0^T B_t\,dB_t = \frac{1}{2}B_T^2 - \frac{1}{2}T$ for the left-point Itô sum and $\int_0^T B_t \circ dB_t = \frac{1}{2}B_T^2$ for the midpoint Stratonovich sum.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$, fix $T > 0$, and for each integer $n \ge 1$ let $t_k = kT/n$ ($0 \le k \le n$) and $\Delta B_k = B_{t_{k+1}} - B_{t_k}$. Define the left-point Itô approximant and the trapezoidal Stratonovich approximant

$$
I_n^{\mathrm{It\hat{o}}} = \sum_{k=0}^{n-1} B_{t_k}\, \Delta B_k, \qquad I_n^{\mathrm{Strat}} = \sum_{k=0}^{n-1} \frac{B_{t_k} + B_{t_{k+1}}}{2}\, \Delta B_k.
$$

Then:

1. For every $n \ge 1$, the telescoping identity gives $I_n^{\mathrm{Strat}} = \frac{1}{2}B_T^2$ identically, while

    $$
    I_n^{\mathrm{It\hat{o}}} - \left(\frac{1}{2}B_T^2 - \frac{1}{2}T\right) = \frac{1}{2}(T - Q_n).
    $$

2. By the exact variance $\operatorname{Var}(Q_n) = 2T^2/n$,

    $$
    \mathbb{E}\left[\left(I_n^{\mathrm{It\hat{o}}} - \left(\frac{1}{2}B_T^2 - \frac{1}{2}T\right)\right)^2\right] = \frac{1}{4}\operatorname{Var}(Q_n) = \frac{T^2}{2n} \to 0 \qquad (n \to \infty).
    $$

3. Consequently, the Itô and Stratonovich integrals on $[0, T]$ exist in $L^2(\mathbb{P})$ and satisfy

    $$
    \int_0^T B_t\, dB_t = \frac{1}{2}B_T^2 - \frac{1}{2}T, \qquad \int_0^T B_t \circ dB_t = \frac{1}{2}B_T^2,
    $$

    differing by the non-zero Itô correction $\frac{1}{2}\langle B \rangle_T = \frac{1}{2}T$. The genuine midpoint sum $\sum_{k=0}^{n-1} B_{(t_k+t_{k+1})/2}\,\Delta B_k$ has the same $L^2$ limit $\frac{1}{2}B_T^2$, since its difference from $I_n^{\mathrm{Strat}}$ has mean $0$ and variance $T^2/(4n) \to 0$.

## Depends on

- [Existence of Brownian motion](../../construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Exact mean and variance of uniform-mesh Brownian quadratic variation](uniform-mesh-brownian-quadratic-variation-moments.md)
- [Discrete telescoping identities for left-point and midpoint Riemann sums](discrete-ito-stratonovich-telescoping-identities.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Exact mean and variance of uniform-mesh Brownian quadratic variation](uniform-mesh-brownian-quadratic-variation-moments.md)
- [Discrete telescoping identities for left-point and midpoint Riemann sums](discrete-ito-stratonovich-telescoping-identities.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.2, Example 3.2.10 and Section 3.3.
- P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stochastic Modelling and Applied Probability 21, Springer (2005), [Springer](https://link.springer.com/book/10.1007/978-3-662-10061-5), Chapter II, Section 7 (Fisk–Stratonovich integral).
