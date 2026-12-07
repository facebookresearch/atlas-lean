# Hardy–Littlewood–Ingham asymptotic for the second moment of zeta

The second moment of the Riemann zeta function on the critical line satisfies $\int_0^T |\zeta(\tfrac{1}{2} + it)|^2\,dt = T \log\frac{T}{2\pi} + (2\gamma - 1) T + O(T^{1/2}\log T)$ as $T \to \infty$, where $\gamma$ is the Euler–Mascheroni constant.

For every real $T \ge 2$, the second moment $I_1(T) = \int_0^T |\zeta(\tfrac{1}{2} + it)|^2\,dt$ satisfies

$$
\int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^2 dt = T \log \frac{T}{2\pi} + (2\gamma - 1) T + O\!\left(T^{1/2} \log T\right)
= T \log T + \bigl(2\gamma - 1 - \log(2\pi)\bigr) T + O\!\left(T^{1/2} \log T\right),
$$

with an absolute implied constant, where $\gamma = \lim_{N \to \infty}\bigl(\sum_{n=1}^N \frac{1}{n} - \log N\bigr)$ is the Euler–Mascheroni constant. The leading asymptotic $I_1(T) \sim T\log T$ is due to Hardy and Littlewood (1918), and the exact secondary term and $O(T^{1/2}\log T)$ remainder are due to Ingham (1926).

## Depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)
- [Perron bound](../../../dirichlet-l-functions/perron-s-formula/perron-bound.md)

## Expansion

Break the proof into: (1) proving the approximate functional equation for $\zeta(\tfrac{1}{2} + it)$ (Hardy–Littlewood, Theorem 4.13 of Titchmarsh) representing $\zeta(\tfrac{1}{2} + it)$ as $\sum_{n \le \sqrt{t/(2\pi)}} n^{-1/2 - it} + \chi(\tfrac{1}{2} + it)\sum_{n \le \sqrt{t/(2\pi)}} n^{-1/2 + it} + O(t^{-1/4})$; (2) squaring and integrating termwise over $[T_0, T]$, isolating the diagonal sum $2 \sum_{n \le \sqrt{T/(2\pi)}} \frac{T - 2\pi n^2}{n}$ which evaluates by Euler–Maclaurin summation to $T\log\frac{T}{2\pi} + (2\gamma - 1)T + O(T^{1/2})$; and (3) bounding the off-diagonal oscillatory integrals $\int n^{-1/2 - it} m^{-1/2 + it}\,dt$ for $m \ne n$ and the cross-term integral involving $\chi(\tfrac{1}{2} + it)$ by first-derivative exponential integral estimates to obtain the $O(T^{1/2}\log T)$ remainder.

## Sources

- G. H. Hardy and J. E. Littlewood, *Contributions to the theory of the Riemann zeta-function and the theory of the distribution of primes*, [Acta Math. 41 (1918), 119–196](https://doi.org/10.1007/BF02422942), Theorem 2.41.
- A. E. Ingham, *Mean-value theorems in the theory of the Riemann zeta-function*, [Proc. London Math. Soc. (2) 27 (1926), 273–300](https://doi.org/10.1112/plms/s2-27.1.273), Theorem A.
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Chapter 7, Section 7.4, pp. 142–144.
