# Selberg's central limit theorem for $\log |\zeta(1/2 + it)|$

As $t$ varies uniformly on $[T, 2T]$, the normalized logarithm $\log|\zeta(\tfrac{1}{2} + it)| / \sqrt{\tfrac{1}{2}\log\log T}$ converges unconditionally in distribution to a standard normal random variable as $T \to \infty$.

For every pair of real numbers $a < b$,

$$
\lim_{T \to \infty} \frac{1}{T} \operatorname{meas}\!\left\{t \in [T, 2T] : \frac{\log\left|\zeta\!\left(\tfrac{1}{2} + it\right)\right|}{\sqrt{\tfrac{1}{2}\log\log T}} \in [a, b]\right\} = \frac{1}{\sqrt{2\pi}} \int_a^b e^{-x^2 / 2}\,dx,
$$

where $\operatorname{meas}$ denotes one-dimensional Lebesgue measure (the critical-line zeros of $\zeta$ form a countable, hence measure-zero, set). More generally, for every axis-aligned rectangle $E \subset \mathbb{R}^2$, the joint distribution of $\bigl(\log|\zeta(\tfrac{1}{2} + it)|,\, \arg \zeta(\tfrac{1}{2} + it)\bigr) / \sqrt{\tfrac{1}{2}\log\log T}$ for $t \in [T, 2T]$ converges unconditionally to the bivariate standard Gaussian $\frac{1}{2\pi}\iint_E e^{-(x^2 + y^2)/2}\,dx\,dy$ with independent components.

## Depends on

- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)
- [Argument function $S(T)$ of the Riemann zeta function](../explicit-formulas-and-zero-distribution/argument-function-s-of-t.md)

## Proof depends on

- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)
- [Argument function $S(T)$ of the Riemann zeta function](../explicit-formulas-and-zero-distribution/argument-function-s-of-t.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)
- [Ingham's zero-density estimate for the Riemann zeta function](../explicit-formulas-and-zero-distribution/ingham-zero-density-estimate.md)
- [Hardy–Littlewood–Ingham asymptotic for the second moment of zeta](hardy-littlewood-second-moment.md)

## Expansion

Break the proof into (following the modern unconditional proof of Radziwiłł–Soundararajan 2017): (1) shifting right from $\sigma = \tfrac{1}{2}$ to $\sigma_0 = \tfrac{1}{2} + \frac{W}{\log T}$ with $W = (\log\log\log T)^4$, showing via zero-density estimates and mollified mean squares that $\log|\zeta(\tfrac{1}{2} + it)| - \log|\zeta(\sigma_0 + it)| = o(\sqrt{\log\log T})$ outside a set of $t \in [T, 2T]$ of measure $o(T)$; (2) approximating $\log|\zeta(\sigma_0 + it)|$ by the real part of a short Dirichlet polynomial $\mathcal{P}(t) = \sum_{p \le X} p^{-\sigma_0 - it}$ (with $X = T^{1/(\log\log\log T)^2}$) by constructing an auxiliary mollifier $M(s)$ such that $\zeta(\sigma_0 + it) M(\sigma_0 + it) \approx 1$ in $L^2[T, 2T]$; and (3) computing all fixed moments of $\operatorname{Re}\,\mathcal{P}(t)$ by orthogonality of $p^{-it}$ over $[T, 2T]$ to match the Gaussian moments of variance $\tfrac{1}{2}\log\log T + O(\log\log\log T)$ and invoking the method of moments.

## Sources

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturvid. 48 (1946), no. 5, 89–155, Theorem 1; reprinted in *Collected Papers*, Vol. I, Springer (1989), pp. 214–280.
- M. Radziwiłł and K. Soundararajan, *Selberg's central limit theorem for $\log|\zeta(\tfrac{1}{2} + it)|$*, [Enseign. Math. (2) 63 (2017), no. 1–2, 1–19](https://doi.org/10.4171/LEM/63-1/2-1).
