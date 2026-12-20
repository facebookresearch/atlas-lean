# Fourth-order Taylor local limit of one-dimensional nonlocal diffusion

For $u \in C^4(\mathbb{R})$ with bounded fourth derivative and a symmetric nonnegative kernel $c$ normalized by $\int_{-1}^1 t^2 c(t)\,dt = 2$, the 1D nonlocal diffusion operator satisfies $L_\delta u(x) = u''(x) + O(\delta^2)$ as $\delta \to 0^+$ with explicit remainder bound $\frac{\delta^2}{24} M_4 \|u^{(4)}\|_\infty$.

Let $\delta > 0$, let $c : [-1, 1] \to [0, \infty)$ be measurable, even ($c(-t) = c(t)$ a.e.), and normalized by $\int_{-1}^1 t^2 c(t)\,dt = 2$, and set the fourth moment

$$
M_4 = \int_{-1}^{1} t^4 c(t)\,dt \in (0, 2].
$$

Because $t^4 \le t^2$ on $[-1, 1]$, one has $M_4 \le 2$ automatically. Let $u \in C^4(\mathbb{R})$ with $\|u^{(4)}\|_{L^\infty(\mathbb{R})} < \infty$, and take $L_\delta u$ in its symmetrized second-difference form (which equals $\delta^{-3} \int_{-\delta}^\delta (u(x+s)-u(x)) c(s/\delta)\,ds$ when $c \in L^1([-1, 1])$). Then for every $x \in \mathbb{R}$:

**(1) Quantitative $O(\delta^2)$ local limit.**

$$
\bigl| L_\delta u(x) - u''(x) \bigr| \le \frac{\delta^2}{24} M_4 \,\|u^{(4)}\|_{L^\infty([x-\delta,\, x+\delta])}.
$$

**(2) Exact leading-order expansion.** If $u^{(4)}$ is continuous at $x$, then as $\delta \to 0^+$,

$$
L_\delta u(x) = u''(x) + \frac{\delta^2}{24} M_4 \,u^{(4)}(x) + o(\delta^2).
$$

**(3) Constant-kernel specialization.** For the constant normalized kernel $c(t) = 3\,\mathbf{1}_{[-1, 1]}(t)$, one has $\int_{-1}^1 3 t^2\,dt = 2$ and $M_4 = \int_{-1}^1 3 t^4\,dt = \frac{6}{5}$, so both $L_\delta u$ and the continuum Fourier symbol $\sigma_\delta(k)$ of $-L_\delta$ satisfy

$$
L_\delta u(x) = u''(x) + \frac{\delta^2}{20} u^{(4)}(x) + o(\delta^2), \qquad \sigma_\delta(k) = \frac{6}{\delta^2}\left(1 - \frac{\sin(k\delta)}{k\delta}\right) = k^2 - \frac{\delta^2}{20} k^4 + O(\delta^4 k^6).
$$

## Depends on

- [One-dimensional uniform-grid nonlocal diffusion discretizations](nonlocal-1d-uniform-grid-p0-and-p1-discretizations.md)

## Proof depends on

- [One-dimensional uniform-grid nonlocal diffusion discretizations](nonlocal-1d-uniform-grid-p0-and-p1-discretizations.md)

## Sources

- [X. Tian and Q. Du, *Analysis and Comparison of Different Approximations to Nonlocal Diffusion and Linear Peridynamic Equations*, SIAM J. Numer. Anal. 51(6) (2013), 3458–3482](https://doi.org/10.1137/13091631x), Section 2.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 2, Section 2.1.
