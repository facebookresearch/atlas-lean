# Meyer–Tanaka formula for convex functions of Brownian motion

For every convex function $f : \mathbb{R} \to \mathbb{R}$ with left derivative $f'_-$ and second-derivative Radon measure $\mu_f = f''$, $f(B_t)$ expands into a Brownian stochastic integral plus $\frac{1}{2}\int_{\mathbb{R}} L_t^a\,\mu_f(da)$.

Let $f : \mathbb{R} \to \mathbb{R}$ be convex, let $f'_-$ denote its left-continuous left derivative, and let $\mu_f$ be the nonnegative Radon measure on $\mathbb{R}$ defined by $\mu_f([a, b)) = f'_-(b) - f'_-(a)$ for $a < b$ (the distributional second derivative of $f$). Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with jointly continuous local time $(L_t^a)$. Then almost surely, for all $t \ge 0$,

$$
f(B_t) = f(B_0) + \int_0^t f'_-(B_s)\, dB_s + \frac{1}{2}\int_{\mathbb{R}} L_t^a\, \mu_f(da).
$$

In particular, every convex function of Brownian motion is a continuous semimartingale; taking $f(x) = |x - a|$ ($\mu_f = 2\delta_a$) recovers Tanaka's formula, and taking $f \in C^2$ recovers Itô's formula via the occupation-times density formula.

## Depends on

- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula for Brownian motion](occupation-times-density-formula.md)

## Proof depends on

- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)
- [Occupation-times density formula for Brownian motion](occupation-times-density-formula.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VI, Section 1, Theorem 1.5 (p. 223).
- J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in Mathematics 274, Springer (2016), [Springer](https://link.springer.com/book/10.1007/978-3-319-31089-3), Chapter 9, Theorem 9.5.
