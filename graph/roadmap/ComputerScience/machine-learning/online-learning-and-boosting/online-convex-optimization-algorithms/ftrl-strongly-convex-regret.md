# FTRL with a strongly convex regularizer: regret $\psi(u) - \psi(x_0) + \sum L_t^2/(2\mu)$

Let $K$ be a subset of a real normed space, let $\psi$ be $\mu$-strongly convex on $K$ with $\mu > 0$, let the losses $\ell_t$ be convex on $K$, and let the numbers $L_t$ satisfy $\ell_t(x_t) - \ell_t(y) \le L_t\|x_t - y\|$ for every $y \in K$. Then every [FTRL run](is-ftrlrun.md) $(x_t)$ on $K$ satisfies, for every $u \in K$ and every $T$,

$$\sum_{t<T}\bigl(\ell_t(x_t) - \ell_t(u)\bigr) \le \psi(u) - \psi(x_0) + \sum_{t<T}\frac{L_t^2}{2\mu}.$$

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019.
- Elad Hazan, "Introduction to Online Convex Optimization", second edition, MIT Press, 2022, Theorem 5.2. The fixed-norm form above, with its sharper constant, is derived here.
