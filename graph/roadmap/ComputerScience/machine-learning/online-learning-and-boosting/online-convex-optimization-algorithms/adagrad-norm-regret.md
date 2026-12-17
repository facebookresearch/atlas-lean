# AdaGrad-Norm: data-dependent regret $\sqrt2\, D \sqrt{\varepsilon + \sum \|g_t\|^2}$ without knowing G or T

Let $K$ be a set of diameter at most $D > 0$ in a real inner product space, and let $P$ be a map with values in $K$ such that $\|P(y) - z\| \le \|y - z\|$ for every $y$ and every $z \in K$ (for example the Euclidean projection onto a closed nonempty convex $K$). Let the losses $f_t$ have subgradient maps $g_t$ on $K$: $f_t(x) + \langle g_t(x), y - x\rangle \le f_t(y)$ for $x, y \in K$. [AdaGrad-Norm](../anytime-online-gradient-descent/adagrad-norm-iter.md) runs from $x_0 \in K$ with $x_{t+1} = P(x_t - \eta_t g_t(x_t))$ and the adaptive step $\eta_t = \gamma/\sqrt{S_t}$, where $S_t = \varepsilon + \sum_{s \le t}\|g_s(x_s)\|^2$ accumulates the observed squared subgradient norms, $\varepsilon \ge 0$, and the step is $0$ when $S_t = 0$. With $\gamma = D/\sqrt2$, for every $u \in K$ and every $T$,

$$
\sum_{t<T}(f_t(x_t) - f_t(u)) \le \sqrt2\, D\sqrt{\varepsilon + \sum_{t<T}\|g_t(x_t)\|^2} - \frac{D}{\sqrt2}\sqrt{\varepsilon}.
$$

In particular, if $\varepsilon = 0$ and $\|g_t(x)\| \le G$ for every round $t$ and every $x \in K$, the regret is at most $\sqrt2\, GD\sqrt{T}$, without prior knowledge of $G$ or $T$.

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019, arXiv:1912.13213v10, Section 4.2.1, Theorem 4.14: the case $\varepsilon = 0$ of the bound, for a closed nonempty convex set in $\mathbb{R}^d$ with the Euclidean projection and convex losses; the general $K$ and $P$, the offset $\varepsilon$, the term $-\frac{D}{\sqrt2}\sqrt\varepsilon$ and the bound $\sqrt2\,GD\sqrt T$ are derived here.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
