# Diagonal AdaGrad on a box: per-coordinate adaptive regret

Let $I$ be a finite index set and $B = \prod_{i \in I}[l_i, r_i] \subseteq \mathbb{R}^I$ a box with $r_i - l_i \le D$ for all $i$, where $D > 0$, and let $\varepsilon \ge 0$. Consider the [online convex optimization protocol](online-convex-optimization-and-projected-ogd.md) with losses $f_t : \mathbb{R}^I \to \mathbb{R}$, $t = 0, 1, 2, \dots$, and maps $g_t : \mathbb{R}^I \to \mathbb{R}^I$ that are subgradients on $B$: $f_t(x) + \sum_i g_t(x)_i(y_i - x_i) \le f_t(y)$ for all $x, y \in B$. [Diagonal AdaGrad](../anytime-online-gradient-descent/diagonal-ada-grad-iter.md) starts at a point $x_0 \in B$ and updates each coordinate separately,

$$
x_{t+1,i} = \mathrm{clamp}_{[l_i, r_i]}\Big(x_{t,i} - \gamma\, \frac{g_t(x_t)_i}{\sqrt{\varepsilon + \sum_{s \le t} g_s(x_s)_i^2}}\Big),
$$

where $\mathrm{clamp}_{[l_i, r_i]}(z) = \max(l_i, \min(r_i, z))$ and a quotient with zero denominator is $0$. With $\gamma = D/\sqrt2$, for every $u \in B$ and every $T$:

1. the regret satisfies

    $$
    \sum_{t<T}(f_t(x_t) - f_t(u)) \le \sqrt2\, D\sum_{i \in I}\sqrt{\varepsilon + \sum_{t<T} g_t(x_t)_i^2} - \frac{D}{\sqrt2}\,|I|\sqrt{\varepsilon};
    $$

2. for the run with $\varepsilon = 0$, the regret is at most the dense bound $\sqrt2\, D\sqrt{|I|\sum_{i \in I}\sum_{t<T} g_t(x_t)_i^2}$.

## Sources

- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019, arXiv:1912.13213v10: Section 4.2.4, Algorithm 4.1, Theorem 4.32 and equation (4.5). Theorem 4.32 uses the side lengths $D_i = b_i - a_i$ in the steps and gives $\sqrt2 \sum_i D_i \sqrt{\sum_t g_{t,i}^2}$ for convex losses subdifferentiable on the box; the common bound $D$, the offset $\varepsilon$ with the term $-(D/\sqrt2)|I|\sqrt\varepsilon$, and part 2 are derived here.
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
