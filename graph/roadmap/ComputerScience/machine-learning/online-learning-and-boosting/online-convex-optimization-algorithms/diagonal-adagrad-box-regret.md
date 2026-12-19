# Diagonal AdaGrad on a box: per-coordinate adaptive regret

Let $I$ be finite, let $B = \prod_{i \in I}[l_i, r_i] \subseteq \mathbb{R}^I$ be a box with $r_i - l_i \le D$ for all $i$, $D > 0$, $\varepsilon \ge 0$, and let subgradients $g_t$ satisfy $f_t(x) + \sum_i g_t(x)_i(y_i - x_i) \le f_t(y)$ on $B$. Starting from $x_0 \in B$, [diagonal AdaGrad updates](../anytime-online-gradient-descent/diagonal-ada-grad-iter.md) each coordinate separately, $x_{t+1,i} = \mathrm{clamp}_{[l_i, r_i]}\big(x_{t,i} - \gamma\, g_t(x_t)_i/\sqrt{\varepsilon + \sum_{s \le t} g_s(x_s)_i^2}\big)$. If the denominator is zero, leave that coordinate unchanged. With $\gamma = D/\sqrt2$, for every $u \in B$,

$$
\sum_{t<T}(f_t(x_t) - f_t(u)) \le \sqrt2\, D\sum_{i \in I}\sqrt{\varepsilon + \sum_{t<T} g_t(x_t)_i^2} - \frac{D}{\sqrt2}\,|I|\sqrt{\varepsilon}.
$$

For $\varepsilon=0$, Cauchy–Schwarz bounds this by $\sqrt{2}\,D\sqrt{|I|\sum_i\sum_{t<T}g_{t,i}^2}$, where $g_{t,i}=g_t(x_t)_i$.

## Proof sketch

For $T=0$ the bound is immediate. In each coordinate put $S_{t,i}=\varepsilon+\sum_{s=0}^{t}g_s(x_s)_i^2$. Clamping keeps every iterate in the box and cannot increase its distance from the comparator in that coordinate. For $S_{t,i}>0$, apply the one-round descent inequality with step $\gamma/\sqrt{S_{t,i}}$, as in [projected online gradient descent](online-convex-optimization-and-projected-ogd.md). For $S_{t,i}=0$, the coordinate's linearized regret contribution is zero. Telescope the squared distances with the nondecreasing weights $\sqrt{S_{t,i}}/(2\gamma)$, using the bound $D$ on the distance in each coordinate. The square-root telescoping lemma bounds the remaining sum of $g_t(x_t)_i^2/\sqrt{S_{t,i}}$, with a zero term when $S_{t,i}=0$. Sum over the coordinates and apply the subgradient inequality.

## Sources

- F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213v10, §4.2.4, Algorithm 4.1, Theorem 4.32 and Eq. (4.5) (zero offset and coordinate-specific side lengths).
- Elad Hazan, "Introduction to Online Convex Optimization", MIT Press, 2022.
