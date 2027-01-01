# Identity theorem for analytic functions

Let $\mathbb K$ be a nontrivially normed field, $E$ a normed space over $\mathbb K$, and $U \subseteq \mathbb K$ a preconnected set, and let $f, g : \mathbb K \to E$ be analytic at every point of $U$. If $z_0 \in U$ and every punctured neighbourhood of $z_0$ contains a point $z$ with $f(z) = g(z)$, then $f = g$ on $U$. In particular, with $g = 0$, if the zeros of $f$ accumulate at a point of $U$, then $f$ vanishes on $U$ (Mathlib, `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`).
