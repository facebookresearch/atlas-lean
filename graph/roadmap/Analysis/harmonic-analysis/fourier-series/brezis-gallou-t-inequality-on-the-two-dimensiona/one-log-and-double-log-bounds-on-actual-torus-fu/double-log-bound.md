# Double-log bound with coefficient $a$ and constant $L$

For real numbers $a$ and $L$, the
double-log bound holds when every continuous function $u : \mathbb{T} \to \mathbb{R}$ on the torus
$\mathbb{T} = (\mathbb{R}/2\pi\mathbb{Z})^2$ that has mean zero and has frequency ratio
$\delta(u) \ge 1$ (the Laplacian energy divided by the gradient energy $E(u)$) satisfies, at every
point $x \in \mathbb{T}$,

$$u(x)^2 \le \frac{E(u)}{4\pi}\bigl(\log\delta(u) + a\log\bigl(1 + \log\delta(u)\bigr) + L\bigr).$$

The inner logarithm is taken of $1 + \log\delta(u)$, which is at least $1$ because
$\delta(u) \ge 1$. The condition $\delta(u) \ge 1$ also forces $E(u) > 0$ and $u \in H^2$, so the
bound for zero-mean $H^2$ functions with positive gradient energy is this same bound.
