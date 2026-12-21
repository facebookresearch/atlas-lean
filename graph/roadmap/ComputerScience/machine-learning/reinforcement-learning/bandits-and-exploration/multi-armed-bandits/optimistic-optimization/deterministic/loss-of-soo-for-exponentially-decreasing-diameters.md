# Loss of SOO for exponentially decreasing diameters

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a set $\mathcal X$ with
branching factor $K$, let $\ell$ be a [semi-metric](../semi-metric.md) on $\mathcal X$, and let
$f \colon \mathcal X \to \mathbb{R}$ be [locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md)
with respect to $\ell$. Let $\delta$ [bound the diameters of the cells](../bounded-diameters.md), let the cells be
[well shaped](../well-shaped-cells.md) for $\ell$ and $\delta$ with a real constant $\nu$, and let $d > 0$ and $C > 0$
satisfy the [$\nu$-near-optimality condition up to $\delta(0)$](../near-optimality-condition.md) for $f$. Assume
moreover that $\delta(h) = c \gamma^h$ for every integer $h \ge 0$, with $c > 0$ and $0 < \gamma < 1$. Let $H \ge 1$
and $n \ge 1$ be integers. Then every run of [SOO](soo.md) with budget $n$ and the constant depth function
$h_{\max}(t) = H$ returns a point $x(n)$ whose [loss](../loss.md) $r_n$ satisfies

$$
r_n \le \max\Big\{\Big(\frac{C}{1 - \gamma^d}\Big)^{1/d} \gamma^{-1} \Big(\frac{n}{H}\Big)^{-1/d}, \ c \gamma^{H}\Big\},
$$

where $\gamma^{-1} = 1/\gamma$, $\gamma^H$ is the $H$-th power of $\gamma$, and $\gamma^d$, $(\cdot)^{1/d}$ and
$(n/H)^{-1/d}$ are real powers.

## Remarks

For a depth $H$ that grows like $(\log n)^a$ with $a > 1$, the second term decreases faster than every power of $n$,
so for large $n$ the bound is the first term, of order $n^{-1/d}$ up to a power of $\log n$. For $d = 0$, the bound of
the [loss of SOO](loss-of-soo.md) applies.

The hypothesis $n \ge 1$ is needed: in the formal statement, $(n/H)^{-1/d}$ is a real power, and the real power of
$0$ with a nonzero exponent is $0$, so for $n = 0$ the bound would be $c \gamma^H$, which the loss of the root, the
point returned with budget $0$, can exceed.

The statement allows every real $\nu$, not only $\nu > 0$. In the formal statement, $x(n)$ is the center of the node
that the run returns.

## Proof

Let $h = h(n)$, the smallest integer with $C H \sum_{l=0}^{h} \delta(l)^{-d} \ge n$. The loss of SOO gives
$r_n \le \delta(\min(h, H + 1)) = \max\{c \gamma^h, c \gamma^{H + 1}\}$, as $\delta$ is nonincreasing, and, as
$0 < \gamma < 1$, $\max\{c \gamma^h, c \gamma^{H + 1}\} \le \max\{\gamma^{-1} c \gamma^h, c \gamma^H\}$, which is
$\delta(\min(h - 1, H))$ when $h \ge 1$, the monograph's form.

Let $g = \gamma^d$, so $0 < g < 1$. For every $l$,
$\delta(l)^{-d} = (c \gamma^l)^{-d} = c^{-d} \big((\gamma^l)^d\big)^{-1} = c^{-d} \big(g^l\big)^{-1}$, using
$(x y)^{-d} = x^{-d} y^{-d}$, $y^{-d} = (y^d)^{-1}$ and $(\gamma^l)^d = (\gamma^d)^l$; taking the constant out of the
sum, $\sum_{l=0}^{h} \delta(l)^{-d} = c^{-d} \sum_{l=0}^{h} g^{-l}$. For every $k$, the geometric sum satisfies

$$
\sum_{l=0}^{k} g^{-l} = \frac{g^{-(k+1)} - 1}{g^{-1} - 1} \le \frac{g^{-(k+1)}}{g^{-1} - 1} = \frac{1}{(1 - g) g^k}.
$$

With $m = n/H$, which is positive as $n \ge 1$, the definition of $h$ gives
$m \le C \sum_{l=0}^{h} \delta(l)^{-d} \le \frac{C c^{-d}}{(1 - g) g^h} = \frac{C}{(1 - g) (c \gamma^h)^d}$, as
$(c \gamma^h)^d = c^d g^h$, that is, $(c \gamma^h)^d \le \frac{C}{1 - g} \cdot m^{-1}$. Raising both sides to the power
$1/d > 0$ gives $c \gamma^h \le \big(\frac{C}{1 - g}\big)^{1/d} m^{-1/d}$, and multiplying the right side by
$\gamma^{-1} \ge 1$ bounds the first term.

## Sources

- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.1.1, Corollary 4.3 (case $d > 0$) and its proof, with the
  constant depth function $h_{\max} \equiv H$ (see the [loss of SOO](loss-of-soo.md) on depth functions that vary
  along the run).
