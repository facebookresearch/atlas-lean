# Loss of DOO for exponentially decreasing diameters

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a set $\mathcal X$ with
branching factor $K$, let $\ell$ be a [semi-metric](../semi-metric.md) on $\mathcal X$, and let
$f \colon \mathcal X \to \mathbb{R}$ be [locally smooth around a maximizer](../local-smoothness-around-a-maximizer.md)
with respect to $\ell$. Let $\delta$ [bound the diameters of the cells](../bounded-diameters.md), let the cells be
[well shaped](../well-shaped-cells.md) for $\ell$ and $\delta$ with a real constant $\nu$, and let $d \ge 0$ and $C > 0$
satisfy the [$\nu$-near-optimality condition up to $\delta(0)$](../near-optimality-condition.md) for $f$, as in the
[loss of DOO](loss-of-doo.md). Assume moreover that $\delta(h) = c \gamma^h$ for every integer $h \ge 0$, with $c > 0$
and $0 < \gamma < 1$. Then every run of [DOO](doo.md) with budget $n$ whose b-values use $\delta$ returns a point
$x(n)$ whose [loss](../loss.md) $r_n$ satisfies:

- if $d > 0$ and $n \ge 1$,

    $$
    r_n \le \Big(\frac{C}{1 - \gamma^d}\Big)^{1/d} n^{-1/d};
    $$

- if $d = 0$,

    $$
    r_n \le c \gamma^{n/C - 1}.
    $$

The powers $\gamma^d$, $(\cdot)^{1/d}$, $n^{-1/d}$ and $\gamma^{n/C - 1}$ are real powers.

## Remarks

The loss decreases polynomially in $n$ when $d > 0$ and exponentially when $d = 0$.

The hypothesis $n \ge 1$ is needed when $d > 0$: in the formal statement, $n^{-1/d}$ is a real power, and the real
power of $0$ with a nonzero exponent is $0$, so for $n = 0$ the bound would be $0$, which the loss of the root, the
point returned with budget $0$, can exceed.

The statement allows every real $\nu$; the sources take $\nu > 0$. In the formal statement, $x(n)$ is the center of
the node that the run returns.

## Proof

Let $h = h(n)$, the smallest integer with $C \sum_{l=0}^{h} \delta(l)^{-d} \ge n$. The loss of DOO gives
$r_n \le \delta(h) = c \gamma^h$, with $\gamma^h = \gamma^{(h : \mathbb{R})}$.

If $d = 0$, then $\delta(l)^{-0} = 1$ for every $l$, and $\sum_{l=0}^{h} 1 = h + 1$ by induction on $h$ (the sum over
$\{0, \dots, k\}$ for $k = 0$ and from $k$ to $k + 1$, splitting off the last term), so $C (h + 1) \ge n$ and
$h \ge n/C - 1$. As $0 < \gamma \le 1$, $\gamma^h \le \gamma^{n/C - 1}$.

Let $d > 0$ and $g = \gamma^d$, so $0 < g < 1$. For every $l$,
$\delta(l)^{-d} = (c \gamma^l)^{-d} = c^{-d} \big((\gamma^l)^d\big)^{-1} = c^{-d} \big(g^l\big)^{-1}$, using
$(x y)^{-d} = x^{-d} y^{-d}$, $y^{-d} = (y^d)^{-1}$ and $(\gamma^l)^d = (\gamma^d)^l$; taking the constant out of the
sum, $\sum_{l=0}^{h} \delta(l)^{-d} = c^{-d} \sum_{l=0}^{h} g^{-l}$. For every $k$, the geometric sum satisfies

$$
\sum_{l=0}^{k} g^{-l} = \frac{g^{-(k+1)} - 1}{g^{-1} - 1} \le \frac{g^{-(k+1)}}{g^{-1} - 1} = \frac{1}{(1 - g) g^k}.
$$

Hence, with $(c \gamma^h)^d = c^d g^h$,
$n \le C c^{-d} \sum_{l=0}^{h} g^{-l} \le \frac{C}{c^d (1 - g) g^h} = \frac{C}{(1 - g) (c \gamma^h)^d}$, that is
$(c \gamma^h)^d \le \frac{C}{1 - g} \cdot n^{-1}$ when $n \ge 1$, a bound between positive reals. Raising both sides to
the power $1/d > 0$ and using $\big((c \gamma^h)^d\big)^{1/d} = (c \gamma^h)^{d \cdot (1/d)} = c \gamma^h$,

$$
c \gamma^h \le \Big(\frac{C}{1 - g} \cdot n^{-1}\Big)^{1/d} = \Big(\frac{C}{1 - g}\Big)^{1/d} \big(n^{-1}\big)^{1/d}
  = \Big(\frac{C}{1 - g}\Big)^{1/d} n^{-1/d},
$$

where $n^{-1} = n^{(-1)}$ is a real power and $(n^{(-1)})^{1/d} = n^{-1/d}$.

## Sources

- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1, Corollary 3.3 and its proof.
- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Corollary 1. Its constant for $d > 0$,
  $c^{(d+1)/d} (1 - \gamma^d)^{-1/d} C^{1/d}$, does not hold in general: replacing $f$ and $\ell$ by $\lambda f$ and
  $\lambda \ell$ keeps the hypotheses (with $c$, $C$ and $\delta(0)$ rescaled) and the choices of DOO, and multiplies the
  loss by $\lambda$ but that bound by $\lambda^{2 + 1/d}$. The bound above uses the constant of the monograph's
  Corollary 3.3.
