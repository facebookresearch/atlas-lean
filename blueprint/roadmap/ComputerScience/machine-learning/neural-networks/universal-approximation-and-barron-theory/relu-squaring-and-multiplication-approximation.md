# Deep ReLU approximation of squaring and multiplication

The sawtooth expansion $f_m(x) = x - \sum_{s=1}^m 4^{-s} g_s(x)$ approximates $x^2$ on $[0,1]$ to uniform error $2^{-2m-2}$ using depth and size $O(m)$, yielding $O(\ln(1/\varepsilon))$ approximation of multiplication on $[-M,M]^2$.

Let $g(x) = \min(2x, 2 - 2x)$ for $x \in [0, 1]$ be the tent map and let $g_s = g^{\circ s}$ denote its $s$-fold iterate for integers $s \ge 1$.

1. **Exact sawtooth approximation of squaring (Yarotsky, Proposition 2).** For every integer $m \ge 1$, the continuous piecewise-linear function $f_m : [0, 1] \to \mathbb{R}$ defined by

    $$
    f_m(x) = x - \sum_{s=1}^{m} 4^{-s} g_s(x)
    $$

    interpolates $x \mapsto x^2$ at every dyadic grid point $k / 2^m$ ($0 \le k \le 2^m$) and satisfies the sharp uniform error bound

    $$
    \sup_{x \in [0, 1]} \bigl|x^2 - f_m(x)\bigr| = 2^{-2m - 2}.
    $$

    Moreover, $f_m$ is computed by a feedforward ReLU network of depth $O(m)$ and $O(m)$ nonzero weights and computation units. For every $\varepsilon \in (0, 1)$, choosing $m = \lceil \frac{1}{2}\log_2(1/\varepsilon) \rceil$ gives uniform error at most $\varepsilon$ with depth and size $O(\ln(1/\varepsilon) + 1)$.

2. **Approximate multiplication (Yarotsky, Proposition 3).** For every $M > 0$ and $\varepsilon \in (0, 1)$ there is a ReLU network $\tilde{\times}_{M, \varepsilon} : \mathbb{R}^2 \to \mathbb{R}$ of depth and size at most $c_1 \ln(1/\varepsilon) + c_2(M)$ (for a universal $c_1 > 0$ and a constant $c_2(M)$ depending only on $M$) such that $|\tilde{\times}_{M,\varepsilon}(x, y) - xy| \le \varepsilon$ for all $(x, y) \in [-M, M]^2$, and $\tilde{\times}_{M,\varepsilon}(x, y) = 0$ for **all** $(x, y) \in \mathbb{R}^2$ with $x = 0$ or $y = 0$. The construction (reducing to $M \ge 1$) applies the polarization identity

    $$
    xy = 2 M^2 \left( \left(\frac{|x + y|}{2M}\right)^2 - \left(\frac{|x|}{2M}\right)^2 - \left(\frac{|y|}{2M}\right)^2 \right)
    $$

    with three copies of $f_m$.

## Remarks

- Equation (4) of the arXiv v3 copy prints the prefactor $M^2/8$ where this page has $2M^2$; the journal printing was not checked.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-iter.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-iter.md)
- [The tent network computes the iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-net-forward.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94 (2017), 103–114, Propositions 2 and 3, Equation (4). <https://doi.org/10.1016/j.neunet.2017.07.002>
