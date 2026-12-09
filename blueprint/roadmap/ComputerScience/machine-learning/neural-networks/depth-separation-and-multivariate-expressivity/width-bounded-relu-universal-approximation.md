# Width-bounded universal approximation for deep ReLU networks

Deep ReLU networks whose hidden layers each have width at most $d + 4$ are dense in $L^1(\mathbb{R}^d)$, whereas width-$d$ networks fail to approximate any non-negligible $L^1(\mathbb{R}^d)$ function.

Let $d \ge 1$ be an integer, and let $\mathcal{N}_w(\mathbb{R}^d)$ denote the set of functions $F : \mathbb{R}^d \to \mathbb{R}$ computable by feedforward ReLU networks of arbitrary finite depth in which every hidden layer has width at most $w$.

1. **Sufficient width $d + 4$ (Lu et al., Theorem 1).** For every Lebesgue integrable function $f \in L^1(\mathbb{R}^d)$ and every $\varepsilon > 0$, there exists $F \in \mathcal{N}_{d+4}(\mathbb{R}^d)$ such that

    $$
    \int_{\mathbb{R}^d} |f(x) - F(x)| \, dx < \varepsilon.
    $$

2. **Failure at width $d$ (Lu et al., Theorem 2).** For every $f \in L^1(\mathbb{R}^d)$ whose support $\{x \in \mathbb{R}^d : f(x) \ne 0\}$ has strictly positive Lebesgue measure and every $F \in \mathcal{N}_d(\mathbb{R}^d)$, either $\|f - F\|_{L^1} = +\infty$ or $\|f - F\|_{L^1} = \|f\|_{L^1}$ (when $F \equiv 0$). Consequently $\mathcal{N}_d(\mathbb{R}^d)$ cannot approximate any such function in $L^1(\mathbb{R}^d)$.

For uniform approximation in $C(K, \mathbb{R}^m)$ on a compact set $K \subset \mathbb{R}^d$, Kidger and Lyons (2020, Theorem 3.2) show that width $d + m + 2$ suffices for any continuous non-affine activation that is continuously differentiable at at least one point with nonzero derivative there.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)

## Sources

- Z. Lu, H. Pu, F. Wang, Z. Hu, and L. Wang, *The expressive power of neural networks: a view from the width*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorems 1 and 2. <https://proceedings.neurips.cc/paper/2017/hash/32cbf687880eb1674a07bf717761dd3a-Abstract.html>
- P. Kidger and T. Lyons, *Universal approximation with deep narrow networks*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 2306–2327, Theorem 3.2. <https://proceedings.mlr.press/v125/kidger20a.html>
