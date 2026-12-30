# Compositional approximation without the curse of dimensionality

Deep networks whose architecture matches a binary-tree composition of smooth bivariate functions on $[-1,1]^n$ achieve uniform error $\varepsilon$ with $O((n-1)\varepsilon^{-2/m})$ units, avoiding the shallow $O(\varepsilon^{-n/m})$ rate.

Let $n = 2^k$ ($k \ge 1$) and let $m \ge 1$ be an integer. A function $f : [-1, 1]^n \to \mathbb{R}$ is a **binary-tree compositional function** of local smoothness $m$ if it is formed by a balanced binary tree of $n - 1$ internal nodes, where each node computes a bivariate function $h_v : [-1, 1]^2 \to [-1, 1]$ in the class $W^2_m$ of Poggio et al.: for $q$ variables, $W^q_m$ consists of the functions with **continuous** partial derivatives of all orders up to $m$ such that $\|h\|_\infty + \sum_{1 \le |k|_1 \le m} \|D^k h\|_\infty \le 1$.

Let $\sigma : \mathbb{R} \to \mathbb{R}$ be an infinitely differentiable non-polynomial activation function. Then for every $\varepsilon \in (0, 1)$, there exists a deep compositional network matching the binary-tree topology with total number of hidden units

$$
N = O\bigl((n - 1)\, \varepsilon^{-2/m}\bigr)
$$

(with implied constant depending on $m$ and the tree Lipschitz factors) that approximates $f$ to uniform error at most $\varepsilon$ on $[-1, 1]^n$. By contrast, under continuous parameter selection, approximating the class $W^n_m$ on $[-1, 1]^n$ by a shallow network requires $\Theta(\varepsilon^{-n/m})$ units by nonlinear $n$-width lower bounds.

## Depends on


- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)
- [Smoothness unit ball on a cube](cube-smoothness-unit-ball.md)
- [Shallow ridge-network class with a fixed number of units](shallow-ridge-network-class.md)
- [Equal-width binary-tree networks](equal-width-binary-tree-networks.md)

## Proof depends on


- [Universal approximation theorem](../../../../Analysis/approximation-theory/universal-approximation.md)
- [Yarotsky's deep ReLU approximation of Sobolev functions](../universal-approximation-and-barron-theory/fixed-architecture-relu-bound-for-sobolev-functions.md)
- [Hidden-unit count of an equal-width binary-tree network](equal-width-binary-tree-unit-count.md)
- [Shallow-network approximation rate on the smoothness unit ball](shallow-network-smoothness-rate.md) for $q=2$ at each internal node
- [Lipschitz continuity of smooth bivariate constituents](bivariate-constituent-lipschitz.md)
- [Uniform error at one binary composition](binary-composition-error.md)

## Expansion

1. **Domain and propagation through the tree.** The shallow rate controls error on $[-1,1]^2$ but does not stipulate that a network's output stays in $[-1,1]$. Justify the range condition at every non-root node without losing the width bound, or establish local bounds on a domain containing all inputs reached. Extend the one-step estimate to a root error bound in terms of the common local tolerance $\delta$ and the tree's Lipschitz factors.
2. **Accuracy and total unit count.** Choose $\delta$ proportional to $\varepsilon$ using the propagation factor for the fixed tree. Use the resulting per-node width bound to choose a common width $M$, then apply the exact count $N=(n-1)M$ to obtain the claimed total complexity.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, Theorems 1 and 2. <https://doi.org/10.1007/s11633-017-1054-2>
- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, read as [arXiv:1611.00740v5](https://arxiv.org/abs/1611.00740v5), §3.2, cube and network classes, §3.3, Theorem 1, (5), and §3.4, proof of Theorem 2, application with two inputs and the estimate for a single composition (PDF pp. 5–6).
