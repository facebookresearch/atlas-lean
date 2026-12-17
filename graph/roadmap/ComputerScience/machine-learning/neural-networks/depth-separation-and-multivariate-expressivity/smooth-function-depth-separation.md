# Depth-width separation for the Euclidean ball and smooth functions

Approximating the Euclidean unit-ball indicator in $\mathbb{R}^d$ requires exponential width at depth two, while depth three suffices, and $k$-piece approximants of a quadratic with leading coefficient $p_2$ have squared error at least $p_2^2/(180 k^4)$.

Let $d \ge 2$ be an integer and let $\sigma : \mathbb{R} \to \mathbb{R}$ be an activation; Assumptions 1 and 2 of Eldan and Shamir on $\sigma$, as used by Safran and Shamir (they include ReLU), are imposed where stated.

1. **Ball-indicator lower bound (Safran and Shamir, Theorem 1).** Under Assumptions 1 and 2, there are universal constants $c_1, c_2 > 0$ such that for sufficiently large $d$, every nonsingular matrix $A$, every vector $b$ and every $r > 0$, with $f(x) = \mathbf{1}\{\|A x + b\|_2 \le r\}$, there is a continuous probability distribution $\gamma$ on $\mathbb{R}^d$ such that every 2-layer network $h$ with activation $\sigma$ and width at most $c_1 e^{c_1 d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(h(x) - f(x)\bigr)^2 \, d\gamma(x) \ge \frac{c_2}{d^4}.
    $$

    The unit-ball indicator $f_d(x) = \mathbf{1}\{\|x\|_2 \le 1\}$ ($A = I$, $b = 0$, $r = 1$) is an example.

2. **Ball-indicator upper bound (Safran and Shamir, Theorem 2).** Under Assumption 1 alone, for every continuous probability distribution $\mu$ on $\mathbb{R}^d$ and every $\delta > 0$ there is a 3-layer network with activation $\sigma$ whose squared $L^2(\mu)$ error on $f_d$ is at most $\delta$.

3. **Curvature lower bound (Safran and Shamir, Definition 1 and Theorem 4).** For a $C^2$ function $f$ on $[0, 1]^d$ with the uniform measure $\mu_d$ and $\lambda > 0$, let $\sigma_\lambda(f)$ be the supremum of $\mu_d(A)$ over all unit vectors $v$ and all connected measurable sets $A \subseteq [0, 1]^d$ such that $v^\top \nabla^2 f(x) v \ge \lambda$ for all $x \in A$. Any ReLU network of depth $\ell$ and width $m$ incurs squared $L^2(\mu_d)$ error at least $c \lambda^2 \sigma_\lambda(f)^5 / (2 m)^{4\ell}$ for a universal constant $c > 0$.

4. **Quadratic lower bound (Safran and Shamir, Theorem 9).** For any quadratic $p(x) = p_2 x^2 + p_1 x + p_0$ and any piecewise affine function $g$ on $[0, 1]$ with $k$ affine pieces, $\int_0^1 (p - g)^2 \ge p_2^2 / (180 k^4)$.

## Remarks

- Theorem 2 as printed gives the width $\max\{8 c_\sigma d^2 / \delta,\, c_\sigma / \sqrt{2\delta}\}$, independent of $\mu$; this page does not state that width.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)

## Proof depends on


- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Piece-count bound for univariate ReLU networks](../piece-count-bounds-for-univariate-relu-networks/net-pieces-le.md)
- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)
- [Eldan–Shamir radial depth separation between two and three layers](radial-function-depth-separation.md)
- [Affine transfer of an ellipsoid approximation to a ball](ellipsoid-to-ball-approximation-transfer.md)
- [Signed radial shell sums as differences of ball indicators](signed-radial-shell-ball-decomposition.md)
- [Width and squared error for networks approximating signed radial shells](signed-shell-network-approximation.md)

## Expansion

1. **Quadratic piecewise-affine lower bound (Theorem 9).** Establish that on an interval of length $h>0$, the minimum squared Lebesgue $L^2$ error over affine approximants to a quadratic with leading coefficient $p_2$ is $p_2^2h^5/180$. Apply this bound to the $k$ pieces and use Hölder's inequality on their lengths to obtain $p_2^2/(180k^4)$ on $[0,1]$.

2. **Ball-indicator lower bound (Theorem 1).** The affine transfer and signed-shell lemmas give the ball approximants under a common density, express the shell sum in terms of ball indicators, and bound the combined width and error. Identify the specific Eldan–Shamir hard witness as a signed sum of $n=\Theta(d^2)$ shells under its continuous density, with a constant squared-error gap at exponential width under Assumptions 1 and 2. Choose the constants so that the aggregate width $2nw$ stays within the hard width range and the aggregate squared error $4n^2\varepsilon$ falls below the hard gap when $\varepsilon=c_2/d^4$.

3. **Three-layer upper bound (Theorem 2).** Under Assumption 1, construct the first hidden layer by approximating the coordinate squares and summing them to approximate $\|x\|_2^2$. Use the second hidden layer to approximate the threshold at $1$, and justify the squared $L^2$ error bound for an arbitrary continuous input density, including control near the unit sphere and outside the region of uniform squaring approximation.

## Sources

- I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions with neural networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, Theorems 1, 2, 4, and 9. <https://proceedings.mlr.press/v70/safran17a.html>
