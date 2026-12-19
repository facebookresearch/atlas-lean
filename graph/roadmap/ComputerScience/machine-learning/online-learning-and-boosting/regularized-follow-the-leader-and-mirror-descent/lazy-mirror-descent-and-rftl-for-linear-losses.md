# Lazy online mirror descent and RFTL give the same linear-loss predictions

Let $K\subseteq\mathbb R^d$ be nonempty, bounded, closed and convex. Use the same regularizer $R$
and step size $\eta>0$ for lazy online mirror descent and regularized follow-the-leader.
For linear losses $f_s(x)=g_s^\top x$ with $g_s\in\mathbb R^d$, $1\le s\le T$, let $y_t$ be the
auxiliary points of the lazy run, starting with $\nabla R(y_1)=0$. Assume that the lazy run is
defined: for $1\le t\le T$ there is a point $y_t$ in the domain of $R$ with
$\nabla R(y_t)=-\eta\sum_{s=1}^{t-1}g_s$.

The predictions agree in every round $1\le t\le T$:

$$
\arg\min_{x\in K}B_R(x\Vert y_t)
=\arg\min_{x\in K}\left\{R(x)+\eta\sum_{s=1}^{t-1}g_s^\top x\right\}.
$$

At $t=1$ the sum is empty and both predictions minimize $R$ over $K$.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Regularized follow-the-leader on linearized losses](regularized-follow-the-leader-on-linearized-losses.md)
- [Is RFTLRun](../online-convex-optimization-algorithms/is-rftlrun.md)
- [Lazy and agile online mirror descent](lazy-and-agile-online-mirror-descent.md)
- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

None.

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §5.1, pp. 72–73, Algorithm 13, p. 74, and §5.3.1, Lemma 5.5 and its proof, pp. 78–79, with the initialization of Algorithm 14 on p. 78.
