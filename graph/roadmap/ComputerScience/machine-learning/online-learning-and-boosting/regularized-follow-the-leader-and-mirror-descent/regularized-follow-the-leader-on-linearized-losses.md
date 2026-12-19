# Regularized follow-the-leader on linearized losses

Fix a nonempty bounded closed convex set $K\subseteq\mathbb R^d$, a regularizer $R$ on $K$ and a constant
step size $\eta>0$. Regularized follow-the-leader (RFTL) starts at $x_1=\arg\min_{x\in K}R(x)$.
In round $t=1,\ldots,T$ it plays $x_t$, incurs $f_t(x_t)$ for the revealed bounded convex loss
$f_t:K\to\mathbb R$, and uses $g_t=\nabla f_t(x_t)$. For a nondifferentiable loss the notation denotes
a chosen subgradient, so $f_t(x)\ge f_t(x_t)+g_t^\top(x-x_t)$ for every $x\in K$.
The run is defined only when $f_t$ has a subgradient at $x_t$ in every round; this is assumed.

The input to the RFTL run is the sequence of linear forms $x\mapsto g_t^\top x$:

$$
x_{t+1}=\arg\min_{x\in K}\left\{R(x)+\eta\sum_{s=1}^t g_s^\top x\right\}.
$$

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Is RFTLRun](../online-convex-optimization-algorithms/is-rftlrun.md)
- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Subdifferential of a convex function](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

None.

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §1.1, p. 2 (losses), §2.1, p. 18 (subgradients), §5.1, p. 72, and §5.2, p. 74, equation (5.1) and Algorithm 13.
