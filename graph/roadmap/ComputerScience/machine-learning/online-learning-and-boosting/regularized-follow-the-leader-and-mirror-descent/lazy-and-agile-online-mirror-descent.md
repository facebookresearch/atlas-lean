# Lazy and agile online mirror descent

Fix a nonempty bounded closed convex set $K\subseteq\mathbb R^d$, a regularizer $R$ and a step size
$\eta>0$. The auxiliary points $y_t$ need not lie in $K$; $R$ and its gradient must also be defined at
these points. Start with $\nabla R(y_1)=0$. At each step, including initialization, the feasible decision
is the Bregman projection

$$
x_t=\arg\min_{x\in K} B_R(x\Vert y_t),\qquad
B_R(x\Vert y)=R(x)-R(y)-\nabla R(y)^\top(x-y).
$$

For $t=1,\ldots,T$, play $x_t$ and observe the bounded convex loss $f_t:K\to\mathbb R$.
Let $g_t=\nabla f_t(x_t)$, using a chosen subgradient for a nondifferentiable loss.
A run uses one of the following two equations throughout, with $y_{t+1}$ solving that equation:

$$
\begin{aligned}
\text{lazy:}\quad &\nabla R(y_{t+1})=\nabla R(y_t)-\eta g_t,\\
\text{agile:}\quad &\nabla R(y_{t+1})=\nabla R(x_t)-\eta g_t.
\end{aligned}
$$

In both cases project $y_{t+1}$ to obtain $x_{t+1}$.

A run is defined only when every required point exists: a point $y_1$ in the domain of $R$ with
$\nabla R(y_1)=0$, a subgradient $g_t$ of $f_t$ at $x_t$ in every round, and in every update a point
$y_{t+1}$ in the domain of $R$ at which $\nabla R$ takes the requested value. Only such runs are
considered.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Subdifferential of a convex function](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

None.

## Background

- [Bregman projection onto a closed convex set](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-projection-onto-a-closed-convex-set.md)
- [Online mirror descent with a Legendre function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/online-mirror-descent-with-a-legendre-function.md)

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §1.1, p. 2, §2.1, p. 18, §5.1, pp. 72–73 (regularizers and projections), and §5.3, pp. 77–78, Algorithm 14.
