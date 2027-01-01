# Non-convergence of Adam and the AMSGrad correction

Adam with constant momentum parameters can fail to converge even on one-dimensional convex problems, because its effective step size is not monotone; AMSGrad, which keeps the running maximum of second moments, has a sublinear upper bound on its regret for suitably decaying momentum schedules.

**Theorem (non-convergence of Adam and the AMSGrad fix).** For online convex optimization over a nonempty compact convex set $\mathcal{F} \subset \mathbb{R}^d$ with convex losses $f_t$ and gradients $g_t = \nabla f_t(x_t)$, Adam with $\beta_1 \in [0, 1)$, $\beta_2 \in (0, 1)$ and step sizes $\alpha_t = \alpha / \sqrt t$, $\alpha > 0$, maintains $m_t = \beta_1 m_{t-1} + (1 - \beta_1) g_t$ and $v_t = \beta_2 v_{t-1} + (1 - \beta_2) g_t^2$ coordinatewise, with $m_0 = v_0 = 0$, and plays

$$
x_{t+1} = \Pi_{\mathcal{F}, \sqrt{V_t}}\bigl( x_t - \alpha_t m_t / \sqrt{v_t} \bigr), \qquad V_t = \operatorname{diag}(v_t),
$$

where $\Pi_{\mathcal{F}, A}(y) = \arg\min_{x \in \mathcal{F}} \|A^{1/2}(x - y)\|$ and a coordinate with $v_{t,i} = 0$ has $m_{t,i} = 0$ and takes the convention $0/0 = 0$; when $A$ is singular, a minimizer is selected by a fixed rule. The regret is $R_T = \sum_{t=1}^T f_t(x_t) - \min_{x \in \mathcal{F}} \sum_{t=1}^T f_t(x)$, which can be negative.

1. For all $\beta_1 \in [0, 1)$ and $\beta_2 \in (0, 1)$ with $\beta_1 < \sqrt{\beta_2}$ there is an online convex optimization problem on which Adam has average regret $R_T / T \not\to 0$ as $T \to \infty$.
2. For all such $\beta_1, \beta_2$ there is a stochastic convex optimization problem for which Adam does not converge to the optimal solution.
3. AMSGrad replaces $v_t$ by $\hat v_t = \max(\hat v_{t-1}, v_t)$ coordinatewise, with $\hat v_0 = 0$, and allows a momentum schedule $0 \le \beta_{1t} \le \beta_1$ in place of $\beta_1$, with $\beta_{11} = \beta_1$ and $\gamma = \beta_1 / \sqrt{\beta_2} < 1$. If $\mathcal{F}$ has $\ell_\infty$-diameter at most $D_\infty$ and $\|\nabla f_t(x)\|_\infty \le G_\infty$ on $\mathcal{F}$, then

$$
R_T \le \frac{D_\infty^2 \sqrt T}{\alpha (1 - \beta_1)} \sum_{i=1}^d \hat v_{T,i}^{1/2} + \frac{D_\infty^2}{(1 - \beta_1)^2} \sum_{t=1}^{T} \sum_{i=1}^d \frac{\beta_{1t} \hat v_{t,i}^{1/2}}{\alpha_t} + \frac{\alpha \sqrt{1 + \log T}}{(1 - \beta_1)^2 (1 - \gamma) \sqrt{1 - \beta_2}} \sum_{i=1}^d \|g_{1:T,i}\|_2 .
$$

For example, with $\beta_{1t} = \beta_1 \lambda^{t-1}$ for some $\lambda \in (0, 1)$, the middle term is bounded uniformly in $T$ (since $\hat v_{t,i}^{1/2} \le G_\infty$), and $\max(0, R_T) = O\bigl( \sqrt{T (1 + \log T)} \bigr)$, so $\limsup_{T \to \infty} R_T / T \le 0$.

## Expansion

The counterexample uses a periodic sequence of linear losses with one large gradient of the correct sign every few rounds and small gradients of the wrong sign otherwise; the exponential moving average forgets the large gradient so the effective step $\alpha_t / \sqrt{v_t}$ grows, and the iterates drift to the wrong end of the interval. The stochastic example randomizes the same construction so that the expected drift points away from the optimum. AMSGrad's monotone $\hat v_t$ makes $\sqrt{\hat v_t}/\alpha_t - \sqrt{\hat v_{t-1}}/\alpha_{t-1}$ coordinatewise nonnegative, which is exactly what the adaptive-regret telescoping needs. Pages needed: the online Adam and AMSGrad updates, the nonnegativity of the step-size increments, the regret telescoping for adaptive methods, and the explicit counterexamples.

## Depends on

- [Diagonal AdaGrad on a box: per-coordinate adaptive regret](../../../online-learning-and-boosting/online-convex-optimization-algorithms/diagonal-adagrad-box-regret.md)

## Proof depends on

- [Diagonal AdaGrad on a box: per-coordinate adaptive regret](../../../online-learning-and-boosting/online-convex-optimization-algorithms/diagonal-adagrad-box-regret.md)

## Sources

- S. J. Reddi, S. Kale and S. Kumar, *On the convergence of Adam and beyond*, International Conference on Learning Representations (ICLR 2018), 2018; numbering of arXiv:1904.09237v1, Theorems 2, 3 and 4. <https://arxiv.org/abs/1904.09237v1>
