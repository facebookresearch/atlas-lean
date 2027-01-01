# Max-margin implicit bias of wide two-layer networks under logistic loss

In the infinite-width limit, if the training dynamics of a two-homogeneous two-layer network with exponential-tailed loss converge in direction, the limit is a maximizer of the margin over the variation-norm ball.

**Theorem (implicit bias of wide two-layer networks).** Let $\phi : \mathbb{R}^p \times \mathbb{R}^d \to \mathbb{R}$ be a feature map and consider predictors $h(\mu)(x) = \int \phi(w, x) \, d\mu(w)$ for measures $\mu$ on $\mathbb{R}^p$. The training data are $x_1, \dots, x_n \in \mathbb{R}^d$ with labels $y_1, \dots, y_n \in \{-1, 1\}$. Assume:

- (A1) $\phi$ is positively $2$-homogeneous in $w$, $\phi(r w, x) = r^2 \phi(w, x)$ for $r \ge 0$, and balanced: some map $T : \mathbb{S}^{p-1} \to \mathbb{S}^{p-1}$ has $\phi(T(\theta), \cdot) = -\phi(\theta, \cdot)$;
- (A2) the loss $\ell$ is differentiable with locally Lipschitz gradient and $\ell'(u) > 0$ for every real $u$, so that it is strictly increasing, with $\ell(u) \sim \ell'(u) \sim e^{u}$ as $u \to -\infty$ and $\ell' \ge c > 0$ on $[0, \infty)$ (as for the logistic and exponential losses applied to $-y\,h$);
- (A3) the functions $\phi(\cdot, x_i)$, $i \le n$, are linearly independent, differentiable with Lipschitz gradient, and subanalytic.

For a measure $\mu$ define its $2$-homogeneous projection $\Pi_2(\mu)$ on $\mathbb{S}^{p-1}$ by $\int g \, d\Pi_2(\mu) = \int \|w\|^2 g(w / \|w\|) \, d\mu(w)$. Let $(\mu_t)$ be the Wasserstein gradient flow of the empirical risk $\frac1n \sum_i \ell(-y_i h(\mu)(x_i))$ from $\mu_0$, and assume $\Pi_2(\mu_0)$ has full support on $\mathbb{S}^{p-1}$. Let $S(m) = -\log\bigl( \frac1n \sum_i \ell(-m_i) \bigr)$ for $m \in \mathbb{R}^n$ be the smooth margin. If its gradient $\nabla S$ at the margins $m_i = y_i h(\mu_t)(x_i)$ converges as $t \to \infty$ and the normalized projections $\bar\nu_t = \Pi_2(\mu_t) / \Pi_2(\mu_t)(\mathbb{S}^{p-1})$ converge weakly to some $\bar\nu_\infty$, then $\bar\nu_\infty$ maximizes

$$
\min_{i \le n} \ y_i \int_{\mathbb{S}^{p-1}} \phi(\theta, x_i) \, d\nu(\theta) \quad \text{over probability measures } \nu \text{ on } \mathbb{S}^{p-1},
$$

the margin over the unit ball of the variation norm $\mathcal{F}_1$. Assumption (A3) requires a differentiable feature with Lipschitz gradient; it excludes the plain ReLU network $\phi((a, b), x) = b (a^\top (x, 1))_+$, which the source treats in a separate result under additional assumptions.

## Expansion

The proof compares the first-order optimality conditions of the $\mathcal{F}_1$ max-margin problem with the stationarity conditions satisfied by the limit of the normalized gradient flow; 2-homogeneity makes the two compatible, and full support of the initialization ensures that the limit charges only directions where the optimality conditions hold. In (A2) it isn't enough that $\ell$ is strictly increasing: if $\ell'$ vanishes at all the values $-y_i h(\mu_0)(x_i)$, the flow stays at $\mu_0$, both convergence assumptions hold, and $\bar\nu_0$ need not maximize the margin. The convergence of $\bar\nu_t$ and of the gradient is an assumption, not a conclusion; the ReLU case without differentiability needs a further Morse–Sard-type assumption treated separately in the source. Pages needed: Wasserstein gradient flows of measures, the 2-homogeneous projection, the variation norm and its max-margin problem, and the optimality conditions.

## Depends on

- [Mean-field representation of two-layer neural networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-two-layer-network-representation.md)

## Proof depends on

- [Mean-field representation of two-layer neural networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/mean-field-two-layer-network-representation.md)

## Sources

- L. Chizat and F. Bach, *Implicit bias of gradient descent for wide two-layer neural networks trained with the logistic loss*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 1305-1338, 2020; numbering of arXiv:2002.04486v4, Theorem 3, with assumptions (A1)-(A3). <https://arxiv.org/abs/2002.04486v4>
