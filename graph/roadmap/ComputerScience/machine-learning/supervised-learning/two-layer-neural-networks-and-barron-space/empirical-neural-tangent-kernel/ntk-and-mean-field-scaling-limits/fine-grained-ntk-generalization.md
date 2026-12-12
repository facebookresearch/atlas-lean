# Fine-grained optimization and generalization of overparameterized two-layer networks

Arora, Du, Hu, Li and Wang gave a data-dependent generalization bound for wide two-layer ReLU networks trained by gradient descent, in terms of the labels and the inverse of the infinite-width neural tangent kernel Gram matrix.

**Theorem (Arora–Du–Hu–Li–Wang, 2019).** Let $\mathcal{D}$ be a distribution on $\{x \in \mathbb{R}^d : \|x\|_2 = 1\} \times [-1, 1]$, and for a sample $(x_i, y_i)_{i \le n}$ let $H^\infty_{ij} = \frac{x_i^{\mathsf T}x_j\,(\pi - \arccos(x_i^{\mathsf T}x_j))}{2\pi}$ and $y = (y_i)$. Fix $\lambda_0 > 0$ and $\delta \in (0, 1)$ and assume that, with probability at least $1 - \delta/3$ over the sample, $\lambda_{\min}(H^\infty) \ge \lambda_0$. Consider the two-layer network $f_{W}(x) = \frac{1}{\sqrt m}\sum_{r=1}^m a_r\,\mathrm{ReLU}(w_r^{\mathsf T}x)$ with $a_r$ uniform on $\{\pm1\}$ fixed, $w_r(0) \sim N(0, \kappa^2I)$, trained by gradient descent on $\frac12\sum_i(f_W(x_i) - y_i)^2$ with step size $\eta = O(\lambda_0/n^2)$. If the initialization scale satisfies $\kappa \le c_0\lambda_0\delta/n$ for a sufficiently small absolute constant $c_0$ (that is, $\kappa = O(\lambda_0\delta/n)$) and the width satisfies $m \ge \kappa^{-2}\mathrm{poly}(n, \lambda_0^{-1}, \delta^{-1})$ for the polynomial of the source, then with probability at least $1 - \delta$ over the sample and initialization, after $k \ge \Omega\bigl(\frac{1}{\eta\lambda_0}\log\frac{n}{\delta}\bigr)$ steps the population loss $L(f) = \mathbb{E}_{(x,y) \sim \mathcal{D}}[\min(|f(x) - y|, 1)]$ (or any $1$-Lipschitz loss bounded by $1$ with $\ell(y, y) = 0$) satisfies

$$
L(f_{W(k)}) \le \sqrt{\frac{2\,y^{\mathsf T}(H^\infty)^{-1}y}{n}} + O\left(\sqrt{\frac{\log\frac{n}{\lambda_0\delta}}{n}}\right).
$$

## Expansion

Over-parameterization keeps the empirical NTK Gram matrix $H(k)$ close to $H^\infty$ throughout training, so the residual evolves approximately linearly. A separate optimization theorem of the source, with its own conditions ($\kappa = O(\epsilon\delta/\sqrt n)$, $m = \Omega(n^7/(\lambda_0^4\kappa^2\delta^4\epsilon^2))$, $\eta = O(\lambda_0/n^2)$), states that with probability at least $1 - \delta$ over the initialization, for all $k \ge 0$, $\|y - u(k)\|_2 = \sqrt{\sum_i(1 - \eta\lambda_i)^{2k}(v_i^{\mathsf T}y)^2} \pm \epsilon$, where $H^\infty = \sum_i\lambda_iv_iv_i^{\mathsf T}$; this explains the dependence on the projections of $y$ onto the eigenvectors but is not used with its parameters inside the generalization theorem. Inside the regime of the generalization theorem, the analogous residual expansion shows that the total movement of the weight matrix in Frobenius norm satisfies $\|W(k) - W(0)\|_F \le \sqrt{y^{\mathsf T}(H^\infty)^{-1}y} + o(1)$, while each neuron moves by $O(1/\sqrt m)$-type amounts. The class of networks within this Frobenius distance of initialization (with the activation patterns of most neurons unchanged) has Rademacher complexity at most $\sqrt{2y^{\mathsf T}(H^\infty)^{-1}y}/\sqrt n + o(1)$, and the standard Rademacher generalization bound for $1$-Lipschitz bounded losses yields the result.

Key unstated prerequisites needed before this node is ready for formalization:

- The infinite-width NTK Gram matrix for two-layer ReLU networks and its positive definiteness.
- Linearized training dynamics and bounds on the distance of the weights from initialization.
- Rademacher complexity of networks near initialization.

## Depends on

- [Infinite-width limit of the neural tangent kernel](infinite-width-ntk-limit.md)

## Proof depends on

- [Infinite-width limit of the neural tangent kernel](infinite-width-ntk-limit.md)
- [NTK constancy during training and global convergence of wide networks](ntk-constancy-during-training.md)

## Sources

- S. Arora, S. S. Du, W. Hu, Z. Li and R. Wang, "Fine-grained analysis of optimization and generalization for overparameterized two-layer neural networks", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 322–332, [proceedings.mlr.press](https://proceedings.mlr.press/v97/arora19a.html) (Theorem 4.1 for the residual dynamics; Theorem 5.1 for the data-dependent generalization bound, with $\kappa = O(\lambda_0\delta/n)$, $m \ge \kappa^{-2}\mathrm{poly}(n, \lambda_0^{-1}, \delta^{-1})$ and the $(\lambda_0, \delta/3, n)$-non-degeneracy assumption).
