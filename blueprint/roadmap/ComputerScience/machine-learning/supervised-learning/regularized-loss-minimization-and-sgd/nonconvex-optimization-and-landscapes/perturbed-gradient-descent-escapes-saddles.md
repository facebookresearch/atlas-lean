# Perturbed gradient descent escapes strict saddles in polylog dimension

On an $\ell$-smooth, $\rho$-Hessian-Lipschitz objective, perturbed gradient descent finds an $(\varepsilon, \sqrt{\rho\varepsilon})$-second-order stationary point in $\tilde{O}(\ell(f(x_0)-f^*)/\varepsilon^2)$ steps with only polylogarithmic dimension dependence.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be $C^2$ with $\ell$-Lipschitz gradient ($\ell > 0$), $\rho$-Lipschitz Hessian ($\rho > 0$), and finite infimum $f^* = \inf_{x \in \mathbb{R}^d} f(x) > -\infty$.

Consider Perturbed Gradient Descent (PGD) with step size $\eta = c / \ell$, perturbation radius $r$, and escape time threshold $t_{\mathrm{thres}}$ chosen per Jin et al. (2017): whenever $\|\nabla f(x_t)\|_2 \le g_{\mathrm{thres}}$ and no perturbation has occurred in the previous $t_{\mathrm{thres}}$ steps, add uniform noise $\xi_t \sim \operatorname{Unif}(B_r(0))$ before continuing gradient descent.

Then for every $\varepsilon \in (0, \ell^2 / \rho]$ and confidence parameter $\delta \in (0, 1)$, with probability at least $1 - \delta$, PGD visits an $(\varepsilon, \sqrt{\rho \varepsilon})$-second-order stationary point within

$$
T = O\left( \frac{\ell (f(x_0) - f^*)}{\varepsilon^2} \log^4\!\left( \frac{d \ell (f(x_0) - f^*)}{\varepsilon^2 \delta} \right) \right)
$$

iterations. Up to the $\log^4 d$ factor, this matches the iteration complexity of finding a first-order stationary point.

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Expansion

A complete expansion formalizes the thin-pancake coupling argument:

1. **Coupled trajectories along the negative-curvature eigenvector.** For any point $\tilde{x}$ with $\lambda_{\min}(\nabla^2 f(\tilde{x})) \le -\gamma$, consider two perturbations $w_0, w_0'$ in $B_r(\tilde{x})$ differing by $w_0 - w_0' = r_0 e_1$ along the minimum eigenvector $e_1$ of $\nabla^2 f(\tilde{x})$.
2. **Stuck-region width lemma.** Prove via quadratic expansion and $\rho$-Hessian Lipschitzness that at least one of the two coupled gradient-descent trajectories escapes the local ball and achieves function decrease $\Omega(\gamma^3 / \rho^2)$ within $O(\frac{\ell}{\gamma} \log(d \ell / (\gamma \delta)))$ steps whenever $r_0$ exceeds the thin-pancake thickness $O(r \delta / \sqrt{d})$.
3. **Volume integration and union bound.** Integrate the thin-pancake slice width over $B_r(0)$ to bound the stuck-region probability by $\delta$, and bound the total number of escape phases by $(f(x_0) - f^*) / \Delta f_{\mathrm{escape}}$.

## Sources

- C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points efficiently*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 1724–1732, Theorem 3. <https://proceedings.mlr.press/v70/jin17a.html>
