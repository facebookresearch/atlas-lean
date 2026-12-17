# Perturbed gradient descent escapes strict saddles in polylog dimension

On an $\ell$-smooth, $\rho$-Hessian-Lipschitz objective, perturbed gradient descent finds an $(\varepsilon, \sqrt{\rho\varepsilon})$-second-order stationary point in $\tilde{O}(\ell(f(x_0)-f^*)/\varepsilon^2)$ steps with only polylogarithmic dimension dependence.

Let $f : \mathbb{R}^d \to \mathbb{R}$ be $C^2$ with $\ell$-Lipschitz gradient ($\ell > 0$), $\rho$-Lipschitz Hessian ($\rho > 0$), and finite infimum $f^* = \inf_{x \in \mathbb{R}^d} f(x) > -\infty$.

Consider Perturbed Gradient Descent $\mathrm{PGD}(x_0, \ell, \rho, \varepsilon, c, \delta, \Delta_f)$ (Jin et al., Algorithm 2), which sets $\chi = 3 \max\{\log(d \ell \Delta_f / (c \varepsilon^2 \delta)), 4\}$, step size $\eta = c / \ell$, perturbation radius $r = (\sqrt{c} / \chi^2)\, \varepsilon / \ell$, gradient threshold $g_{\mathrm{thres}} = (\sqrt{c} / \chi^2)\, \varepsilon$, decrease threshold $f_{\mathrm{thres}} = (c / \chi^3) \sqrt{\varepsilon^3 / \rho}$ and escape time $t_{\mathrm{thres}} = (\chi / c^2)\, \ell / \sqrt{\rho \varepsilon}$, and at each step $t$:

- if $\|\nabla f(x_t)\|_2 \le g_{\mathrm{thres}}$ and more than $t_{\mathrm{thres}}$ steps have passed since the last perturbation, it records $\tilde{x} = x_t$ and replaces $x_t$ by $\tilde{x} + \xi_t$ with $\xi_t \sim \operatorname{Unif}(B_r(0))$;
- if exactly $t_{\mathrm{thres}}$ steps have passed since the last perturbation and $f(x_t) - f(\tilde{x}) > -f_{\mathrm{thres}}$, it stops and returns $\tilde{x}$;
- then, unless it stopped, it takes the step $x_{t+1} = x_t - \eta \nabla f(x_t)$.

Then there is an absolute constant $c_{\max}$ such that for every $\delta > 0$, every $\varepsilon \le \ell^2 / \rho$, every upper bound $\Delta_f \ge f(x_0) - f^*$ and every constant $c \le c_{\max}$, with probability at least $1 - \delta$, PGD returns an $(\varepsilon, \sqrt{\rho \varepsilon})$-second-order stationary point ($\|\nabla f(x)\|_2 \le \varepsilon$ and $\lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{\rho \varepsilon}$) and terminates within

$$
O\left( \frac{\ell (f(x_0) - f^*)}{\varepsilon^2} \log^4\!\left( \frac{d \ell \Delta_f}{\varepsilon^2 \delta} \right) \right)
$$

iterations. Up to the logarithmic factor, this matches the iteration complexity of finding a first-order stationary point.

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/convex-optimization-algorithms/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Expansion

A complete expansion formalizes the thin-pancake coupling argument:

1. **Coupled trajectories along the negative-curvature eigenvector.** For any point $\tilde{x}$ with $\lambda_{\min}(\nabla^2 f(\tilde{x})) \le -\gamma$, consider two perturbations $w_0, w_0'$ in $B_r(\tilde{x})$ differing by $w_0 - w_0' = r_0 e_1$ along the minimum eigenvector $e_1$ of $\nabla^2 f(\tilde{x})$.
2. **Stuck-region width lemma.** Prove via quadratic expansion and $\rho$-Hessian Lipschitzness that at least one of the two coupled gradient-descent trajectories escapes the local ball and decreases the function by at least $f_{\mathrm{thres}} = (c / \chi^3) \sqrt{\varepsilon^3 / \rho}$ within $t_{\mathrm{thres}}$ steps whenever $r_0$ exceeds the thin-pancake thickness $O(r \delta / \sqrt{d})$.
3. **Volume integration and union bound.** Integrate the thin-pancake slice width over $B_r(0)$ to bound the stuck-region probability by $\delta$, and bound the total number of escape phases by $(f(x_0) - f^*) / f_{\mathrm{thres}}$.

## Sources

- C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points efficiently*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 1724–1732, Theorem 3. <https://proceedings.mlr.press/v70/jin17a.html>
