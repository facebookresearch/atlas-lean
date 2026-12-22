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

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Expansion

- Prove that if $f$ is $\ell$-smooth and $0<\eta<1/\ell$, then a gradient step $x_{t+1}=x_t-\eta\nabla f(x_t)$ satisfies $f(x_{t+1})\le f(x_t)-\frac{\eta}{2}\|\nabla f(x_t)\|^2$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 12).
- Define, for $\gamma>0$ with $\kappa=\ell/\gamma\ge1$, $\delta\in(0,d\kappa/e]$ and a step size $\eta$, the units $\mathscr F=\eta\ell\,\frac{\gamma^3}{\rho^2}\log(d\kappa/\delta)^{-3}$, $\mathscr G=\sqrt{\eta\ell}\,\frac{\gamma^2}{\rho}\log(d\kappa/\delta)^{-2}$, $\mathscr S=\sqrt{\eta\ell}\,\frac{\gamma}{\rho}\log(d\kappa/\delta)^{-1}$ and $\mathscr T=\log(d\kappa/\delta)/(\eta\gamma)$, and, for a point $\tilde x$ with $H=\nabla^2f(\tilde x)$, the quadratic approximation $\tilde f_y(x)=f(y)+\nabla f(y)^\top(x-y)+\frac12(x-y)^\top H(x-y)$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Sections A.2 and A.3).
- Prove that for every constant $\hat c\ge3$ there is an absolute constant $c_{\max}$ such that, if $\|\nabla f(\tilde x)\|\le\mathscr G$, $\lambda_{\min}(\nabla^2f(\tilde x))\le-\gamma$, $\|u_0-\tilde x\|\le2\mathscr S/(\kappa\log(d\kappa/\delta))$, $\eta\le c_{\max}/\ell$, $u_t$ are the gradient-descent iterates from $u_0$ and $T=\min\{\inf\{t:\tilde f_{u_0}(u_t)-f(u_0)\le-3\mathscr F\},\hat c\mathscr T\}$, then $\|u_t-\tilde x\|\le100\,\hat c\,\mathscr S$ for all $t<T$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 16).
- Prove that there are absolute constants $c_{\max}$ and $\hat c$ such that, under the same conditions on $f$ and $\tilde x$, with $r=\mathscr S/(\kappa\log(d\kappa/\delta))$, $e_1$ a unit eigenvector of $\nabla^2f(\tilde x)$ for its smallest eigenvalue, $\|u_0-\tilde x\|\le r$, $w_0=u_0+\mu re_1$ with $\mu\in[\delta/(2\sqrt d),1]$, $\eta\le c_{\max}/\ell$ and $T=\min\{\inf\{t:\tilde f_{w_0}(w_t)-f(w_0)\le-3\mathscr F\},\hat c\mathscr T\}$, if the gradient-descent iterates from $u_0$ satisfy $\|u_t-\tilde x\|\le100\,\hat c\,\mathscr S$ for all $t<T$, then $T<\hat c\mathscr T$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 17).
- Prove that there is an absolute constant $c_{\max}$ such that, for $u_0$ and $w_0=u_0+\mu re_1$ as above, $\eta\le c_{\max}/\ell$ and every $T\ge\mathscr T/c_{\max}$, the gradient-descent iterates from $u_0$ and from $w_0$ satisfy $\min\{f(u_T)-f(u_0),f(w_T)-f(w_0)\}\le-2.5\mathscr F$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 15).
- Prove that if $\|\nabla f(\tilde x)\|\le\mathscr G$ and $\|\xi\|\le r$, then $f(\tilde x+\xi)-f(\tilde x)\le\frac32\mathscr F$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14).
- Prove that $\Gamma(x+1)/\Gamma(x+\frac12)<\sqrt{x+\frac12}$ for every $x\ge0$ (used without proof in Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14).
- Prove that the set $\mathcal X_{\mathrm{stuck}}$ of points $x_0$ of the ball $B_{\tilde x}(r)$ from which the gradient-descent iterates satisfy $f(x_T)-f(x_0)>-2.5\mathscr F$ has volume at most $\delta$ times the volume of $B_{\tilde x}(r)$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14).
- Prove that there is an absolute constant $c_{\max}$ such that, if $\|\nabla f(\tilde x)\|\le\mathscr G$, $\lambda_{\min}(\nabla^2f(\tilde x))\le-\gamma$, $x_0=\tilde x+\xi$ with $\xi$ uniform on the ball of radius $r$ and $\eta\le c_{\max}/\ell$, then with probability at least $1-\delta$ the gradient-descent iterates satisfy $f(x_T)-f(\tilde x)\le-\mathscr F$ for every $T\ge\mathscr T/c_{\max}$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 14).
- Prove that, with the parameters of Algorithm 2, if $\|\nabla f(\tilde x_t)\|\le g_{\mathrm{thres}}$ and $\lambda_{\min}(\nabla^2f(\tilde x_t))\le-\sqrt{\rho\varepsilon}$, then after the perturbation and $t_{\mathrm{thres}}$ gradient steps $f(x_{t+t_{\mathrm{thres}}})-f(\tilde x_t)\le-f_{\mathrm{thres}}$ with probability at least $1-\frac{d\ell}{\sqrt{\rho\varepsilon}}e^{-\chi}$ (stated without proof in Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Section A.2, after Lemma 14).
- Prove that, for $c\le\min\{c_{\max},1/2\}$, as long as PGD has not terminated its iterates decrease $f$ on average by at least $\frac{c^3}{\chi^4}\cdot\frac{\varepsilon^2}{\ell}$ per step (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Theorem 3).
- Prove that PGD terminates within $\frac{\chi^4}{c^3}\cdot\frac{\ell(f(x_0)-f^*)}{\varepsilon^2}$ iterations (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Theorem 3).
- Prove that during one run PGD adds at most $\frac{\chi^3}{c}\cdot\frac{\sqrt{\rho\varepsilon}\,(f(x_0)-f^*)}{\varepsilon^2}$ perturbations (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Theorem 3).
- Prove that, for $\chi=3\max\{\log(d\ell\Delta_f/(c\varepsilon^2\delta)),4\}$, $\frac{\chi^3e^{-\chi}}{c}\cdot\frac{d\ell(f(x_0)-f^*)}{\varepsilon^2}\le\delta$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Theorem 3).

## Sources

- C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points efficiently*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 1724–1732, Theorem 3. <https://proceedings.mlr.press/v70/jin17a.html>
- arXiv:1703.00887v1 (2017), read; published as C. Jin, R. Ge, P. Netrapalli, S. M. Kakade and M. I. Jordan, *Proceedings of the 34th International Conference on Machine Learning* (ICML 2017), PMLR 70, 1724–1732.
