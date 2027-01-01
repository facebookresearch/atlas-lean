# Perturbed gradient descent escapes strict saddles in polylog dimension

Under the assumptions and parameter bounds below, on a bounded-below $C^2$ objective with Lipschitz gradient and Hessian, perturbed gradient descent finds an $(\varepsilon,\sqrt{\rho\varepsilon})$-second-order stationary point with high probability. The iteration bound includes one final escape trial even if the initial objective gap is zero.

Let $d\ge 1$ and let $f : \mathbb{R}^d \to \mathbb{R}$ be $C^2$ with $\ell$-Lipschitz gradient ($\ell > 0$), $\rho$-Lipschitz Hessian ($\rho > 0$), and finite infimum $f^* = \inf_{x \in \mathbb{R}^d} f(x) > -\infty$.

Fix $0<\delta<1$, $0<\varepsilon\le\ell^2/\rho$ and $0<c\le 1/2$. Write $G=f(x_0)-f^*$ and use $\Delta_f\ge\max\{G,\varepsilon^{3/2}/\sqrt\rho\}$ so the logarithm budgets for at least one trial. Consider Perturbed Gradient Descent $\mathrm{PGD}(x_0, \ell, \rho, \varepsilon, c, \delta, \Delta_f)$ (Jin et al., Algorithm 2, with the waiting time rounded up), which sets $\chi = 3 \max\{\log(d \ell \Delta_f / (c \varepsilon^2 \delta)), 4\}$, step size $\eta = c / \ell$, perturbation radius $r = (\sqrt{c} / \chi^2)\, \varepsilon / \ell$, gradient threshold $g_{\mathrm{thres}} = (\sqrt{c} / \chi^2)\, \varepsilon$, decrease threshold $f_{\mathrm{thres}} = (c / \chi^3) \sqrt{\varepsilon^3 / \rho}$ and escape time $t_{\mathrm{thres}} = \lceil (\chi / c^2)\, \ell / \sqrt{\rho \varepsilon}\rceil$, and at each step $t$:

- if $\|\nabla f(x_t)\|_2 \le g_{\mathrm{thres}}$ and (either no perturbation has occurred yet or more than $t_{\mathrm{thres}}$ steps have passed since the last perturbation), it records $\tilde{x} = x_t$ and replaces $x_t$ by $\tilde{x} + \xi_t$ with an independent fresh draw $\xi_t \sim \operatorname{Unif}(B_r(0))$;
- if exactly $t_{\mathrm{thres}}$ steps have passed since the last perturbation and $f(x_t) - f(\tilde{x}) > -f_{\mathrm{thres}}$, it stops and returns $\tilde{x}$;
- then, unless it stopped, it takes the step $x_{t+1} = x_t - \eta \nabla f(x_t)$.

There is an absolute $c_{\max}>0$ such that, under the preceding assumptions with $0<c\le\min\{c_{\max},1/2\}$, with probability at least $1 - \delta$, PGD returns an $(\varepsilon, \sqrt{\rho \varepsilon})$-second-order stationary point ($\|\nabla f(x)\|_2 \le \varepsilon$ and $\lambda_{\min}(\nabla^2 f(x)) \ge -\sqrt{\rho \varepsilon}$) and terminates within

$$
O\left(\frac{\chi^4\ell G}{c^3\varepsilon^2}+t_{\mathrm{thres}}+1\right)
$$

iterations. Only the first term charges progress against the initial objective gap; the additive term covers the terminal trial.

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Expansion

- Prove that if $f$ is $\ell$-smooth and $0<\eta<1/\ell$, then a gradient step $x_{t+1}=x_t-\eta\nabla f(x_t)$ satisfies $f(x_{t+1})\le f(x_t)-\frac{\eta}{2}\|\nabla f(x_t)\|^2$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 12).
- In the local escape estimates let $\delta$ denote the local failure budget, not the run-wide one. Define, for $\gamma>0$ with $\kappa=\ell/\gamma\ge1$, $\delta\in(0,d\kappa/e]$ and a positive step size $\eta$, the units $\mathscr F=\eta\ell\,\frac{\gamma^3}{\rho^2}\log(d\kappa/\delta)^{-3}$, $\mathscr G=\sqrt{\eta\ell}\,\frac{\gamma^2}{\rho}\log(d\kappa/\delta)^{-2}$, $\mathscr S=\sqrt{\eta\ell}\,\frac{\gamma}{\rho}\log(d\kappa/\delta)^{-1}$ and $\mathscr T=\log(d\kappa/\delta)/(\eta\gamma)$, and, for a point $\tilde x$ with $H=\nabla^2f(\tilde x)$, the quadratic approximation $\tilde f_y(x)=f(y)+\nabla f(y)^\top(x-y)+\frac12(x-y)^\top H(x-y)$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Sections A.2 and A.3).
- Prove that for every constant $\hat c\ge3$ there is an absolute constant $c_{\max}$ such that, if $\|\nabla f(\tilde x)\|\le\mathscr G$, $\lambda_{\min}(\nabla^2f(\tilde x))\le-\gamma$, $\|u_0-\tilde x\|\le2\mathscr S/(\kappa\log(d\kappa/\delta))$, $0<\eta\le c_{\max}/\ell$, $u_t$ are the gradient-descent iterates from $u_0$ and $T=\min\{\inf\{t:\tilde f_{u_0}(u_t)-f(u_0)\le-3\mathscr F\},\lceil\hat c\mathscr T\rceil\}$, then $\|u_t-\tilde x\|\le100\,\hat c\,\mathscr S$ for all $t<T$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 16).
- Prove that there are absolute constants $c_{\max}$ and $\hat c$ such that, under the same conditions on $f$ and $\tilde x$, with $r=\mathscr S/(\kappa\log(d\kappa/\delta))$, $e_1$ a unit eigenvector of $\nabla^2f(\tilde x)$ for its smallest eigenvalue, $\|u_0-\tilde x\|\le r$, $w_0=u_0+\mu re_1$ with $\mu\in[\delta/(2\sqrt d),1]$, $w_t$ and $u_t$ the gradient-descent iterates from $w_0$ and $u_0$ respectively, with $0<\eta\le c_{\max}/\ell$ and $T=\min\{\inf\{t:\tilde f_{w_0}(w_t)-f(w_0)\le-3\mathscr F\},\lceil\hat c\mathscr T\rceil\}$, if the gradient-descent iterates from $u_0$ satisfy $\|u_t-\tilde x\|\le100\,\hat c\,\mathscr S$ for all $t<T$, then $T<\lceil\hat c\mathscr T\rceil$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 17).
- Prove that there is an absolute constant $c_{\max}$ such that, for $u_0$ and $w_0=u_0+\mu re_1$ as above, $0<\eta\le c_{\max}/\ell$ and every integer $T\ge\lceil\mathscr T/c_{\max}\rceil$, the gradient-descent iterates from $u_0$ and from $w_0$ satisfy $\min\{f(u_T)-f(u_0),f(w_T)-f(w_0)\}\le-2.5\mathscr F$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 15).
- Prove that for every step size $\eta>0$, if $\|\nabla f(\tilde x)\|\le\mathscr G$ and $\|\xi\|\le r$, then $f(\tilde x+\xi)-f(\tilde x)\le\mathscr Gr+\frac\ell2r^2=\frac{3\mathscr F}{2\kappa\log(d\kappa/\delta)}\le\frac32\mathscr F$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14). The equality uses $\ell r=\mathscr G$, and the last step uses $\kappa\ge1$ and $\log(d\kappa/\delta)\ge1$. An upper bound on $\eta$ is needed only for the gradient steps after the perturbation.
- Prove that $\Gamma(x+1)/\Gamma(x+\frac12)<\sqrt{x+\frac12}$ for every $x\ge0$ (used without proof in Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14).
- Under the small-gradient and negative-curvature assumptions above, with $0<\eta\le c_{\max}/\ell$, fix an integer $T\ge\lceil\mathscr T/c_{\max}\rceil$. Prove that the set $\mathcal X_{\mathrm{stuck}}$ of points $x_0$ of the ball $B_{\tilde x}(r)$ from which the gradient-descent iterates satisfy $f(x_T)-f(x_0)>-2.5\mathscr F$ has volume at most $\delta$ times the volume of $B_{\tilde x}(r)$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, proof of Lemma 14).
- Prove that there is an absolute constant $c_{\max}$ such that, if $\|\nabla f(\tilde x)\|\le\mathscr G$, $\lambda_{\min}(\nabla^2f(\tilde x))\le-\gamma$, $x_0=\tilde x+\xi$ with $\xi$ uniform on the ball of radius $r$ and $0<\eta\le c_{\max}/\ell$, then with probability at least $1-\delta$ the gradient-descent iterates satisfy $f(x_T)-f(\tilde x)\le-\mathscr F$ for every integer $T\ge\lceil\mathscr T/c_{\max}\rceil$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, Lemma 14).
- Prove that, with the rounded parameters above, $\gamma=\sqrt{\rho\varepsilon}$ and local failure budget $d(\ell/\gamma)e^{-\chi}$, if $\|\nabla f(\tilde x_t)\|\le g_{\mathrm{thres}}$ and $\lambda_{\min}(\nabla^2f(\tilde x_t))\le-\sqrt{\rho\varepsilon}$, then after the perturbation and $t_{\mathrm{thres}}$ gradient steps $f(x_{t+t_{\mathrm{thres}}})-f(\tilde x_t)\le-f_{\mathrm{thres}}$ with probability at least $1-\frac{d\ell}{\sqrt{\rho\varepsilon}}e^{-\chi}$ (Jin, Ge, Netrapalli, Kakade and Jordan, 2017, arXiv:1703.00887v1, the local escape argument in Section A.1 and the substitution after Lemma 14 in Section A.2).
- Charge only completed progress blocks. An unperturbed large-gradient step decreases the objective by at least $\eta g_{\mathrm{thres}}^2/2$. A successful perturbation block decreases it by at least $f_{\mathrm{thres}}$ relative to the recorded point and costs at most $t_{\mathrm{thres}}+1$ steps, including the next unperturbed step. Neither an unfinished block nor the terminal trial is charged this way (compare Jin et al., proof of Theorem 3) (not read; unverified).
- Bound the number of large-gradient steps outside these blocks by $2G/(\eta g_{\mathrm{thres}}^2)$ and the number of successful blocks by $G/f_{\mathrm{thres}}$. Add at most $t_{\mathrm{thres}}+1$ iterations for the final trial to obtain the displayed bound.
- Include the final perturbation: there are at most $1+\lfloor G/f_{\mathrm{thres}}\rfloor$ trials. Conditioned on the history before each perturbation, the probability that it returns a point with curvature below $-\sqrt{\rho\varepsilon}$ is at most $d\ell e^{-\chi}/\sqrt{\rho\varepsilon}$.
- Check the union bound with $A=d\ell\Delta_f/(c\varepsilon^2)$. Since $d\ell/\sqrt{\rho\varepsilon}\le A$, the total failure probability is at most $(1+\chi^3)A e^{-\chi}\le\delta$: use $A\le\delta e^{\chi/3}$ and $(1+\chi^3)e^{-2\chi/3}\le1$ for $\chi\ge12$.

## Sources

- C. Jin, R. Ge, P. Netrapalli, S. M. Kakade, and M. I. Jordan, *How to escape saddle points efficiently*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 1724–1732, Theorem 3. <https://proceedings.mlr.press/v70/jin17a.html>
- arXiv:1703.00887v1 (2017), read; published as C. Jin, R. Ge, P. Netrapalli, S. M. Kakade and M. I. Jordan, *Proceedings of the 34th International Conference on Machine Learning* (ICML 2017), PMLR 70, 1724–1732.
