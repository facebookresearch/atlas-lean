# Merton continuous-time market

Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t\ge 0},P)$ be a filtered probability space carrying a $d$-dimensional standard Brownian motion $W$, with $(\mathcal{F}_t)$ the augmented filtration of $W$. A riskless asset has price $S^0_t=e^{rt}$ with constant interest rate $r$. There are $d$ risky assets whose prices $S^1,\dots,S^d$ follow geometric Brownian motions

$$
dS^i_t=S^i_t\Bigl(\mu_i\,dt+\sum_{j=1}^d\sigma_{ij}\,dW^j_t\Bigr),\qquad i=1,\dots,d,
$$

with constant drift vector $\mu\in\mathbb{R}^d$ and invertible volatility matrix $\sigma=(\sigma_{ij})$; write $\Sigma=\sigma\sigma^{\top}$ and $\mathbf{1}=(1,\dots,1)^{\top}$. An investor chooses a progressively measurable consumption rate $c_t\ge 0$ and a progressively measurable vector $\pi_t\in\mathbb{R}^d$ of amounts held in the risky assets, with $\int_0^t(c_s+|\pi_s|^2)\,ds<\infty$ almost surely for every $t$. The wealth $X$ then evolves by the self-financing equation

$$
dX_t=\bigl(rX_t+\pi_t^{\top}(\mu-r\mathbf{1})-c_t\bigr)\,dt+\pi_t^{\top}\sigma\,dW_t,\qquad X_0=x>0,
$$

and the pair $(c,\pi)$ is admissible if $X_t\ge 0$ for all $t$. Given a utility function $U$, a discount rate $\delta>0$ and, on a finite horizon $T$, a bequest function $U_T$, the investor maximizes

$$
J(c,\pi)=E\Bigl[\int_0^T e^{-\delta t}U(c_t)\,dt+e^{-\delta T}U_T(X_T)\Bigr]
$$

over admissible controls; on an infinite horizon the bequest term is dropped and $T=\infty$. The constant relative risk aversion utility with coefficient $\gamma>0$ is $U(c)=c^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$ and $U(c)=\log c$ for $\gamma=1$.

## Depends on

- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô processes and their quadratic variation](../../../../Probability/stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md)

## Sources

- Robert C. Merton, "Lifetime portfolio selection under uncertainty: the continuous-time case", *The Review of Economics and Statistics* 51(3):247–257, 1969, [doi:10.2307/1926560](https://doi.org/10.2307/1926560).
- Robert C. Merton, "Optimum consumption and portfolio rules in a continuous-time model", *Journal of Economic Theory* 3(4):373–413, 1971, [doi:10.1016/0022-0531(71)90038-x](https://doi.org/10.1016/0022-0531(71)90038-x).
