# Continuous-Time Portfolio and Forward-Rate Models

Fix a filtered probability space $(\Omega,\mathcal{F},(\mathcal{F}_t),P)$ carrying a $d$-dimensional standard Brownian motion $W$, with $(\mathcal{F}_t)$ its augmented filtration.

**Merton market and investor.** A riskless asset has price $B_t=e^{rt}$ with constant interest rate $r$. There are $n=d$ risky assets with prices $S^i$ following geometric Brownian motions

$$
dS^i_t=S^i_t\Bigl(\mu_i\,dt+\sum_{j=1}^d\sigma_{ij}\,dW^j_t\Bigr),\qquad i=1,\dots,n,
$$

with constant drift vector $\mu\in\mathbb{R}^n$ and invertible volatility matrix $\sigma=(\sigma_{ij})$; write $\Sigma=\sigma\sigma^{\top}$ and $\mathbf{1}=(1,\dots,1)^{\top}$. An investor chooses a progressively measurable consumption rate $c_t\ge 0$ and a vector $\pi_t\in\mathbb{R}^n$ of amounts held in the risky assets, with $\int_0^T(c_t+|\pi_t|^2)\,dt<\infty$ almost surely for every $T$. The wealth $X$ then evolves by the self-financing equation

$$
dX_t=\bigl(rX_t+\pi_t^{\top}(\mu-r\mathbf{1})-c_t\bigr)\,dt+\pi_t^{\top}\sigma\,dW_t,\qquad X_0=x>0,
$$

and the pair $(c,\pi)$ is admissible if $X_t\ge 0$ for all $t$. Given a utility function $U$, a discount rate $\delta>0$ and, on a finite horizon $T$, a bequest function $U_T$, the investor maximizes

$$
J(c,\pi)=E\Bigl[\int_0^T e^{-\delta t}U(c_t)\,dt+e^{-\delta T}U_T(X_T)\Bigr]
$$

over admissible controls; on an infinite horizon the bequest term is dropped and $T=\infty$. The constant relative risk aversion utility with coefficient $\gamma>0$ is $U(c)=c^{1-\gamma}/(1-\gamma)$ for $\gamma\ne 1$ and $U(c)=\log c$ for $\gamma=1$.

**Forward-rate model.** Fix a nonnegative final date $\tau\ge 0$. A forward-rate model is a family of processes $f(t,T)$, $0\le t\le T\le\tau$, with

$$
f(t,T)=f(0,T)+\int_0^t\alpha(s,T)\,ds+\int_0^t\sigma_f(s,T)\cdot dW_s,
$$

where the initial curve $T\mapsto f(0,T)$ is deterministic and continuous and the drift $\alpha(\cdot,T)$ and the $\mathbb{R}^d$-valued forward-rate volatility $\sigma_f(\cdot,T)$ are jointly measurable and adapted. The symbol $p(t,T)$ for bond prices is kept distinct from the probability measure $P$, and $\sigma_f$ from the volatility matrix $\sigma$ of the Merton market. The price at time $t$ of the zero-coupon bond paying one unit at $T$, the short rate and the money-market account are

$$
p(t,T)=\exp\Bigl(-\int_t^T f(t,u)\,du\Bigr),\qquad r(t)=f(t,t),\qquad B(t)=\exp\Bigl(\int_0^t r(s)\,ds\Bigr).
$$

An equivalent martingale measure is a probability measure $Q$ equivalent to $P$ under which every discounted bond price $p(t,T)/B(t)$, $0\le t\le T$, is a martingale.

## Depends on

- [Girsanov Change of Measure for Bounded Drift](../../../../Probability/stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [Expected Utility Representation](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Sources

- Robert C. Merton, "Optimum consumption and portfolio rules in a continuous-time model", *Journal of Economic Theory* 3(4):373–413, 1971, [doi:10.1016/0022-0531(71)90038-x](https://doi.org/10.1016/0022-0531(71)90038-x).
- David Heath, Robert Jarrow, and Andrew Morton, "Bond Pricing and the Term Structure of Interest Rates: A New Methodology for Contingent Claims Valuation", *Econometrica* 60(1):77–105, 1992, [doi:10.2307/2951677](https://doi.org/10.2307/2951677).
