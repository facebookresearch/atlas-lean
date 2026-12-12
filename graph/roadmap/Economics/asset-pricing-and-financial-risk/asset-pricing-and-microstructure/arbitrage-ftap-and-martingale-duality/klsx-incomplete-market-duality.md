# Martingale duality for utility maximization in incomplete Ito markets

In an Ito market with fewer stocks than Brownian motions, optimal consumption and investment are found by completing the market with fictitious assets and choosing a completion with minimal dual value, when there is one; at that completion the fictitious assets are not held.

**Setting.** Let $W$ be an $n$-dimensional Brownian motion on $[0,T]$ with augmented filtration, a bond with bounded interest rate $r_t$, and $m<n$ stocks with $dP^i_t=P^i_t\big(b^i_t\,dt+\sum_{j=1}^n\sigma^{ij}_t\,dW^j_t\big)$, bounded progressively measurable coefficients and $\sigma_t\sigma_t^\top$ uniformly positive definite, and initial prices $P^i_0>0$. Let $\theta=\sigma^\top(\sigma\sigma^\top)^{-1}(b-r\mathbf{1})$ and let $K(\sigma)$ be the progressively measurable $\nu$ with $\sigma_t\nu_t=0$ and $\int_0^T|\nu_t|^2dt<\infty$. For $\nu\in K(\sigma)$ set

$$
H_\nu(t)=\exp\Big(-\int_0^t r_s\,ds-\int_0^t(\theta_s+\nu_s)^\top dW_s-\frac12\int_0^t|\theta_s+\nu_s|^2ds\Big).
$$

An agent with initial wealth $x>0$ maximizes $E[\int_0^TU_1(t,c_t)\,dt+U_2(X_T)]$ over consumption and portfolio pairs keeping wealth nonnegative, where $U_1(t,\cdot)$ and $U_2$ are strictly increasing, strictly concave, continuously differentiable with Inada conditions, inverses of marginal utilities $I_1,I_2$ and conjugates $\tilde U_1,\tilde U_2$. Define the dual functional, for $y>0$,

$$
\tilde J(y;\nu)=E\Big[\int_0^T\tilde U_1(t,yH_\nu(t))\,dt+\tilde U_2(yH_\nu(T))\Big].
$$

**Theorem (Karatzas, Lehoczky, Shreve and Xu 1991).** Assume $\tilde J(y;0)<\infty$ for all $y>0$. An optimal pair $(\hat c,\hat\pi)$ exists if there are $\hat y>0$ and $\hat\nu\in K(\sigma)$ minimizing $\tilde J(\hat y;\cdot)$ such that $E[\int_0^TH_{\hat\nu}(t)I_1(t,\hat yH_{\hat\nu}(t))dt+H_{\hat\nu}(T)I_2(\hat yH_{\hat\nu}(T))]=x$. Then

$$
\hat c_t=I_1(t,\hat yH_{\hat\nu}(t)),\qquad \hat X_T=I_2(\hat yH_{\hat\nu}(T)),
$$

and the optimal policy of the market completed by fictitious assets with market price of risk $\hat\nu$ holds none of them. The source also proves a fairly general existence result for an optimal portfolio, by convex duality and under further conditions on the utilities, which are not reproduced here.

## Expansion

- For admissible completions apply the complete-market duality result with its state-price deflator $H_\nu$ and utility hypotheses. The normalized process $B H_\nu$ is a positive local martingale for pathwise square-integrable $\nu$; use it as a probability density only for a completion for which it is a true martingale.
- Weak duality: the incomplete-market value is at most each completed-market value and at most $\inf_{y>0}(\inf_\nu\tilde J(y;\nu)+xy)$.
- First-order conditions at a dual minimizer show that the completed-market optimal portfolio has zero holdings of fictitious assets, hence is feasible in the original market and attains the bound.
- The dual minimizer is a hypothesis of the theorem, not a conclusion. Under growth conditions on the utilities for which $\nu\mapsto\tilde J(y;\nu)$ is convex, lower semicontinuous and coercive on the Hilbert space of square-integrable processes in $K(\sigma)$, a minimizer on that space exists by weak compactness. Convexity and lower semicontinuity alone do not give one, as $e^x$ on $\mathbb{R}$ shows. The processes in $K(\sigma)$ are square-integrable in time only path by path, so to minimize over all of $K(\sigma)$ one must also show that the two infima agree.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Proof depends on

- [Cox-Huang martingale approach to consumption-portfolio choice](cox-huang-martingale-consumption.md)
- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [Karatzas, Lehoczky, Shreve and Xu, Martingale and duality methods for utility maximization in an incomplete market (1991)](https://doi.org/10.1137/0329039)
