# Leeper active and passive policy regimes

In a linear model with an interest-rate rule and a tax rule responding to debt, one active and one passive policy give a unique bounded equilibrium; two passive policies give indeterminacy, and two active ones give no bounded equilibrium unless initial debt and the shocks satisfy a fiscal compatibility condition.

**Setting.** Discount factor $\beta\in(0,1)$; inflation $\pi_t$ is non-predetermined and real debt $b_{t-1}$ is predetermined. Linearizing the Fisher relation under the rule $R_t=\alpha\pi_t+\theta_t$ and the budget under the tax rule $\tau_t=\gamma b_{t-1}+\psi_t$ gives

$$
\mathbb{E}_t\pi_{t+1}=\alpha\beta\,\pi_t+\beta\theta_t,\qquad b_t=(\beta^{-1}-\gamma)\,b_{t-1}-c\,\pi_t+e_t ,
$$

with $c\neq0$ and bounded i.i.d. shocks $\theta_t,e_t$. Monetary policy is *active* if $|\alpha\beta|>1$ and *passive* if $|\alpha\beta|<1$; fiscal policy is *passive* if $|\beta^{-1}-\gamma|<1$ and *active* if $|\beta^{-1}-\gamma|>1$.

**Theorem (Leeper 1991).** Excluding the boundary cases $|\alpha\beta|=1$ and $|\beta^{-1}-\gamma|=1$:

1. active monetary with passive fiscal, or passive monetary with active fiscal, gives a unique bounded equilibrium;
2. both passive gives a continuum of bounded equilibria;
3. With both policies active, the monetary equation fixes a unique bounded inflation path. A bounded equilibrium exists only if the initial debt and the shocks satisfy the resulting forward fiscal solvency condition; absent that compatibility (generically), there is no bounded equilibrium.

## Expansion

- The system is triangular with eigenvalues $\alpha\beta$ (for $\pi$) and $\beta^{-1}-\gamma$ (for $b$).
- Active monetary, passive fiscal: solve the $\pi$ equation forward for a unique bounded $\pi_t$; debt is then stable.
- Passive monetary, active fiscal: the $\pi$ equation leaves the inflation surprise free, and since $c\neq0$ it is pinned uniquely by requiring the explosive debt root to be offset; both passive leaves the surprise free, and both active forces $\pi$ by the forward solution while debt explodes unless the compatibility condition holds, as in the Blanchard-Kahn counting.

## Depends on

- [Singular linear rational expectations system](../dsge-determinacy-and-time-consistency/singular-linear-re-system.md)

## Proof depends on

- [Blanchard-Kahn determinacy theorem](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/blanchard-kahn-determinacy-theorem.md)

## Sources

- Eric M. Leeper, Equilibria under active and passive monetary and fiscal policies, Journal of Monetary Economics 27(1), 129-147, 1991: [doi:10.1016/0304-3932(91)90007-B](https://doi.org/10.1016/0304-3932(91)90007-B)
- Related extension to regime switching: Troy Davig and Eric M. Leeper, Monetary and fiscal policy switching, Journal of Money, Credit and Banking, 2007: [doi:10.1111/j.1538-4616.2007.00047.x](https://doi.org/10.1111/j.1538-4616.2007.00047.x)
