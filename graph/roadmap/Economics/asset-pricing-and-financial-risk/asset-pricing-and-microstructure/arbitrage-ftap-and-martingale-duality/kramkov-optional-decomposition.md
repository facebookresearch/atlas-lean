# Optional decomposition of supermartingales

A nonnegative process that is a supermartingale under every equivalent local martingale measure equals its initial value plus the gains of a self-financing strategy minus a nondecreasing consumption process; the strategy is admissible when the initial value is bounded. This optional decomposition underlies superhedging in incomplete markets.

**Setting.** Let $S$ be a locally bounded $\mathbb{R}^d$-valued semimartingale on $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ satisfying the usual conditions, with $\mathcal{M}^e_{\mathrm{loc}}(S)\neq\emptyset$ (see [equivalent martingale measures](equivalent-martingale-measure.md)). Let $V$ be a nonnegative adapted process with right-continuous paths having left limits.

**Theorem (Kramkov 1996).** If $V$ is a $Q$-supermartingale for every $Q\in\mathcal{M}^e_{\mathrm{loc}}(S)$, then there are $H\in L(S)$ and an adapted, right-continuous, nondecreasing process $C$ with $C_0=0$ such that

$$
V_t=V_0+(H\cdot S)_t-C_t,\qquad 0\le t\le T,\ \text{almost surely}.
$$

Since $V\ge0$ and $C\ge0$, $(H\cdot S)_t\ge -V_0$. Thus $H$ is $a$-[admissible](admissible-self-financing-strategy.md) when $V_0\le a$ almost surely for a deterministic $a$; otherwise this inequality alone does not give a deterministic admissibility bound. Conversely, every process of this form with $H$ admissible and $V_0$ integrable under each $Q\in\mathcal{M}^e_{\mathrm{loc}}(S)$ is a $Q$-supermartingale for each such $Q$. The process $C$ is optional but in general not predictable.

## Expansion

- For each fixed $Q$, the Doob-Meyer decomposition gives $V=V_0+M^Q-A^Q$ with a $Q$-local martingale $M^Q$ and a predictable nondecreasing $A^Q$.
- Perturb $Q$ by densities $\mathcal{E}(\varepsilon L)$ for bounded $Q$-martingales $L$ strongly orthogonal to $S$; the supermartingale property under all perturbations forces the component of $M^Q$ orthogonal to stochastic integrals of $S$ to be dominated by the drift and ultimately absorbed into a nondecreasing term.
- Construct $H$ by exhausting $[0,T]$ with stopping times and using closedness of the set of stochastic integrals in the semimartingale topology; then set $C=V_0+H\cdot S-V$ and verify it is nondecreasing.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Proof depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Sources

- [Kramkov, Optional decomposition of supermartingales and hedging contingent claims in incomplete security markets (1996)](https://doi.org/10.1007/bf01191909)
