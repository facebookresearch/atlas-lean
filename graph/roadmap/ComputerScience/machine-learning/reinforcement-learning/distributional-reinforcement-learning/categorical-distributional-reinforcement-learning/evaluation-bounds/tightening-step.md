# Tightening one sandwich when the accumulated noise vanishes

Fix a sample path of the [categorical evaluation mixture update](../categorical-evaluation-with-mixture-updates.md) for a stationary policy on finite state and action sets, with $0\leq\gamma<1$, grid $z_1<\cdots<z_K$ ($K\geq2$), and initial laws supported in $[z_1,z_K]$. Let $\eta_t$ be its collection of return laws. Write $L_k,U_k$ for the [averaged lower and upper endpoint bounds](../monotone-averaged-projected-iterates.md), and $\preceq$ for first-order stochastic dominance at every state–action pair.

Fix integers $k,s\geq0$. Assume that $L_k\preceq\eta_t\preceq U_k$ for every $t\geq s$. For each state–action pair $q$, suppose the steps $\alpha_t(q)\in[0,1]$ satisfy $\sum_{t\geq s}\alpha_t(q)=\infty$. Suppose also that the [noise accumulated from $s$](accumulated-noise.md) vanishes on the grid half-lines: for every $q$ and $i=1,\ldots,K$,

$$
\lim_{t\to\infty}W_t(q)((-\infty,z_i])=0.
$$

Then there is a finite integer $s'\geq s$ such that $L_{k+1}\preceq\eta_t\preceq U_{k+1}$ for all $t\geq s'$.

## Depends on

- [Categorical mixture update](../categorical-evaluation-with-mixture-updates.md)
- [Averaged endpoint bounds](../monotone-averaged-projected-iterates.md)
- [First-order stochastic domination](../../../../../../Probability/correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md)
- [Accumulated sampling noise](accumulated-noise.md)

## Proof depends on

- [CDF bounds for the sampled iterate](cdf-comparison.md)
- [Products of one minus the step sizes vanish](../../../stochastic-approximation-and-temporal-difference/tendsto-prod-one-sub-of-tendsto-sum.md)
- [Monotonicity of the averaged endpoint bounds](../monotone-averaged-projected-iterates.md)

## Sources

- M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, [supplement](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf), §9.3, the induction step in the proof of Lemma 6, especially equation (15) and the comparison at the grid points.
- J. N. Tsitsiklis, [*Asynchronous Stochastic Approximation and Q-Learning*](https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf), *Machine Learning* 16 (1994), §5, pp. 194–195 (the step-size product and positive-gap comparison).
