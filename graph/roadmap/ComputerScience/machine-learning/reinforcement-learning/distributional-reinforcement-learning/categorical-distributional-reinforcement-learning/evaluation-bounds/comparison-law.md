# Comparison law for a frozen endpoint bound

Fix a finite-state, finite-action policy evaluation problem with a stationary policy $\pi$, discount $0\leq\gamma<1$, and grid $z_1<\cdots<z_K$ with $K\geq2$. Write $P=\Pi_{\mathcal C}\mathcal T^\pi$ for the distributional Bellman update followed by categorical projection. Fix $k\geq0$ and let $V$ be either $U_k$ or $L_k$, the [averaged bound from the upper or lower grid endpoint](../monotone-averaged-projected-iterates.md).

For a start time $s\geq0$ and the step sizes $\alpha_t(x,a)\in[0,1]$ of the [mixture update](../categorical-evaluation-with-mixture-updates.md), the comparison law $H^V_t$ is defined at each state–action pair $q=(x,a)$ by

$$
H^V_s(q)=V(q),\qquad H^V_{t+1}(q)=(1-\alpha_t(q))H^V_t(q)+\alpha_t(q)(PV)(q)\quad(t\geq s).
$$

The target is the projected update of the *fixed* bound $V$, not the projected update of $H^V_t$.

## Depends on

- [Averaged bounds from the grid endpoints](../monotone-averaged-projected-iterates.md)
- [Distributional Bellman operator](../../return-distributions-and-policy-evaluation/distributional-bellman-operator.md)
- [Categorical projection](../categorical-projection.md)
- [Step sizes for the categorical mixture update](../categorical-evaluation-with-mixture-updates.md)

## Proof depends on

None.

## Sources

- M. Rowland et al., *An Analysis of Categorical Distributional Reinforcement Learning*, AISTATS 2018, [supplement](https://proceedings.mlr.press/v84/rowland18a/rowland18a-supp.pdf), §9.1 (the endpoint bounds) and §9.3, equation (14) (upper comparison and its lower counterpart).
