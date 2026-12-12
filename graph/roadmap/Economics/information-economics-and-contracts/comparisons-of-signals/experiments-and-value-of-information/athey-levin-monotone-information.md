# Athey–Levin value of information in monotone problems

Restricting attention to decision makers whose payoffs are single crossing or supermodular in action and state yields information orders weaker than Blackwell's that exactly capture when every such decision maker prefers one experiment.

**Setting.** States $\theta\in\mathbb R$, experiments $X$ and $Y$ with the monotone likelihood ratio property, and monotone decision problems $(u,p)$ with real actions.

**Theorem (Athey and Levin 2018).**

- If $X$ is more effective than $Y$ in Lehmann's sense, every decision maker with single-crossing payoffs and any prior weakly prefers $X$:

    $$
    V(X;u,p)\ge V(Y;u,p).
    $$

- For the smaller class of payoffs that are supermodular in $(a,\theta)$, Athey and Levin characterize the experiments preferred by all such decision makers by a strictly weaker monotone information order, which is necessary and sufficient for that class.

## Expansion

- Reduce to monotone decision rules using MLRP and single crossing.
- For supermodular payoffs, decompose payoffs into sums of indicator-type increasing-difference terms and test the order on these extreme problems.
- Show the resulting condition on joint distributions of signals and states is equivalent to the monotone information order.

## Depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Proof depends on

- [Lehmann effectiveness ordering of experiments](lehmann-location-effectiveness.md)

## Sources

- [Athey, S. and Levin, J. (2018). The value of information in monotone decision problems. Research in Economics 72, 101–116](https://doi.org/10.1016/j.rie.2017.01.001)
