# Rothschild–Stiglitz Competitive Insurance Screening Theorem

In the competitive insurance screening model:

1. (No pooling.) No Rothschild–Stiglitz equilibrium is pooling.

2. (Uniqueness of the candidate.) In every equilibrium the high-risk individuals buy the full-insurance contract $\alpha_H$ at their fair odds, which leaves wealth $W-p_Hd$ in both states, and the low-risk individuals buy the contract $\alpha_L$ that maximizes $V(p_L,\alpha)$ among the contracts with $\Pi(p_L,\alpha)=0$ and $V(p_H,\alpha)\le V(p_H,\alpha_H)$. In particular there is at most one equilibrium, and in it the low-risk individuals are only partially insured.

3. (Existence.) The pair $\lbrace\alpha_H,\alpha_L\rbrace$ is an equilibrium if and only if no contract $\alpha$ with $V(p_L,\alpha)\gt V(p_L,\alpha_L)$ makes positive expected profit when bought by the whole population, that is, at the average loss probability $\bar p=\lambda p_H+(1-\lambda)p_L$. Consequently no equilibrium exists when the fraction $\lambda$ of high-risk individuals is sufficiently small.

As is standard, equilibrium contracts must earn nonnegative expected profit, and a deviating contract breaks an equilibrium only if it earns strictly positive expected profit.

## Depends on

- [Signaling, Screening and Durable-Monopoly Models](signaling-screening-and-durable-monopoly-models.md)
- [Von Neumann–Morgenstern expected utility representation](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Proof depends on

- [Signaling, Screening and Durable-Monopoly Models](signaling-screening-and-durable-monopoly-models.md)

## Expansion

A proof must show that at any pooling contract the indifference curves of the two types cross with the low-risk curve steeper, so that a contract offering slightly less coverage at a slightly lower premium attracts only low-risk individuals and makes positive profit; that competition drives each type's contract onto its own zero-profit line and gives high-risk individuals full insurance; and that the low-risk contract is the best one on their zero-profit line that the high-risk type does not prefer to $\alpha_H$. For existence it must classify which types a deviating contract attracts and show that only deviations attracting both types can be profitable, and that as $\lambda$ tends to zero a contract close to full insurance at the average odds gives low-risk individuals more than $V(p_L,\alpha_L)$ while remaining profitable.

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326).
