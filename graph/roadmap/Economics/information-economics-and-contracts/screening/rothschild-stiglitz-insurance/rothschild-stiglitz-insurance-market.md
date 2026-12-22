# Rothschild–Stiglitz insurance market

Each individual has wealth $W$ and suffers a loss $d\in(0,W)$ with probability $p\in\lbrace p_L,p_H\rbrace$, where $0\lt p_L\lt p_H\lt 1$; a fraction $\lambda\in(0,1)$ of the population is high risk. All individuals have the same von Neumann–Morgenstern utility $u$, strictly increasing and strictly concave, and evaluate their income in the two states by its [expected utility](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md). A **contract** $\alpha=(\alpha_1,\alpha_2)$ specifies a premium $\alpha_1$ and a net payment $\alpha_2$ in the event of a loss, giving expected utility and expected profit

$$
V(p,\alpha)=(1-p)\,u(W-\alpha_1)+p\,u(W-d+\alpha_2),\qquad \Pi(p,\alpha)=(1-p)\,\alpha_1-p\,\alpha_2.
$$

Risk-neutral firms offer contracts and each individual buys the contract she prefers among those offered. A **Rothschild–Stiglitz equilibrium** is a set of contracts such that, when individuals choose among them, no contract in the set makes negative expected profit, and no contract outside the set would make strictly positive expected profit if it were offered in addition. An equilibrium is **pooling** if both types buy the same contract and **separating** otherwise.

Rothschild and Stiglitz (1976, Section I.4) state the second condition with nonnegative rather than strictly positive profit. This page uses the later, strictly positive form, under which a deviating contract breaks an equilibrium only if it is strictly profitable. It is the form of the game-theoretic treatment of competitive screening in Mas-Colell, Whinston and Green (1995, Section 13.D), where firms first offer contracts, workers then choose among them, and a subgame perfect Nash equilibrium rules out exactly the strictly profitable deviations.

## Depends on

- [Expected utility of a lottery](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Sections I.1–I.4 (demand, supply and the definition of equilibrium).
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Chapter 13, Section 13.D (screening), pp. 460–467, including Lemma 13.D.2 and Proposition 13.D.2.
