# Strong maxmin solutions are equilibria of the seller–Nature game for every selection

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), fix a measurable space $X$. Let $\mathcal M(X)$ be the set of mechanisms in which each bidder's message space is $M_i \cup \{1, \dots, k_i\}$ for a measurable $M_i \subseteq X$ and an integer $k_i \ge 0$, and $\mathcal S(X)$ the set of information structures whose signal spaces are of the same form. Let $\mathcal B(X)$ be the set of selections $\beta^*$ assigning an equilibrium $\beta^*(M, S) \in B(M, S)$ to every pair in $\mathcal M(X) \times \mathcal S(X)$ with $B(M, S) \neq \varnothing$. For $\beta^* \in \mathcal B(X)$, the game $G(X, \beta^*)$ lets the seller choose $M \in \mathcal M(X)$ and Nature choose $S \in \mathcal S(X)$ simultaneously, with payoffs $\Pi(M, S, \beta^*(M, S))$ and $-\Pi(M, S, \beta^*(M, S))$ when $B(M, S) \neq \varnothing$ and $-\infty$ for both otherwise; a Nash equilibrium $(M, S)$ is *nontrivial* if $B(M, S) \neq \varnothing$.

For a pair $(M, S)$, the following are equivalent:

1. there is a strategy profile $\beta$ such that $(M, S, \beta)$ is a [strong maxmin solution](strong-maxmin-solutions.md);
2. there is a measurable space $X$ such that $(M, S)$ is a nontrivial Nash equilibrium of $G(X, \beta^*)$ for every $\beta^* \in \mathcal B(X)$.

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)
- [Strong maxmin solutions](strong-maxmin-solutions.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Section 2.5, the game $G(X, \beta^*)$ and Proposition 1 (pp. 1319–1320); proof in Appendix A (pp. 1353–1354).
