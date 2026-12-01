# Conditional moments of the chain-ladder factor in the Bayes chain-ladder model

In the [Bayes chain-ladder model](bayes-chain-ladder-model.md), the classical chain-ladder factor $\hat F_j = S_{j+1}^{[I-j-1]}/S_j^{[I-j-1]}$ satisfies

$$\mathbb E\bigl[\hat F_j \bigm| \mathbf F, \mathcal B_j\bigr] = F_j, \qquad \operatorname{Var}\bigl[\hat F_j \bigm| \mathbf F, \mathcal B_j\bigr] = \frac{\sigma_j^2(F_j)}{S_j^{[I-j-1]}}.$$

## Depends on

- [Bayes chain-ladder model](bayes-chain-ladder-model.md): the model.
- [Factor](../chain-ladder-completion-of-a-run-off-triangle/factor.md): the classical chain-ladder factor.

## Proof depends on

- [Conditional expectation](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): by (B1)–(B2), given $\mathbf F$ and $\mathcal B_j$ the summands $C_{i,j} Y_{i,j}$, $i \le I - j - 1$, are conditionally uncorrelated, with conditional means $C_{i,j} F_j$ and conditional variances $C_{i,j}\,\sigma_j^2(F_j)$, the $C_{i,j}$ being $\mathcal B_j$-measurable; dividing by $S_j^{[I-j-1]}$ and expanding the conditional second moment of the centred sum term by term gives (3.3)–(3.4).

## Sources

- A. Gisler and M. V. Wüthrich, "Credibility for the chain ladder reserving method", *ASTIN Bulletin* 38(2):565–600, 2008, <https://doi.org/10.2143/AST.38.2.2033354>, (3.3)–(3.4), printed p. 570.
