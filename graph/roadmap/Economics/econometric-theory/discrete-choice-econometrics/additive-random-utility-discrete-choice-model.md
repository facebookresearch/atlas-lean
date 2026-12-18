# Additive random utility discrete choice model

An **additive random utility model** (ARUM) for a finite set of alternatives $\mathcal{J} = \{1, \dots, J\}$, $J \ge 2$, assigns to each alternative $j$ the utility

$$
U_j = V_j + \varepsilon_j ,
$$

where $V = (V_1, \dots, V_J) \in \mathbb{R}^J$ is the **systematic utility** and $\varepsilon = (\varepsilon_1, \dots, \varepsilon_J)$ is a random vector with an absolutely continuous distribution on $\mathbb{R}^J$, so that ties occur with probability zero. The agent chooses an alternative maximizing $U_j$ over the alternatives available. For a **choice set** $C \subseteq \mathcal{J}$ with at least two elements, the **choice probabilities** are

$$
P_j(V; C) = \Pr\Big(U_j \gt U_k \text{ for all } k \in C,\ k \ne j\Big), \qquad j \in C,
$$

and $P_j(V) = P_j(V; \mathcal{J})$ for the full set.

## Depends on

None.

## Remarks

- The leading specification takes $\varepsilon_1, \dots, \varepsilon_J$ independent, each with the Gumbel law of scale $1$; its distribution function is recorded on [Gumbel CDF](../../../Probability/distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md).

## Sources

- Daniel McFadden, "Econometric analysis of qualitative response models", in Z. Griliches and M. D. Intriligator (eds.), *Handbook of Econometrics*, Vol. 2, Ch. 24, 1984, [doi:10.1016/s1573-4412(84)02016-x](https://doi.org/10.1016/s1573-4412(84)02016-x).
- Daniel McFadden, "Economic Choices", *The American Economic Review* 91(3):351–378, 2001, [doi:10.1257/aer.91.3.351](https://doi.org/10.1257/aer.91.3.351).
