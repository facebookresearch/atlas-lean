# Strong survivability gives strict feasibility

Take a [production economy](production-economy-and-walrasian-equilibrium.md) in which every production set $Y_j$ is convex, and assume *strong survivability*: for each consumer $i$ there are $\hat x_i \in X_i$ and vectors $\hat y_{ij} \in Y_j$ with

$$\hat x_i < e_i + \sum_j \theta_{ij}\hat y_{ij}$$

in every coordinate.

**Theorem.** The economy is strictly feasible.

**Proof.** Put $\hat y_j = \sum_i \theta_{ij}\hat y_{ij}$. Since $\theta_{ij} \ge 0$ and $\sum_i \theta_{ij} = 1$, it is a convex combination of points of $Y_j$, so $\hat y_j \in Y_j$. Summing the strict inequalities over $i$,

$$\sum_i \hat x_i - \sum_i e_i < \sum_i\sum_j \theta_{ij}\hat y_{ij} = \sum_j \hat y_j$$

in every coordinate, so the excess demand of $(\hat x_i)_i$ and $(\hat y_j)_j$ is negative in every coordinate. ∎

## Depends on

- [Production economy and Walrasian equilibrium](production-economy-and-walrasian-equilibrium.md)

## Proof depends on

None.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 4, Assumption (A6), and Section 5, Proposition 4 with its proof. Locators are to the published article, read from the copy on the second author's university page, pages 40 and 42.
