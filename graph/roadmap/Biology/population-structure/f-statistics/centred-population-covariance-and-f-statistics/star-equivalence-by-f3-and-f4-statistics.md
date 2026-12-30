# A drift model is star-equivalent exactly if its f4 vanish and its f3 are nonnegative

Consider a real-valued, square-integrable [drift model](../patterson-s-f-statistics/drift-model.md) on a finite set of $n \ge 4$ populations, with the statistics [$f_2$](../patterson-s-f-statistics/f2.md), [$f_3$](../patterson-s-f-statistics/f3.md) and [$f_4$](../patterson-s-f-statistics/f4.md).

1. There are real numbers $s_i$ with $f_2(i, j) = s_i + s_j$ for all $i \ne j$ if and only if $f_4(i, j; k, l) = 0$ for all pairwise distinct $i, j, k, l$.
2. The model has the $f_2$ matrix of a star tree with nonnegative pendant lengths if and only if $f_4(i, j; k, l) = 0$ for all pairwise distinct $i, j, k, l$ and $f_3(i; j, k) \ge 0$ for all pairwise distinct $i, j, k$. The pendant length of $i$ is then $f_3(i; j, k)$, for any such $j, k$.

For $n = 4$ the condition on $f_4$ consists of two independent linear equations, $f_4(1, 2; 3, 4) = f_4(1, 3; 2, 4) = 0$.

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [f3 statistic](../patterson-s-f-statistics/f3.md)
- [f4 statistic](../patterson-s-f-statistics/f4.md)
- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md), for star trees with nonnegative pendant lengths

## Proof depends on

- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md)
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md)
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md)

## Expansion

A good expansion proves first that $f_3(i; j, k)$ does not depend on $j$ and $k$ if the $f_4$ vanish.

## Related topics

- [Star equivalence of trees and of models with private drift](star-equivalence-of-trees-and-of-models-with-private-drift.md)

## Sources

- The statement is derived here.
