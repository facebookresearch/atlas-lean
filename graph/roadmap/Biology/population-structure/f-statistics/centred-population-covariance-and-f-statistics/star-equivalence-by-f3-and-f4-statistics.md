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

- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md), for star equivalence as the existence of $s\ge0$ with $f_2(i,j)=s_i+s_j$, and then $s_i=f_3(i;j,k)$.
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md), for $2f_3(i;j,k)=f_2(i,j)+f_2(i,k)-f_2(j,k)$.
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md), for $2f_4(i,j;k,l)=f_2(i,l)+f_2(j,k)-f_2(i,k)-f_2(j,l)$ and its relabellings.
- [Population frequencies are square integrable](../patterson-s-f-statistics/mem-lp-freq.md): the allele frequency $p_X=r+\sum_ew(X,e)\,\delta_e$ of each population is square integrable.
- [Symmetry of the f2 statistic](../patterson-s-f-statistics/f2-comm.md): $f_2(i,j)=f_2(j,i)$; and [f2 of a population with itself is zero](../patterson-s-f-statistics/f2-self.md): $f_2(i,i)=0$.
- [f4 changes sign when the first pair is swapped](../patterson-s-f-statistics/f4-swap-left.md), [f4 changes sign when the second pair is swapped](../patterson-s-f-statistics/f4-swap-right.md) and [f4 is symmetric under exchanging the two pairs](../patterson-s-f-statistics/f4-comm-pairs.md): $f_4(A,B;C,D)$ changes sign when $A,B$ or $C,D$ are exchanged and is unchanged when the two pairs are exchanged, which reduces the quartet values to three up to sign.

## Expansion

- Formalize the statement.

## Related topics

- [Star equivalence of trees and of models with private drift](star-equivalence-of-trees-and-of-models-with-private-drift.md)

## Sources

- The statement is derived here.
