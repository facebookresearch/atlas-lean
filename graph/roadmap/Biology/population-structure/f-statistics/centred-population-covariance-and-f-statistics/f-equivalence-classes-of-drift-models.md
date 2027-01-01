# Which drift models have the f-statistics of a star tree

Work with the real-valued, square-integrable [drift models](../patterson-s-f-statistics/drift-model.md)
on the same labelled set of $n\ge2$ populations. Their underlying measure spaces may differ.
Call two models f-equivalent when their [f2 matrices](../patterson-s-f-statistics/f2.md)
agree at every pair. This is exact equality, not equality of statistical goodness of fit.
By the [centred-covariance criterion](f2-eq-iff-centred-cov-eq.md), it is equivalent to equality
of their [centred leaf second moments](centred-cov.md), and then all f3 and f4 agree as well.
Centering is across populations at each outcome, not subtraction of each population's
expectation. With $J=I-\mathbf1\mathbf1^{\mathsf T}/n$, lineage-weight matrix $W$ and drift
lengths $\ell$, these centred moments are $K=JW\operatorname{diag}(\ell)W^{\mathsf T}J$;
the common root function cancels under $J$.

Write $D_{ij}=f_2(i,j)$. The model is f-equivalent to a star tree with nonnegative pendant
lengths if and only if there is a vector $s\ge0$ such that

$$D_{ij}=s_i+s_j\qquad(i\ne j).$$

When $n\ge3$ and such a vector exists, it is unique, and for any distinct $i,j,k$,

$$s_i=f_3(i;j,k)=\frac{D_{ij}+D_{ik}-D_{jk}}2.$$

For exactly three populations the three pair equations always have this unique real
solution. Consequently a three-population drift model is star-equivalent if and only if
its three f3 statistics with distinct arguments are nonnegative. For more populations,
nonnegativity alone is not sufficient: the pair equations must also be consistent, which
means that [all f4 with distinct arguments vanish](star-equivalence-by-f3-and-f4-statistics.md).
For $n=2$, only $s_1+s_2=D_{12}$ is determined; the nonnegative solutions are
$(a,D_{12}-a)$ with $0\le a\le D_{12}$.

## Depends on

- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)

## Proof depends on

- [f-statistics determine exactly the centred leaf covariance](f2-eq-iff-centred-cov-eq.md)
- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md)
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md)

## Expansion

The statement has two parts, and a good expansion gives a page to each:

- the realization: for every vector $s\ge0$ there is a star model with the pendant lengths $s_i$, with
  independent random signs as increments. It is a model with real-valued, square-integrable frequencies;
  no converse with frequencies in $[0,1]$ is asserted;
- the uniqueness of $s$ for $n\ge3$ and its formula, and the solvability of the three pair equations for
  $n=3$.

For more than three populations, and for trees and admixture graphs, see the two pages under
Related topics.

## Related topics

- [A drift model is star-equivalent exactly if its f4 vanish and its f3 are nonnegative](star-equivalence-by-f3-and-f4-statistics.md)
- [Star equivalence of trees and of models with private drift](star-equivalence-of-trees-and-of-models-with-private-drift.md)
- [Star tree and admixture model have equal f2](f2-star-eq-f2-admix.md), the existing three-population pair.

## Sources

- R. Maier, P. Flegontov, O. Flegontova, U. Işıldak, P. Changmai and D. Reich,
  "On the limits of fitting complex models of population history to f-statistics",
  eLife 12 (2023), e85492, <https://doi.org/10.7554/eLife.85492>, Introduction, p. 2,
  for the problem of alternative graphs fitting data within statistical resolution.
  The exact algebraic characterization above is derived here;
  it is not attributed to that empirical fitting statement.
