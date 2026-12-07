# A pooled proportion for two groups

For two groups of positive sizes $n_1,n_2$ with observed proportions $p_1,p_2$ of the same feature, the pooled proportion is the size-weighted proportion

$$
 \widehat p=\frac{n_1p_1+n_2p_2}{n_1+n_2}.
$$

This is the pooled estimate in Penn State STAT 200 §9.1.2.1. Only the descriptive formula is used here, not the normal approximation or a test of equal population proportions.

## Expansion

**Derived exercise: what changes when one cell contributes more counts?** Fix a nonempty finite specimen group $G$ in one count layer and a feature $j$. Let $t_i=\sum_k C_{ik}>0$, $p_i=C_{ij}/t_i$ and $T=\sum_{i\in G}t_i$. Form the [specimen counts](specimen-counts.md) before dividing. The following finite-group identity is the exercise to derive, not the statement of the two-group source:

$$
 \frac{\sum_{i\in G}C_{ij}}{T}=\sum_{i\in G}\frac{t_i}{T}p_i.
$$

Cancel $t_i$ on the right. Its [weights](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md) sum to one. Choosing a counted item uniformly weights cells this way; choosing a cell uniformly does not. With rows $(9,1),(1,1)$, the mean of the two cell fractions is $(9/10+1/2)/2=7/10$, whereas pooling gives $(9+1)/(10+2)=5/6$. Replace the second row with $(0,0)$: the pooled fraction still exists, but the second cell fraction is undefined. Dropping that row changes the population of cells.

Statement prerequisites:

- [Weighted mean](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

Proof prerequisites:

None (pooled-estimate definition).

## Sources

- Penn State, [STAT 200 §9.1.2.1, “Pooled Estimate of p”](https://online.stat.psu.edu/stat200/lesson/9/9.1/9.1.2/9.1.2.1), displays the two-group formula above.
- For the exercise, NIST, [*Dataplot Reference Manual*, “Weighted Mean” (1997), equations 2-19 and 2-20](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf), gives the arithmetic and weighted means. The two interpretations of sampling follow by conditioning on cell membership as in [STAT 414 §6.2, “A Generalization”](https://online.stat.psu.edu/stat414/lesson/6/6.2).
