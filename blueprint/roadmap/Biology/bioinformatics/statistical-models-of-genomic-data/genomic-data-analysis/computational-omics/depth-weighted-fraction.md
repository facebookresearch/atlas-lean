# A pooled feature fraction weights cells by depth

Drawing a cell uniformly and drawing a counted item uniformly from its specimen generally give different feature fractions. The second draw weights each cell by how many items it contributed.

In one nonempty specimen group $G$, fix a feature $j$ in a finite count layer. For each cell let $t_i=\sum_k C_{ik}>0$, $p_i=C_{ij}/t_i$ and $T=\sum_{i\in G}t_i$. Using real or rational division, the fraction of pooled counts in column $j$ is

$$
 \frac{\sum_{i\in G} C_{ij}}{T}=\sum_{i\in G}\frac{t_i}{T}p_i.
$$

## Idea and exercise

Cancel $t_i$ in each summand. The weights sum to one because $T>0$. Equal depths suffice for equality with the unweighted mean, but are not necessary: identical cell fractions also suffice. For rows $(9,1)$ and $(1,1)$ the cell mean is $(9/10+1/2)/2=7/10$; the pooled fraction is $(9+1)/(10+2)=5/6$. Replace the second row with $(0,0)$: the pooled fraction still exists but the ordinary cell mean now asks for $0/0$. Discarding that row is a change of population, not a convention-free fix.

## Depends on

- [Pooling counts within a specimen](specimen-counts.md)
- [Weighted mean](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [Pooling counts within a specimen](specimen-counts.md)
- [Weighted mean](../../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Sources

Penn State, [STAT 414 §6.2, A Generalization](https://online.stat.psu.edu/stat414/lesson/6/6.2), gives total probability for a finite partition with positive masses. Apply it to a uniformly sampled counted item: the partition event is its cell (mass $t_i/T$), and its conditional probability of feature $j$ is $p_i$. NIST, [*Dataplot Reference Manual*, “Weighted Mean” (1997), equations 2-19 and 2-20](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf), gives the arithmetic and frequency-weighted means. Holmes and Huber, [§8.4.2, Normalization](https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-normalization), Fig. 8.1, illustrate how a choice of size factors changes the apparent pattern of differences.
