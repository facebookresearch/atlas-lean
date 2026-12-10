# Assortativity coefficient of a typed network

This page is about one number that measures how often the edges of a directed network join nodes of the same type. The nodes carry types such as vaccinated or unvaccinated. The page asks which values this number takes in the extreme cases.

Let $G$ be a finite directed network whose nodes carry a type from a finite set (for example vaccinated or unvaccinated, or positive or negative vaccine sentiment). Let $e_{ij}$ be the fraction of edges that go from a node of type $i$ to a node of type $j$, so $\sum_{i,j} e_{ij} = 1$. Let $a_i = \sum_j e_{ij}$ and $b_j = \sum_i e_{ij}$ be the type distributions at edge tails and heads. If $\sum_i a_i b_i < 1$, the assortativity coefficient of $G$ is

$$
r = \frac{\sum_i e_{ii} - \sum_i a_i b_i}{1 - \sum_i a_i b_i}.
$$

**Proposition.** If $\sum_i a_i b_i < 1$, the assortativity coefficient $r$ satisfies $r \le 1$, with $r = 1$ exactly when every edge joins nodes of the same type, and $r = 0$ whenever $e_{ij} = a_i b_j$ for all $i, j$ (types mixed at random given the marginals).

## Expansion

The numerator compares the observed fraction of within-type edges with its value $\sum_i a_i b_i$ under random mixing, and the denominator is the largest value the numerator can take, reached when $\sum_i e_{ii} = 1$; this gives $r \le 1$. The lower bound is $r \ge -\sum_i a_i b_i / (1 - \sum_i a_i b_i)$, which equals $-1$ only for symmetric marginals, so $r = -1$ is not always attainable.

## Sources

- Salathé M, Khandelwal S. Assessing vaccination sentiments with online social media: implications for infectious disease dynamics and control. *PLoS Computational Biology* 7:e1002199 (2011), Results (assortativity of opinions). DOI <https://doi.org/10.1371/journal.pcbi.1002199>. PMCID PMC3192813.
- Newman MEJ. Mixing patterns in networks. *Physical Review E* 67:026126 (2003), Section II (assortative mixing by discrete characteristics). DOI <https://doi.org/10.1103/PhysRevE.67.026126>.
