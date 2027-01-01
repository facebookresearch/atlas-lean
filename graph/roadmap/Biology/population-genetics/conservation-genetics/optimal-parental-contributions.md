# Optimal contributions under independent parental sampling

Let $n\ge 1$ candidate parents have fixed gene-dropping kinship matrix $F$
including self-kinships, and estimated breeding values $\hat a\in\mathbb R^n$.
Draw both parents independently with replacement from the same probability
vector $c$, allowing selfing and imposing no separate sex roles. For a real
bound $C$ on expected offspring inbreeding, let

$$\mathcal C=\{c\in\mathbb R^n:c_i\ge 0\text{ for all }i,\ \sum_i c_i=1,\ c^\top F c\le C\}.$$

If $\mathcal C$ is nonempty, some $c^*\in\mathcal C$ maximizes the mean
parental estimated breeding value:

$$(c^*)^\top\hat a\ge c^\top\hat a\qquad\text{for every }c\in\mathcal C.$$

No uniqueness is asserted. If the predicted value for offspring of $i,j$
is $(\hat a_i+\hat a_j)/2$, the mean predicted offspring value under $c$
is also $c^\top\hat a$. Identifying this prediction with the true expected
genetic level requires a calibrated inheritance and prediction model.

The bound concerns expected, not realized, inbreeding. The optimization
does not cover separate parental distributions, assortative or constrained
mating, or integer offspring counts.

## Depends on

- [Expected offspring inbreeding under independent parental sampling](expected-offspring-inbreeding.md)
- [Feasibility of a bound on expected offspring inbreeding](feasible-kinship-bounds.md)
- [Gene-dropping kinship](../../quantitative-genetics/pedigree-kinship-and-inbreeding/gene-drop-kinship.md)
- [Weighted mean kinship](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)
- [Expectation under a finite weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

- [A continuous function attains its maximum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Expectation of the sample mean under a product weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-sample-mean.md)

## Sources

- T. H. E. Meuwissen, "Maximizing the response of selection with a predefined rate of inbreeding", Journal of Animal Science 75 (1997), 934–940, <https://doi.org/10.2527/1997.754934x>, abstract (optimal contributions with constrained coancestry).
