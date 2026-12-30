# Expected offspring inbreeding under independent parental sampling

Let $n\ge 1$ candidate parents have fixed gene-dropping kinships $F_{ij}$,
including the self-kinships $F_{ii}$. Here $F$ is the kinship matrix, not
the additive relationship matrix $2F$.

Draw the two parents $I,J$ independently with replacement from the same
contribution vector $c\in\mathbb R^n$, with $c_i\ge 0$ and $\sum_i c_i=1$.
The ordered pair $(i,j)$ has probability $c_i c_j$. This allows selfing
and imposes no separate sex roles.

Let $F_{\rm offspring}$ be the gene-dropping inbreeding coefficient of an
offspring of the sampled parents. Its value for parents $i,j$ is $F_{ij}$,
and its expectation over the parental draws is the weighted mean kinship

$$\mathbb E[F_{\rm offspring}]=\sum_{i,j}c_i c_j F_{ij}=c^\top F c.$$

## Depends on

- [Gene-dropping kinship](../../quantitative-genetics/pedigree-kinship-and-inbreeding/gene-drop-kinship.md)
- [Inbreeding coefficient under gene dropping](../../quantitative-genetics/pedigree-kinship-and-inbreeding/inbreeding.md)
- [Expectation under a finite weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Weighted mean kinship](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)

## Proof depends on

- [Inbreeding is the kinship of the parents](../../quantitative-genetics/pedigree-kinship-and-inbreeding/inbreeding-of-parents-eq-some.md)
- [Weighted mean kinship as a sum over ordered pairs](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship-eq-sum.md)

## Sources

- [Background on optimal contributions with constrained coancestry](optimal-parental-contributions.md#sources).
