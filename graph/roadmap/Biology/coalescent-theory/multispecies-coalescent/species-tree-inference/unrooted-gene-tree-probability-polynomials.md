# Unrooted gene-tree probabilities are polynomials in transformed branch lengths

**Lemma (Allman, Degnan and Rhodes, §3, equations (2)–(3) and the concluding paragraph).** Fix a rooted binary species-tree topology on $n\ge 4$ labeled taxa. Write $x_b>0$ for the length in coalescent units of internal edge $b$, where $1\le b\le n-2$, and set $X_b=e^{-x_b}$. Under the multispecies coalescent with one lineage sampled per taxon, the probability of any fixed unrooted binary gene-tree topology on those taxa is a multivariate polynomial in $X_1,\dots,X_{n-2}$.

**Proof.** Fix a rooted binary gene-tree topology. A coalescent history $h$ specifies the species-tree population in which each coalescence of that gene tree occurs. Let $i(h,b)$ and $j(h,b)$ be the numbers of lineages entering and leaving internal edge $b$, respectively, going backward in time. Let $g_{ij}(t)$ be the probability that, starting with $i$ lineages in one population, exactly $j$ remain after $t>0$ coalescent units. Equation (3) gives the contribution of $h$ as

$$
c(h)\prod_{b=1}^{n-2}g_{i(h,b),j(h,b)}(x_b),
$$

where $c(h)$ depends on the history and the two tree topologies but not on the edge lengths. Tavaré's transition formula, equation (2), is

$$
g_{ij}(t)=\sum_{k=j}^{i}
\frac{(2k-1)(-1)^{k-j}}{j!\,(k-j)!\,(j+k-1)}
\left(\prod_{m=0}^{k-1}\frac{(j+m)(i-m)}{i+m}\right)
e^{-\binom{k}{2}t},\qquad 1\le j\le i.
$$

For each integer index $k$ with $1\le j\le k\le i$, the coefficient of the exponential is independent of $t$ and $\binom{k}{2}$ is a nonnegative integer. At $t=x_b$, each exponential is therefore the monomial $e^{-\binom{k}{2}x_b}=X_b^{\binom{k}{2}}$. The product for each history is a polynomial, and there are only finitely many histories because there are finitely many coalescences and populations. Their sum gives the rooted gene-tree probability. Finally, as described in §1, a fixed unrooted binary gene tree has $2n-3$ rooted binary versions, one for each edge on which the root can be placed. Its probability is the finite sum of those rooted probabilities and hence is also a polynomial.

## Depends on

- [The multispecies coalescent](../gene-tree-prob.md)

## Sources

- E. S. Allman, J. H. Degnan and J. A. Rhodes, *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011), 833–862, §1 (rooted versions of an unrooted gene tree) and §3, equations (2)–(3) and the concluding paragraph. <https://doi.org/10.1007/s00285-010-0355-7>
