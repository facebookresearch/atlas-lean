# Probability of a prescribed Pólya urn draw pattern

**Lemma (Schweinsberg and Durrett, Lemma 7.10).** Let $k\ge 2$ and $n\ge 1$ be integers. Start with one red ball and $k-1$ black balls. Add exactly $n$ balls one at a time, choosing red with probability equal to the current red fraction and black otherwise. For a set $S\subseteq\{1,\ldots,n\}$ of size $a$, the probability that the $i$-th added ball is red for every $i\in S$ and black for every $i\in\{1,\ldots,n\}\setminus S$ is

$$q_{k,a,n}=\frac{(k-1)a!(n-a+k-2)!}{(n+k-1)!}.$$

## Sources

- J. Schweinsberg and R. Durrett, Random partitions approximating the coalescence of lineages during a selective sweep, Ann. Appl. Probab. 15 (2005), 1591–1651, §7.3, p. 1638 (definition of $q_{k,a,n}$), and §7.4, Lemma 7.10, p. 1640. <https://doi.org/10.1214/105051605000000430>
