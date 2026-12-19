# Finite Pólya urn sampling error

**Lemma (Schweinsberg and Durrett, Lemma 7.11).** Fix integers $n\ge 1$ and $1\le a\le n$. Let $l\ge k\ge 2$ be integers with $l\ge n$. Start an urn with one red ball and $k-1$ black balls and add $l-k$ balls, one at a time, choosing red with probability equal to the current red fraction and black otherwise. From the resulting $l$ balls, take a uniformly random ordered sample of $n$ distinct balls. Let $p_{k,l,a,n}$ be the probability that its first $a$ balls are red and its remaining $n-a$ balls are black. Set $q_{k,a,n}=(k-1)a!(n-a+k-2)!/(n+k-1)!$. There is a constant $C>0$, depending only on $a$ and $n$, such that

$$\left|p_{k,l,a,n}-q_{k,a,n}\right|\le \frac{C}{kl}.$$

## Proof depends on

- [Probability of a prescribed Pólya urn draw pattern](polya-urn-draw-pattern-probability.md)

## Sources

- J. Schweinsberg and R. Durrett, Random partitions approximating the coalescence of lineages during a selective sweep, Ann. Appl. Probab. 15 (2005), 1591–1651, §7.3, p. 1638 (definition of $q_{k,a,n}$), and §7.4, Lemma 7.11 and its proof, pp. 1640–1642. <https://doi.org/10.1214/105051605000000430>
