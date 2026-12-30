# Allele-count moment identities under inbreeding

Let $p,F$ be real numbers and put $q=1-p$. For the scores $0,1,2$, respectively, set

$$
w_0=q^2+Fpq,\qquad w_1=2pq(1-F),\qquad w_2=p^2+Fpq.
$$

The normalization, first moment and second moment about $2p$ satisfy the polynomial identities

$$
w_0+w_1+w_2=1,\qquad w_1+2w_2=2p,
$$

$$
(0-2p)^2w_0+(1-2p)^2w_1+(2-2p)^2w_2=2pq(1+F).
$$

## Depends on

- [Additive genotype score](score.md), for the scores assigned to the three classes
- `Real` and its commutative ring operations in Mathlib

## Related topics

- [Genotype frequencies of an inbred individual](../../../population-genetics/inbreeding-and-regular-systems-of-mating/genotype-frequencies-under-inbreeding.md), for the biallelic weights in the probability model $0\le p,F\le1$

## Sources

- The three identities are derived here. A standalone Lean check of them (Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) is in the commit that introduces this page; it is not part of the repository build.
