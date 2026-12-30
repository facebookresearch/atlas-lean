# Cyclic subgroups of maximal order in a rank-two prime-power group

Let $\ell$ be a prime and $r\ge 1$ an integer. The additive group $(\mathbb{Z}/\ell^r\mathbb{Z})^2$ has exactly $\ell^r+\ell^{r-1}$ cyclic subgroups of order $\ell^r$.

## Proof depends on

- [Elements of maximal order in a rank-two prime-power group](maximal-order-elements-in-rank-two-prime-power-group.md)

## Proof sketch

Every element of order $\ell^r$ generates exactly one cyclic subgroup of that order. In a cyclic group of order $\ell^r$, the generators are precisely the multiples of a fixed generator by residues not divisible by $\ell$, so there are $\ell^r-\ell^{r-1}$ generators. Dividing the element count by this positive number gives $\ell^r+\ell^{r-1}$.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, *Ramanujan graphs in cryptography*, in *Research Directions in Number Theory* (2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), Section 4, Lemma 4.6 (p. 11) and its cyclic-subgroup count (p. 12, with $r$ in place of $m$).
