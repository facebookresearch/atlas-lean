# Elements of maximal order in a rank-two prime-power group

Let $\ell$ be a prime and $r\ge 1$ an integer. In the additive group $G=(\mathbb{Z}/\ell^r\mathbb{Z})^2$, the number of elements of order exactly $\ell^r$ is

$$
\ell^r(\ell^r-\ell^{r-1})+\ell^{r-1}(\ell^r-\ell^{r-1}).
$$

## Proof sketch

A residue modulo $\ell^r$ has additive order $\ell^r$ exactly when it is not a multiple of $\ell$. There are $\ell^r-\ell^{r-1}$ such residues and $\ell^{r-1}$ multiples of $\ell$. A pair has order $\ell^r$ exactly when at least one coordinate has order $\ell^r$, since both coordinate orders are powers of $\ell$. If the first coordinate has order $\ell^r$, the second is arbitrary; otherwise the second must have order $\ell^r$. Counting these disjoint cases gives the formula.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, *Ramanujan graphs in cryptography*, in *Research Directions in Number Theory* (2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), Section 4, proof of Lemma 4.6 (p. 12, count of elements of order $\ell^r$, with $r$ in place of $m$).
