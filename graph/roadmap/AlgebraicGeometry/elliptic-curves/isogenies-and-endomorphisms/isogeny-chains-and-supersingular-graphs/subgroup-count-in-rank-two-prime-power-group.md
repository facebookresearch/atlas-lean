# Subgroups of order equal to the exponent in a rank-two prime-power group

Let $\ell$ be a prime and $m\ge 1$ an integer. The number of subgroups of order exactly $\ell^m$ in the additive group $(\mathbb{Z}/\ell^m\mathbb{Z})^2$ is

$$
\sum_{t=0}^{m}\ell^t=\frac{\ell^{m+1}-1}{\ell-1}.
$$

## Proof depends on

- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)
- [Counting subgroups of a given type in a rank-two prime-power group](subgroup-count-by-rank-two-prime-power-type.md)

## Proof sketch

A subgroup has at most two nontrivial cyclic factors: each such factor contributes a subgroup of order $\ell$ killed by $\ell$, and the ambient subgroup killed by $\ell$ has order $\ell^2$. Thus a subgroup of order $\ell^m$ has a unique invariant-factor type $(\mathbb{Z}/\ell^i\mathbb{Z})\oplus(\mathbb{Z}/\ell^j\mathbb{Z})$ with $0\le i\le j$ and $i+j=m$, allowing trivial factors. For each $i<j$, the count contributes the two powers with exponents $m-2i$ and $m-2i-1$. These consecutive pairs cover the exponents from $m$ down to $0$ when $m$ is odd and down to $1$ when $m$ is even. In the even case the unique subgroup of type $i=j$ supplies the remaining term $\ell^0$.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, *Ramanujan graphs in cryptography*, in *Research Directions in Number Theory* (2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), Section 4, Lemma 4.6 and the sum over invariant-factor types in its proof (pp. 11–12).
