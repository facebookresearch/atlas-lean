# Subgroups of order ℓ^m of (ℤ/ℓ^m ℤ)²

For a prime $\ell$ and $m \ge 1$, the group $\mathbb{Z}/\ell^m\mathbb{Z} \times \mathbb{Z}/\ell^m\mathbb{Z}$ has $1 + \ell + \cdots + \ell^m$ subgroups of order $\ell^m$, of which $\ell^m + \ell^{m-1}$ are cyclic.

Let $\ell$ be a prime and $m \ge 1$ an integer. Then

$$
\#\{H \le \mathbb{Z}/\ell^m\mathbb{Z} \times \mathbb{Z}/\ell^m\mathbb{Z} : \#H = \ell^m\} = \frac{\ell^{m+1}-1}{\ell-1}, \qquad \#\{H \le \mathbb{Z}/\ell^m\mathbb{Z} \times \mathbb{Z}/\ell^m\mathbb{Z} : H \cong \mathbb{Z}/\ell^m\mathbb{Z}\} = \ell^m + \ell^{m-1}.
$$

For $m = 1$ both counts are $\ell + 1$. The first count is $\sigma_1(\ell^m)$, the degree of the Hecke operator $T_{\ell^m}$.

## Proof sketch

Every subgroup of $\mathbb{Z}/\ell^m\mathbb{Z} \times \mathbb{Z}/\ell^m\mathbb{Z}$ is isomorphic to $\mathbb{Z}/\ell^i\mathbb{Z} \times \mathbb{Z}/\ell^j\mathbb{Z}$ with $0 \le i \le j \le m$, and has order $\ell^m$ when $i + j = m$. There is one such subgroup when $i = j$ and $\ell^{j-i} + \ell^{j-i-1}$ otherwise; summing over $i$ gives $1 + \ell + \cdots + \ell^m$. A cyclic subgroup of order $\ell^m$ contains $\ell^m - \ell^{m-1}$ generators, and the group has $\ell^m(\ell^m - \ell^{m-1}) + \ell^{m-1}(\ell^m - \ell^{m-1})$ elements of order $\ell^m$ (an element $(a, b)$ has order $\ell^m$ exactly when $a$ or $b$ does), giving $\ell^m + \ell^{m-1}$ cyclic subgroups.

## Proof depends on

- [Invariant factor decomposition of finite abelian groups](../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)
- [Counting cyclic subgroups by their generators](../../../GroupTheory/orders-and-spectra/counts-of-elements-of-each-order/nat-card-is-add-cyclic-mul-totient.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Lemma 4.6 with its proof, and Remark 4.7 (the Hecke degree). The proof of Lemma 4.6 defines its parity correction through "$k$ odd" where $m$ is meant; the statement is unaffected.
