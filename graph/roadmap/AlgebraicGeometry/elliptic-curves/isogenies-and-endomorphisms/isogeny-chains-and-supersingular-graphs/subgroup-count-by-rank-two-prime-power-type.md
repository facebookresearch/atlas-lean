# Counting subgroups of a given type in a rank-two prime-power group

Let $\ell$ be a prime, let $m\ge 1$ be an integer, and let $i,j$ be integers with $0\le i\le j\le m$. In the additive group $G=(\mathbb{Z}/\ell^m\mathbb{Z})^2$, the number of subgroups isomorphic to $(\mathbb{Z}/\ell^i\mathbb{Z})\oplus(\mathbb{Z}/\ell^j\mathbb{Z})$ is

$$
\begin{cases}
1 & \text{if } i=j,\\
\ell^{j-i}+\ell^{j-i-1} & \text{if } i<j.
\end{cases}
$$

A factor with exponent zero denotes the trivial group.

## Proof depends on

- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)
- [Cyclic subgroups of maximal order in a rank-two prime-power group](cyclic-subgroup-count-in-rank-two-prime-power-group.md)

## Proof sketch

For an integer $a$ with $0\le a\le m$, write $G[\ell^a]$ for the subgroup killed by $\ell^a$. A subgroup $H$ of the stated type lies in $G[\ell^j]$, and its elements killed by $\ell^i$ number $\ell^{2i}$, the full size of $G[\ell^i]$. Thus $H$ contains $G[\ell^i]$. If $i=j$, this forces $H=G[\ell^i]$.

If $i<j$, multiplication by $\ell^i$ maps $G[\ell^j]$ onto $G[\ell^{j-i}]$ with kernel $G[\ell^i]$, as is seen in each coordinate. It sends $H$ to a cyclic subgroup of order $\ell^{j-i}$. Conversely, the inverse image of such a cyclic subgroup under this map has order $\ell^{i+j}$. It contains a lift of a generator of order $\ell^{j-i}$, and that lift has order $\ell^j$. The inverse image has at most two nontrivial cyclic factors, since its subgroup killed by $\ell$ lies in $G[\ell]$, which has order $\ell^2$. Its order and exponent therefore give precisely the indicated type. The resulting bijection reduces the count to the maximal-order cyclic subgroups of $G[\ell^{j-i}]\cong(\mathbb{Z}/\ell^{j-i}\mathbb{Z})^2$.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, *Ramanujan graphs in cryptography*, in *Research Directions in Number Theory* (2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), Section 4, opening of the proof of Lemma 4.6 (p. 11, the count for each pair $i,j$).
