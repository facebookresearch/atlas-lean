# Square-zero ideal criterion for power-sum vanishing in characteristic two

**Lemma (Khare–Tikaradze, Lemma 2.3, p. 4, characteristic-two case).** Let $R$ be a finite ring with identity of characteristic two. Suppose $R$ has a two-sided ideal $I$ with $I^2=0$ and $\dim_{\mathbb F_2} I\ge 2$, where $I$ is viewed as a vector space under addition. Then $\sum_{r\in R}r^k=0$ for every integer $k\ge 1$.

**Proof.** Fix a representative $c$ of an additive coset of $I$. In the expansion of $(c+y)^k$ for $y\in I$, each term containing at least two copies of $y$ vanishes because $I$ is a two-sided ideal and $I^2=0$. Thus

$$\sum_{y\in I}(c+y)^k=|I|c^k+\sum_{j=0}^{k-1}c^j\left(\sum_{y\in I}y\right)c^{k-1-j}.$$

The first term is zero because $|I|$ is even. The second is zero because the sum of the elements of an $\mathbb F_2$-vector space of dimension at least two is zero. Summing over the additive cosets gives the claim.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Sum over a finite set](../../sums-and-products-over-finite-sets/sum.md)

## Sources

- Apoorva Khare and Akaki Tikaradze, [*A Carlitz–von Staudt type theorem for finite rings*](https://doi.org/10.1016/j.laa.2018.05.035), *Linear Algebra and its Applications* **568** (2019), 106–126. [4 June 2018 author manuscript](https://math.iisc.ac.in/~khare/papers/waring.pdf), §2, Lemma 2.3 and its proof, p. 4.
