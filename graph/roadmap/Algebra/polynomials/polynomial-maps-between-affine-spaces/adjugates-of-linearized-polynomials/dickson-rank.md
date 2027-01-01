# The Dickson matrix has the rank of the linearized map

**Lemma (Wu–Liu, Proposition 4.3, rank assertion).** Let $q$ be a prime power, let $n\ge 1$, and put $E=\mathbb F_{q^n}$. Let $L(x)=\sum_{i=0}^{n-1}a_i x^{q^i}$ with $a_i\in E$, viewed as an $\mathbb F_q$-linear map on $E$. If $D_L$ is its Dickson matrix, with $(i,j)$ entry $a_{(j-i)\bmod n}^{q^i}$ for $0\le i,j<n$, then

$$\operatorname{rank}_{E}D_L=\dim_{\mathbb F_q}(\operatorname{im}L).$$

## Proof

Choose an $\mathbb F_q$-basis of $E$ and write $M_L$ for the matrix of $L$ in that basis. Over $\mathbb F_q$, invertible row and column transformations reduce $M_L$ to a diagonal matrix with one $1$ for each dimension of $\operatorname{im}L$ and zeros elsewhere. The transformations remain invertible over $E$, and the diagonal matrix has the same rank there. Since $D_L$ is similar to $M_L$ over $E$, it has that rank as well.

## Depends on

- [The Dickson matrix is similar to the matrix in a field basis](dickson-basis-similarity.md), for the comparison over $E$.
- [Range of a linear map as a subspace of its target](../../../modules/range-linear-map.md), for the image whose dimension is taken over $\mathbb F_q$.

## Sources

- Baofeng Wu and Zhuojun Liu, [*Linearized polynomials over finite fields revisited*](https://doi.org/10.1016/j.ffa.2013.03.003), *Finite Fields and Their Applications* **22** (2013), 79–100. [arXiv:1211.5475v1](https://arxiv.org/pdf/1211.5475v1), §4, Proposition 4.3 and equation (10), pp. 11–12.
