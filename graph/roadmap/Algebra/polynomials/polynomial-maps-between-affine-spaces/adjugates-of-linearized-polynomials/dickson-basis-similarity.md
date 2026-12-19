# The Dickson matrix is similar to the matrix in a field basis

**Lemma (Wu–Liu, Lemma 4.2).** Let $q$ be a prime power, let $n\ge 1$, and put $E=\mathbb F_{q^n}$. For the map $L(x)=\sum_{i=0}^{n-1}a_i x^{q^i}$ on $E$, with $a_i\in E$, let $D_L$ be the matrix whose $(i,j)$ entry is $a_{(j-i)\bmod n}^{q^i}$. Fix an $\mathbb F_q$-basis $(\beta_0,\ldots,\beta_{n-1})$ of $E$, and let $M_L$ be the matrix of $L$ in that basis. Then $B=(\beta_j^{q^i})_{0\le i,j<n}$ is invertible over $E$, and, viewing $M_L$ over $E$,

$$M_L=B^{-1}D_LB.$$

## Proof

Let $(\beta_i^*)_{0\le i<n}$ be the basis dual to $(\beta_i)$ for the field trace pairing $(u,v)\mapsto\operatorname{Tr}_{E/\mathbb F_q}(uv)$. The matrix with $(i,j)$ entry $(\beta_i^*)^{q^j}$ is a left inverse of $B$: the $(i,k)$ entry of their product is the trace of $\beta_i^*\beta_k$, which is $1$ for $i=k$ and $0$ otherwise. Thus $B$ is invertible. The $(i,j)$ entry of $D_LB$ is $L(\beta_j)^{q^i}$ by the Dickson entry formula. Raising the basis expansion of $L(\beta_j)$ to the $q^i$-th power gives the same entry in $BM_L$, since the coordinates of $L(\beta_j)$ lie in $\mathbb F_q$.

## Depends on

- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §4 for Frobenius.
- [Linear map](../../../modules/linear-map.md), for the underlying $\mathbb F_q$-linear map.

## Sources

- Baofeng Wu and Zhuojun Liu, [*Linearized polynomials over finite fields revisited*](https://doi.org/10.1016/j.ffa.2013.03.003), *Finite Fields and Their Applications* **22** (2013), 79–100. [arXiv:1211.5475v1](https://arxiv.org/pdf/1211.5475v1), p. 4 for the trace-dual basis and §4, Lemma 4.2 and equation (9), pp. 10–11, for the similarity and its proof.
