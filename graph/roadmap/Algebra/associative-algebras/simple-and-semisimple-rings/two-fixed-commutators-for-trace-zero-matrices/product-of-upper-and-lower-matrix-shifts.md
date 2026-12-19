# Product of the upper and lower matrix shifts

**Lemma (Mesyan, Theorem 15 proof, equation (1)).** Let $R$ be an associative ring with identity and $n\ge 1$ an integer. For $1\le i,j\le n$, let $E_{ij}$ be the matrix with $1_R$ at $(i,j)$ and zero elsewhere. In $M_n(R)$, set $X=\sum_{i=1}^{n-1}E_{i+1,i}$ and $Z=\sum_{i=1}^{n-1}E_{i,i+1}$. If $I_n$ is the identity matrix, then

$$
ZX=I_n-E_{nn}.
$$

**Proof.** In the product $E_{i,i+1}E_{j+1,j}$, the middle indices match exactly when $i=j$, in which case the product is $E_{ii}$. Thus $ZX$ is the sum of the first $n-1$ diagonal units, which is $I_n-E_{nn}$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) supplies the coefficient arithmetic and the entry $1_R$ in each matrix unit.

## Sources

- Zachary Mesyan, [*Commutator rings*](https://doi.org/10.1017/S0004972700035711), *Bulletin of the Australian Mathematical Society* **74** (2006), no. 2, 279–288. [arXiv:math/0509148v3](https://arxiv.org/abs/math/0509148v3), §4, Theorem 15 proof, p. 7, equation (1).
