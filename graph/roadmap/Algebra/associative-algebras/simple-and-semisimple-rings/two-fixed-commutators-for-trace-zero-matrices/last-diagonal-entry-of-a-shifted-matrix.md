# Last diagonal entry of a shifted matrix

**Lemma (Mesyan, Theorem 15 proof, equation (2)).** Let $R$ be an associative ring with identity, $n\ge 1$ an integer, and $A=(a_{ij})\in M_n(R)$. Write $E_{ij}$ for the matrix with $1_R$ at $(i,j)$ and zero elsewhere. Set $X=\sum_{i=1}^{n-1}E_{i+1,i}$, $Z=\sum_{i=1}^{n-1}E_{i,i+1}$, and $Y=E_{nn}$. For each integer $0\le\ell<n$,

$$
YX^\ell A Z^\ell Y=a_{n-\ell,n-\ell}Y.
$$

Here $aY$ denotes the matrix with entry $a\in R$ at $(n,n)$ and zero elsewhere.

**Proof.** The powers $X^\ell$ and $Z^\ell$ are the sums of the units $E_{i+\ell,i}$ and $E_{i,i+\ell}$, respectively, for $1\le i\le n-\ell$. Multiplying by $Y$ on the left of the first sum and on the right of the second selects $E_{n,n-\ell}$ and $E_{n-\ell,n}$, respectively. The product of those units with $A$ between them places $a_{n-\ell,n-\ell}$ in position $(n,n)$ and zeros everywhere else.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) supplies the coefficient arithmetic and the entry $1_R$ in each matrix unit.

## Sources

- Zachary Mesyan, [*Commutator rings*](https://doi.org/10.1017/S0004972700035711), *Bulletin of the Australian Mathematical Society* **74** (2006), no. 2, 279–288. [arXiv:math/0509148v3](https://arxiv.org/abs/math/0509148v3), §4, Theorem 15 proof, p. 7, equation (2) and the calculation preceding it.
