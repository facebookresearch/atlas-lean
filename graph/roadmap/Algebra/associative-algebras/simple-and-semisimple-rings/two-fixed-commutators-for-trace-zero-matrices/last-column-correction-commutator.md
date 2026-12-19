# The last-column correction commutator

**Lemma (Mesyan, end of the proof of Theorem 15).** Let $R$ be an associative ring with identity, $n\ge 1$ an integer, and $A=(a_{ij})\in M_n(R)$ with $\sum_{i=1}^n a_{ii}=0$ in $R$. Write $E_{ij}$ for the matrix with $1_R$ at $(i,j)$ and zero elsewhere, and set $X=\sum_{i=1}^{n-1}E_{i+1,i}$, $Z=\sum_{i=1}^{n-1}E_{i,i+1}$, and $Y=E_{nn}$. For $C=\sum_{\ell=0}^{n-1}X^\ell A Z^\ell$ and $[B,D]=BD-DB$, one has

$$
[CY,Y]=CY.
$$

**Proof.** The only entry of $YCY$ that can be nonzero is its $(n,n)$ entry. By the last-diagonal-entry lemma, $YX^\ell A Z^\ell Y=a_{n-\ell,n-\ell}Y$ for each $0\le\ell<n$. Summing these contributions gives $\sum_{\ell=0}^{n-1}a_{n-\ell,n-\ell}$ as the $(n,n)$ entry of $YCY$. This is the diagonal sum of $A$ in reverse order, so it is zero. Thus the only entries of $CY$ that can be nonzero are in its last column above the diagonal. For every $1\le i<n$, $E_{in}Y-YE_{in}=E_{in}$. The same identity holds with an arbitrary coefficient in place of the $1_R$ at $(i,n)$, since multiplication by $Y$ only selects a column or row. Adding these identities for the entries of $CY$ gives $[CY,Y]=CY$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) supplies subtraction and the commutative addition used to reverse the diagonal sum.

## Proof depends on

- [Last diagonal entry of a shifted matrix](last-diagonal-entry-of-a-shifted-matrix.md) identifies the contribution of each summand of $C$ to the bottom-right entry.

## Sources

- Zachary Mesyan, [*Commutator rings*](https://doi.org/10.1017/S0004972700035711), *Bulletin of the Australian Mathematical Society* **74** (2006), no. 2, 279–288. [arXiv:math/0509148v3](https://arxiv.org/abs/math/0509148v3), §2, p. 2, commutator convention; §4, Theorem 15 proof, p. 7, equation (2) and the final calculation with $CE_{nn}$.
