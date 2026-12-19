# The first commutator from the finite shift sum

**Lemma (Mesyan, Theorem 15 proof, calculation after equation (2)).** Let $R$ be an associative ring with identity and $n\ge 1$ an integer. In $M_n(R)$ write $E_{ij}$ for the matrix with $1_R$ at $(i,j)$ and zero elsewhere, and put $X=\sum_{i=1}^{n-1}E_{i+1,i}$, $Z=\sum_{i=1}^{n-1}E_{i,i+1}$, and $Y=E_{nn}$. For any $A\in M_n(R)$, define

$$
C=\sum_{\ell=0}^{n-1}X^\ell A Z^\ell.
$$

With $[B,D]=BD-DB$ for matrices $B,D\in M_n(R)$, one has $[CZ,X]=A-CY$.

**Proof.** Multiplying the sum for $C$ by $X$ on the left and $Z$ on the right advances each exponent by one. The term with exponent $n$ vanishes because $X^n=0$, leaving $C-XCZ=A$. Now $ZX=I_n-Y$, where $I_n$ is the identity matrix, so $CZX-XCZ=C-CY-XCZ=A-CY$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) supplies the associative multiplication and subtraction used in the commutator.

## Proof depends on

- [Product of the upper and lower matrix shifts](product-of-upper-and-lower-matrix-shifts.md) evaluates $ZX$ in the first term of the commutator.

## Sources

- Zachary Mesyan, [*Commutator rings*](https://doi.org/10.1017/S0004972700035711), *Bulletin of the Australian Mathematical Society* **74** (2006), no. 2, 279–288. [arXiv:math/0509148v3](https://arxiv.org/abs/math/0509148v3), §2, p. 2, commutator convention; §4, Theorem 15 proof, p. 7, definition of $C$ and the calculation of $[CZ,X]$ following equation (2).
