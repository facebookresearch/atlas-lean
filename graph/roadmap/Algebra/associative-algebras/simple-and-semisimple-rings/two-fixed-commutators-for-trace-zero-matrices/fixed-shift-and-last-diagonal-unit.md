# Representing trace-zero matrices using a fixed shift and a matrix unit

Let $R$ be an associative ring with identity; its multiplication need not be commutative. Fix an integer $n\ge1$. In the matrix ring $M_n(R)$, let $E_{ij}$ have entry $1_R$ at $(i,j)$ and zero elsewhere. Set

$$
X=\sum_{i=1}^{n-1}E_{i+1,i},\qquad Y=E_{nn}.
$$

Thus $X$ is the shift with ones immediately below the diagonal. Write $[B,C]=BC-CB$ for the additive commutator. If $A=(a_{ij})\in M_n(R)$ satisfies $\operatorname{tr}(A)=\sum_{i=1}^n a_{ii}=0$ in $R$, then there exist $U,V\in M_n(R)$ such that

$$
A=[X,U]+[Y,V].
$$

Only $U$ and $V$ depend on $A$: the same $X,Y$ work for every matrix satisfying the trace condition. For $n=1$ the shift is the empty sum, $Y$ is the identity and the trace condition forces $A=0$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) specifies the coefficient arithmetic, including subtraction for the additive commutator (`Ring.lie_def`).
- In the matrix unit $E_{ij}$ (`Matrix.single i j 1`), the row index comes first; the product rule $(BC)_{ij}=\sum_k B_{ik}C_{kj}$ (`Matrix.mul_apply`) retains the order of the coefficients.
- The trace here is the diagonal sum (`Matrix.trace`), with values in the additive group of $R$ itself, not in its quotient by additive commutators.

## Proof depends on

- For the opposite shift $Z=\sum_{i=1}^{n-1}E_{i,i+1}$, multiplication of the matrix units gives $ZX=I_n-Y$ (v3, p. 7, (1)).
- With $C=\sum_{\ell=0}^{n-1}X^\ell A Z^\ell$, subtracting $XCZ$ leaves $A$ since $X^n=0$, and hence $[CZ,X]=A-CY$ (v3, p. 7).
- The bottom-right entries in this sum are the successive diagonal entries of $A$ in reverse order, so $YCY=0$ and $[CY,Y]=CY$; the proof's order $A=[CZ,X]+[CY,Y]$ becomes the stated order by taking $U=-CZ$ and $V=-CY$ (v3, p. 7, (2) and the end of the proof).
- [Product of the upper and lower matrix shifts](product-of-upper-and-lower-matrix-shifts.md)
- [Last diagonal entry of a shifted matrix](last-diagonal-entry-of-a-shifted-matrix.md)
- [The first commutator from the finite shift sum](first-commutator-from-the-finite-shift-sum.md)
- [The last-column correction commutator](last-column-correction-commutator.md)

## Related results

- [Values of a multilinear polynomial on two-by-two matrices](https://github.com/facebookresearch/atlas-lean/blob/46b579f89cfe57989c81e8a649757b587609320a/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/multilinear-images-on-two-by-two-matrices/images-over-a-field.md) ([#48793](https://github.com/facebookresearch/atlas-lean/pull/48793)) studies polynomial images over a field in size two.
- [A trace-zero matrix as a commutator of two matrices in a prescribed hyperplane](https://github.com/facebookresearch/atlas-lean/blob/2e14ecdd249a331598483e421d9e253229765c3e/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/commutators-from-a-matrix-hyperplane/trace-zero-commutator.md) constrains both entries of a single commutator over a field.
- [Trace-zero commutators with prescribed centralizer dimensions after reduction](https://github.com/facebookresearch/atlas-lean/blob/48b5f4e7b8e6479eb7475e6da3330274d8bc6823/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/trace-zero-commutators-over-a-pid/regular-reductions.md) treats a single commutator over a principal ideal domain.

## Sources

- Zachary Mesyan, [*Commutator rings*](https://doi.org/10.1017/S0004972700035711), *Bulletin of the Australian Mathematical Society* **74** (2006), no. 2, 279–288. Locators for [arXiv:math/0509148v3](https://arxiv.org/abs/math/0509148v3): ring and commutator conventions, §2, p. 2; Theorem 15 and proof, p. 7. Mesyan recalls M. Rosset's earlier result for commutative coefficient rings in the introduction (p. 2).
