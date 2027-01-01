# A trace-zero matrix as a commutator of two matrices in a prescribed hyperplane

Let $K$ be a field with $|K|>3$, and let $n\ge 3$ be an integer. Write $M_n(K)$ for the algebra of $n\times n$ matrices with entries in $K$. Fix a linear hyperplane $H\subset M_n(K)$: it is a $K$-linear subspace with $\dim_K(M_n(K)/H)=1$.

**Theorem (de Seguins Pazzis).** For each $C\in M_n(K)$ with $\operatorname{tr}(C)=0$, there exist $A,B\in H$ such that

$$
C=AB-BA.
$$

This is one commutator, not a sum of commutators. The condition of belonging to $H$ is on both inputs $A,B$, not on their value $C$.

## Depends on

- [Field](../../../rings-and-fields/field.md) specifies the coefficient arithmetic; the size condition counts elements of $K$, not its characteristic.
- [Submodule](../../../modules/submodule.md) gives the $K$-linear subspace $H$ of $M_n(K)$, and [Quotient module](../../../modules/quotient-module.md) gives the quotient $M_n(K)/H$ in the codimension condition.
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md) gives the ring structure of $M_n(K)$ under the matrix product; $AB-BA$ is the ring commutator (`Ring.lie_def`), and the trace is the sum of the diagonal entries (`Matrix.trace`).

## Proof depends on

- When $I_n\notin H$, the unrestricted commutator theorem of Albert and Muckenhoupt, as recalled on pp. 39–40, supplies two factors that can be shifted independently by scalar matrices into $H$ without changing their commutator.
- Lemmas 1.6–1.7 (p. 42) identify the image of $X\mapsto MX-XM$ with the orthogonal complement of the centralizer of $M$ under the trace pairing, so for cyclic $M$ the tests are against $I_n,M,\ldots,M^{n-1}$.
- For $I_n\in H$, write $H=\{X:\operatorname{tr}(DX)=0\}$ with $D\ne 0$ of trace zero; Lemma 2.3 (p. 47) shows that a target $C$ not yet realized must satisfy either that $v,Cv,Dv$ are linearly dependent for every $v\in K^n$, or that $n=3$ and $C$ is similar to $\lambda I_3+E_{23}$ for some $\lambda\in K$.
- Lemmas 2.8 and 2.9 (pp. 50–54) give commutator representations with both inputs in $H$ in the locally dependent case outside the exceptional form and in the exceptional form itself, respectively.

## Expansion

Formalize the image of the commutator map restricted to $H\times H$ and prove it contains every matrix of trace zero under the stated hypotheses.

## Related results

- [Values of a multilinear polynomial on two-by-two matrices](https://github.com/facebookresearch/atlas-lean/blob/46b579f89cfe57989c81e8a649757b587609320a/graph/roadmap/Algebra/associative-algebras/simple-and-semisimple-rings/multilinear-images-on-two-by-two-matrices/images-over-a-field.md) concerns arbitrary multilinear polynomials evaluated on all of $M_2(K)$; here the polynomial is the commutator and its inputs are restricted to $H$.

## Sources

- Clément de Seguins Pazzis, [*Commutators from a hyperplane of matrices*](https://doi.org/10.13001/1081-3810.1604), *Electronic Journal of Linear Algebra* **27** (2014), 39–54; Zbl 1321.15030. Journal locators: notation on p. 39; Theorem 1.4 and the scalar-shift reduction on p. 40; the trace pairing and Lemmas 1.6–1.7 on pp. 41–42; Lemma 2.3 on p. 47; Lemmas 2.8–2.9 and the conclusion on pp. 50–54. In [arXiv:1307.2268v3](https://arxiv.org/pdf/1307.2268v3) these are Theorem 4 and Lemmas 6–7, 9, 14–15.
- For the Lean operations only: [`Ring.lie_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L253) and [`Matrix.trace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Trace.lean#L42).
