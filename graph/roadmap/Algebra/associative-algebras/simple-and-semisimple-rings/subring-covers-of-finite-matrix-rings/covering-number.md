# The minimum number of proper subrings covering a finite full matrix ring

Let $q$ be a prime power and $n\ge 2$ an integer. Write $R=M_n(\mathbb F_q)$ for the ring of all $n\times n$ matrices over the field with $q$ elements. A cover of $R$ is a family of proper subrings whose union is $R$. Here a subring is an additive subgroup closed under multiplication; it need not contain the identity matrix or all scalar matrices. Write $\sigma(R)$ for the least number of subrings in a cover.

Let $b$ be the smallest prime divisor of $n$. Let $N(b)$ count the $\mathbb F_q$-linear subspaces $U$ of $\mathbb F_q^n$ with $1\le\dim U\le\lfloor n/2\rfloor$ and $b\nmid\dim U$. Each subspace is counted, not just each possible dimension. Then

$$\sigma\bigl(M_n(\mathbb F_q)\bigr)=\frac{1}{b}\prod_{\substack{1\le i\le n-1\\ b\nmid i}}(q^n-q^i)+N(b).$$

## Depends on

- [Subrings not required to contain 1](../../../rings-and-fields/subring.md), for the subrings allowed in a cover.
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the coefficient field of the matrices.
- [Submodule](../../../modules/submodule.md), here a subspace of the natural vector space $\mathbb F_q^n$ used in $N(b)$.

## Proof depends on

- [Simplicity of a ring and its two-sided ideals](../simple-ring.md), for the simple-ring case of the formula as recalled by Swartz–Werner. They identify the full matrix ring as $\sigma$-elementary immediately after Theorem 1.3(3), p. 5; see their Definition 1.1, p. 3.
- [Gaussian binomial coefficient](../../../../Combinatorics/symmetric-functions-q-analogues/gaussian-binomial-coefficients/gauss-binom.md), for the notation in that formulation. Swartz–Werner, p. 5, identify $\binom{n}{k}_q$ with the number of $k$-dimensional subspaces of $\mathbb F_q^n$.

## Expansion

Express a cover as a finite family of proper additive subgroups closed under matrix multiplication. Group the subspaces counted by $N(b)$ by their dimensions to match the subspace sum in the recalled formula.

## Sources

- Andrea Lucchini and Attila Maróti, [*Rings as the unions of proper subrings*](https://doi.org/10.1007/s10468-011-9277-3), *Algebras and Representation Theory* **15** (2012), 1035–1047. In [arXiv:1001.3984v1](https://arxiv.org/pdf/1001.3984v1), the authors introduce $\sigma$ and state the formula as their Theorem 1.3, p. 2.
- As recalled by Eric Swartz and Nicholas J. Werner, [*The covering numbers of rings*](https://doi.org/10.1016/j.jalgebra.2023.10.016), *Journal of Algebra* **639** (2024), 249–280. In [arXiv:2112.01667v2](https://arxiv.org/pdf/2112.01667v2), §1, p. 1, gives the subring and cover conventions. Theorem 1.3(3), p. 5, gives the matrix-ring formula; the paragraph following the theorem credits it to Crestani, Lucchini and Maróti.
