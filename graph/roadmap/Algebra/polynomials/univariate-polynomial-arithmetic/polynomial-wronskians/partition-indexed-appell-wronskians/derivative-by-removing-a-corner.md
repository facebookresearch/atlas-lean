# Differentiating an Appell Wronskian by removing a corner

Let $(A_m)_{m\ge0}$ be a sequence in $\mathbb R[x]$ with $A_0=1$ and $A_m'=mA_{m-1}$ for $m\ge1$. For a partition $\lambda=(\lambda_1,\ldots,\lambda_r)$ in decreasing order of parts (ties allowed), put $n_i=\lambda_{r+1-i}+i-1$. Its normalized Appell Wronskian is

$$
A_\lambda(x)=\frac{\operatorname{Wr}\bigl(A_{n_1},\ldots,A_{n_r}\bigr)(x)}{\prod_{1\le i<j\le r}(n_j-n_i)},\qquad A_\varnothing=1.
$$

Write $F_\lambda$ for the number of standard Young tableaux of shape $\lambda$ and $|\lambda|$ for its number of cells. The derivative satisfies

$$
F_\lambda\,A_\lambda'(x)=|\lambda|\sum_{\mu\lessdot\lambda} F_\mu A_\mu(x).
$$

Here $\mu\lessdot\lambda$ means that deleting one cell of $\lambda$ leaves exactly the Young diagram of $\mu$. Each removable corner contributes once. For the empty diagram there are no summands and the derivative is zero.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md), here over $\mathbb R$, for the sequence $(A_m)$.
- [Appell sequence](../../../../../NumberTheory/special-numbers/bernoulli-numbers/is-appell-sequence.md) and [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), for the normalized sequence and its determinant of successive derivatives.
- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md) and [Number of standard Young tableaux](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md), for the one-cell cover relation and its tableau weights (v1, §3.1, pp. 3–4).
- Bonneux–Hamaker–Stembridge–Stevens, (1.2) and (3.2) (v1, pp. 1, 4), for the degree order and the Vandermonde divisor.

## Proof depends on

- [Normalized Appell Wronskians as specializations of Schur functions](schur-specialization.md), to express the Wronskians through the same homomorphism before and after differentiation.
- [Derivative det eq sum det update Row](../../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/det-derivative/derivative-det-eq-sum-det-update-row.md), for the derivative of the specialized Jacobi–Trudi determinant.
- [A matrix with two equal rows has determinant zero](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-of-a-matrix-with-two-equal-rows.md), for the rows of $\lambda$ without a removable corner.
- [Expansion of a determinant along a row](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md), for a last part of $\lambda$ equal to $1$.

## Remarks

The source's claims beyond the statement above. Under the homomorphism of [Normalized Appell Wronskians as specializations of Schur functions](schur-specialization.md), the first power sum specializes to $x+A_1(0)$ and the higher power sums to constants, so taking the partial derivative with respect to the first power sum corresponds to differentiating in $x$ (Proposition 4.3 and (5.2), v1, pp. 7–8). The source's proof on p. 8 uses this together with the complete-function generating series (3.4) and the Jacobi–Trudi determinant (3.5) (v1, p. 5).

## Sources

- Niels Bonneux, Zachary Hamaker, John Stembridge and Marco Stevens, [*Wronskian Appell polynomials and symmetric functions*](https://doi.org/10.1016/j.aam.2019.101932), *Advances in Applied Mathematics* **111** (2019), article 101932. Locators for [arXiv:1812.01864v1](https://arxiv.org/abs/1812.01864v1): (1.2), p. 1; Young's lattice and degree vector, pp. 3–4; Definition 3.1 and the empty convention, pp. 5–6; Theorem 5.1, (5.1) and proof, p. 8. In §5.1 the authors credit the earlier Hermite case to Bonneux and Stevens.
