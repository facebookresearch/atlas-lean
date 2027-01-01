# Changing polynomial basis gives a congruence of Bézout matrices

Let $P,Q\in K[t]$ have maximum degree $n\geq1$, where $K$ is a field of characteristic zero. Let $\Phi(t)$ and $\Psi(t)$ be the row vectors of two ordered bases of $K[t]_{<n}$. Define the change matrix $C$ by $\Psi(t)=\Phi(t)C$. Then

$$ B_\Phi(P,Q)=C\,B_\Psi(P,Q)\,C^{\mathsf T}.$$

Here $C^{\mathsf T}$ denotes transpose.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Putting each vector's coordinates in a column](../../../../../LinearAlgebra/matrix-algebra/the-coordinate-matrix-of-a-vector-family/putting-each-vector-s-coordinates-in-a-column.md)

## Proof depends on

- [Bézout matrix of two polynomials in a chosen basis](definition.md), for the Cayley quotient and its two degree bounds.
- [Inverting a change of basis matrix](../../../../../LinearAlgebra/matrix-algebra/the-coordinate-matrix-of-a-vector-family/inverting-a-change-of-basis-matrix.md): the columns of $C$ are the $\Phi$-coordinates of the $\Psi$ basis polynomials.
- [Two basis changes in a bivariate polynomial expansion](two-basis-changes-in-a-bivariate-expansion.md): use $C$ in both variables. The second change contributes $C^{\mathsf T}$ on the right.

## Expansion

Compare the direction of the change matrix with Díaz-Toca and Fioravanti, §2,
after equation (2). Check the order of the two bases with a nonsymmetric change
matrix.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §2, change-of-basis identity after equation (2), p. 3. The source is an unrefereed preprint.
