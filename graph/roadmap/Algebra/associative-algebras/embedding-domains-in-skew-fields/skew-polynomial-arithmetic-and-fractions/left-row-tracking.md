# The coefficient rows track the two current remainders

Let $K$ be a field and $\sigma$ an automorphism of $K$. In $A=K[X;\sigma]$ the coefficients are on the left and $Xa=\sigma(a)X$ for $a\in K$.

For $f,g\in A$ not both zero, let $r_i,u_i,v_i$ be the rows of extended right division, starting at $(f,1,0),(g,0,1)$ and replacing each consecutive pair of rows $R,S$ by $S,R-qS$, where $q$ is the quotient of the first remainder by the second with divisor on the right.

For every pair of consecutive rows, including the final pair with second remainder zero, the matrix

$$
P_i=\begin{pmatrix}u_i&v_i\\u_{i+1}&v_{i+1}\end{pmatrix}
$$

is invertible over $A$ and satisfies

$$
P_i\begin{pmatrix}f\\g\end{pmatrix}
=\begin{pmatrix}r_i\\r_{i+1}\end{pmatrix}.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Remainders and left coefficient rows in extended right division](extended-right-division.md)

## Proof depends on

- [The twisted convolution product of skew polynomials](twisted-convolution.md)

## Sources

- J. Gómez-Torrecillas, [*Basic Module Theory over Non-commutative Rings with Computational Aspects of Operator Algebras*](https://doi.org/10.1007/978-3-642-54479-8_2), Springer (2014), pp. 23–82. Locations in [arXiv:1312.7096v1](https://arxiv.org/pdf/1312.7096v1): §2.4, p. 20, the elementary matrices before (2.9), the construction of the product matrix from the identity, and Theorem 2. The row operations act on the left.
