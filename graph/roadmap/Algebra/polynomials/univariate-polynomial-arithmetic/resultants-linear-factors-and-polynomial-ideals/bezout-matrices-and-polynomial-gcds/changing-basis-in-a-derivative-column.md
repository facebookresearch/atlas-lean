# Changing basis in a derivative column

Let $K$ be a field of characteristic zero and $n\ge1$. Write $M(t)=(1,t,\ldots,t^{n-1})$ and let $\Phi(t)=(\phi_0(t),\ldots,\phi_{n-1}(t))=M(t)C$ be an ordered basis of $K[t]_{<n}$ with change matrix $C$. For any field extension $L/K$, $\alpha\in L$ and integer $j\ge0$ one has

$$
\bigl(\phi_i^{(j)}(\alpha)\bigr)_{i=0}^{n-1}
=C^{\mathsf T}\bigl((t^i)^{(j)}(\alpha)\bigr)_{i=0}^{n-1},
$$

where each parenthesized family is a column and the superscript denotes ordinary formal differentiation.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- The ordinary formal derivative sends $t^i$ to $it^{i-1}$ for $i>0$ and constants to zero, extending linearly. Its zeroth iterate is the identity.
- Evaluation at $\alpha$ uses the embedding $K\to L$. The transpose interchanges the two matrix indices.

## Proof depends on

- An iterate of a linear operator is linear. Polynomial evaluation at a point of an extension is linear over the base field.

## Expansion

Check whether the basis is written as a row or as a column. Differentiate the expansion of the $i$th basis polynomial and identify the coefficient of the derivative of each monomial.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, *The null space of the Bezout matrix in any basis and gcd’s*, arXiv:1402.4952v1, for the change of basis of the root columns.
