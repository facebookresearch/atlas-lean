# The span of commutators in a full matrix algebra is the trace-zero subspace

Let $k$ be an [algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) and $d$ a positive integer. Let $\mathrm{Mat}_d(k)$ be the algebra of $d\times d$ matrices over $k$. Let $[\mathrm{Mat}_d(k), \mathrm{Mat}_d(k)]$ be the $k$-linear [span](../../../../LinearAlgebra/bases-and-dimension/span.md) of the elements $XY-YX$ for $X,Y\in \mathrm{Mat}_d(k)$. Then $[\mathrm{Mat}_d(k), \mathrm{Mat}_d(k)]$ equals the subspace of matrices in $\mathrm{Mat}_d(k)$ with trace $0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)

## Proof depends on

None.

## Expansion

- Prove that $\operatorname{tr}(XY - YX) = 0$ for all $X, Y \in \mathrm{Mat}_d(k)$ (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).
- Prove that, writing $E_{ij}$ for the matrix with $1$ in row $i$ and column $j$ and $0$ elsewhere, $E_{ij}E_{jm}-E_{jm}E_{ij}=E_{im}$ for $i\neq m$ and $E_{i,i+1}E_{i+1,i}-E_{i+1,i}E_{i,i+1}=E_{ii}-E_{i+1,i+1}$ for $1\le i<d$ (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).
- Prove that the matrices $E_{im}$ with $i \neq m$ and $E_{ii} - E_{i+1,i+1}$ with $1 \le i < d$ form a basis of the trace-zero subspace (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, read in the authors' PDF of the book (file dated 3 June 2024, SHA-256 ff004d17471bbd344f6c33e6fb9964d49affbf5f111d65167935d7087ece1443): §3.1, the standing assumption that $k$ is algebraically closed, p. 43; §3.6, proof of Theorem 3.6.2(ii), p. 52.
