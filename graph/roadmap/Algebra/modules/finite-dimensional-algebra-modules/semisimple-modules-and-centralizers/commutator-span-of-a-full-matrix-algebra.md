# The span of commutators in a full matrix algebra is the trace-zero subspace

Let $k$ be a [field](../../../rings-and-fields/field.md) and $d$ a positive integer. Let $\mathrm{Mat}_d(k)$ be the algebra of $d\times d$ matrices over $k$. Let $[\mathrm{Mat}_d(k), \mathrm{Mat}_d(k)]$ be the $k$-linear span of the elements $XY-YX$ for $X,Y\in \mathrm{Mat}_d(k)$. Then $[\mathrm{Mat}_d(k), \mathrm{Mat}_d(k)]$ equals the subspace of matrices in $\mathrm{Mat}_d(k)$ with trace $0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)

## Proof depends on

None.

## Expansion

- Prove that $\operatorname{tr}(XY - YX) = 0$ for all $X, Y \in \mathrm{Mat}_d(k)$ (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).
- Prove that, writing $E_{ij}$ for the matrix with $1$ in row $i$ and column $j$ and $0$ elsewhere, $E_{ij}E_{jm}-E_{jm}E_{ij}=E_{im}$ for $i\neq m$ and $E_{i,i+1}E_{i+1,i}-E_{i+1,i}E_{i,i+1}=E_{ii}-E_{i+1,i+1}$ for $1\le i<d$ (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).
- Prove that the matrices $E_{im}$ with $i \neq m$ and $E_{ii} - E_{i+1,i+1}$ with $1 \le i < d$ form a basis of the trace-zero subspace (stated without proof in Etingof et al., 2011, §3.6, proof of Theorem 3.6.2(ii), p. 52).

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §3.6, proof of Theorem 3.6.2(ii), p. 52.
