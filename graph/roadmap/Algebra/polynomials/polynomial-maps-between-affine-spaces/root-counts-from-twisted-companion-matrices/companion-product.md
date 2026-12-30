# The ordered product of conjugate companion matrices

Let $q$ be a prime power, $n\ge 1$, $E=\mathbb F_{q^n}$ and $\sigma$ an automorphism of $E$ with fixed field $\mathbb F_q$. Consider $L(x)=\sum_{i=0}^d a_i\sigma^i(x)$ with $d\ge 1$, $a_i\in E$ and $a_0a_d\ne 0$.

Index rows and columns from $0$ to $d-1$. The companion matrix $C_L$ over $E$ has column $j$ equal to the coordinate vector with its $1$ in row $j+1$ for $0\le j<d-1$. Column $d-1$ has entry $-a_i/a_d$ in row $i$. For $d=1$ only this last column occurs.

Define the $d\times d$ matrix

$$
A_L=C_L\,\sigma(C_L)\cdots\sigma^{n-1}(C_L).
$$

The factor in position $k$ counting from zero applies the $k$-fold iterate of $\sigma$ to each entry of $C_L$. The factors run from left to right in increasing order of $k$, starting with the identity iterate. For $n=1$ there is just one factor.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md), with the given coefficient list.

## Proof depends on

None.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, for the assumptions; §2.3, p. 7, for $C_L$ and equation (2), and Proposition 2, p. 8, for the column convention.
