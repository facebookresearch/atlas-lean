# An elementary diagonal as a formal residue

Let $K$ be a field of characteristic zero and $F(x,y,\mathbf z)=\sum_{a,b\ge 0} f_{a,b}(\mathbf z)x^a y^b$ a formal power series over $K$. The tuple $\mathbf z$ of remaining variables may be empty. Interpret the substitution in $K((s))[[t,\mathbf z]]$ by

$$
H(s,t,\mathbf z)=s^{-1}F(s,t/s,\mathbf z)
=\sum_{b\ge 0} t^b\sum_{a\ge 0} f_{a,b}(\mathbf z)s^{a-b-1}.
$$

For each monomial in $t,\mathbf z$ the coefficient is a Laurent series in $s$; its lower bound may depend on that monomial. The formal residue $\operatorname{Res}_s$ extracts the coefficient of $s^{-1}$ in each of these Laurent series. Then

$$
\operatorname{Res}_s H=(\Delta_{1,2}F)(t,\mathbf z).
$$

## Depends on

- [Elementary diagonal of a formal power series](elementary-diagonal.md)
- [Formal Laurent series](../../../RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md)

## Sources

- S. Chen, M. Kauers and C. Koutschan, [*Creative Telescoping*](https://arxiv.org/pdf/2505.05345v1), Institut Henri Poincaré lecture notes, arXiv:2505.05345v1, §1.12, p. 57, diagonal formula after Example 46, with the remaining variables treated as coefficients.
