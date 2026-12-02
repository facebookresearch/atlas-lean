# The exponential product law

Suppose $R$ is a complete normed ring with a normed $\mathbb Q$-algebra structure, and $A$ and $B$ are $R$-valued matrices with rows and columns indexed by the same finite set. If $AB=BA$, then

$$
\exp(A+B)=\exp(A)\exp(B).
$$

Here $\exp(X)$ denotes the sum of the series with terms $(1/k!)X^k$, with the rational factors acting as scalars. The two series on the right converge absolutely. Their product groups by total degree, and commutation turns the group of terms of degree $k$ into $(1/k!)(A+B)^k$.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=38), 9 October 2025, §2.1, Proposition 2.5, pp. 38–39, for complex matrices.
- [Product law over a complete normed rational algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean#L128 "Matrix.exp_add_of_commute").
