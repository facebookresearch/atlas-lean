# Negating the input inverts the exponential

Let $R$ be a complete commutative normed ring that is a normed algebra over $\mathbb Q$. For every square matrix $A$ whose entries lie in $R$ and whose indices form a finite set,

$$
\exp(-A)=(\exp A)^{-1}.
$$

No inverse of $A$ is required. Indeed, $A$ commutes with $-A$, so multiplying the two exponentials in either order gives $\exp(0)=I$. Thus the inverse on the right is a genuine two-sided inverse. The convention that matrix inversion returns zero when the determinant is not a unit never needs to be used here.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=39), 9 October 2025, §2.1, p. 39, consequence of Proposition 2.5 for complex matrices.
- [Inverse formula with commutative coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean#L175 "Matrix.exp_neg").
