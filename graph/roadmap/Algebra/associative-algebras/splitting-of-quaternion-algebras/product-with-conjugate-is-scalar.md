# A quaternion times its conjugate has no imaginary component

Let $R$ be a commutative ring with identity. Use the free rank-four coordinate algebra $Q$ over $R$ with basis $1,i,j,k$, where $i^2=a+bi$, $j^2=c$, $ij=k$, and $ji=bj-k$ for parameters $a,b,c\in R$. Denote the coefficient of $1$ in $u\in Q$ by $\operatorname{Re}(u)\in R$. For every $q\in Q$,

$$q\overline q=\operatorname{Re}(q\overline q)\,1.$$

Thus the $i$, $j$ and $k$ coefficients of this product are zero. The statement does not require $q$ to be a unit.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §3, equation (3.1), p. 7, and Exercise 4(b), p. 9, for the scalar product in the two-parameter field presentation. The three-parameter algebra over an arbitrary commutative ring is the declaration’s scope.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [QuaternionAlgebra.mul_star_eq_coe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L662 "QuaternionAlgebra.mul_star_eq_coe").
