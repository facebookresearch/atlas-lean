# Scalar multiplication and the monic remainder

Let $R$ be a commutative ring with identity, $a\in R$ and $g,p\in R[X]$. Write $ag$ for multiplication of each coefficient of $g$ by $a$.

For monic $p$ over a nonzero ring, $\operatorname{rem}_p(g)$ is the unique remainder $r$ in a division $g=pq+r$ with $q,r\in R[X]$ and $\deg r<\deg p$, where $\deg 0=-\infty$. For nonmonic $p$ the convention is $\operatorname{rem}_p(g)=g$. In the zero ring the remainder is the zero polynomial.

For every $p$, scalar multiplication commutes with this operation:

$$
\operatorname{rem}_p(ag)=a\operatorname{rem}_p(g).
$$

## Sources

- Mathlib, [`Polynomial.smul_modByMonic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RingDivision.lean#L65-L66), with the [commutative ring assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RingDivision.lean#L34-L36) and the [definition of the remainder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L140-L143).
