# Real part of a Hamilton quaternion product

Let $R$ be a commutative ring with identity. In the quaternion algebra over $R$
with $i^2=j^2=-1$ and $ij=-ji=k$, let $x=x_0+x_1i+x_2j+x_3k$ and
$y=y_0+y_1i+y_2j+y_3k$, with all coordinates in $R$. The coefficient of $1$
in their product is

$$
\operatorname{Re}(xy)=x_0y_0-x_1y_1-x_2y_2-x_3y_3.
$$

## Sources

- Mathlib, [`Quaternion.re_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L822-L824).
