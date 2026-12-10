# The square of the imaginary part of a Hamilton quaternion

For a commutative ring $R$ with identity, write $H_R$ for the Hamilton quaternion algebra with $i^2=j^2=-1$ and $k=ij=-ji$. For $q=x_0+x_1i+x_2j+x_3k$, put $v=x_1i+x_2j+x_3k$, its imaginary part. Write $N_H$ for the Hamilton norm, the sum of the squares of the four coordinates. Then

$$v^2=-N_H(v)\,1.$$

This identity is in $H_R$; it does not assert that a scalar carries a sign in an unordered coefficient ring.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, Example 2.3 and equation (2.1), p. 2, for the square of a pure real quaternion. The pinned identity is over a commutative ring, without an order.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Quaternion.im_sq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L1043 "Quaternion.im_sq").
