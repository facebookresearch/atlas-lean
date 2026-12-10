# The scalar obtained by adding a quaternion to its conjugate

Let $R$ be a commutative ring with identity. Use the free rank-four coordinate algebra $Q$ over $R$ with basis $1,i,j,k$, where $i^2=a+bi$, $j^2=c$, $ij=k$, and $ji=bj-k$ for parameters $a,b,c\in R$. Regard a scalar as a multiple of the identity in $Q$. If $q=x_0+x_1i+x_2j+x_3k$, then

$$q+\overline q=(2x_0+b x_1)\,1.$$

This is an equality in $Q$, including when $2=0$ in $R$.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, Exercise 8, p. 5, and §3, Exercise 6(i), p. 9, for the trace as the sum with the conjugate in the Hamilton and two-parameter settings. The term involving $b$ is absent there; it is part of the pinned three-parameter identity.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [QuaternionAlgebra.self_add_star'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L606 "QuaternionAlgebra.self_add_star'").
