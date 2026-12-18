# Quaternion conjugation identifies the algebra with its opposite

Let $R$ be a commutative ring with identity. Use the free rank-four coordinate algebra $Q$ over $R$ with basis $1,i,j,k$, where $i^2=a+bi$, $j^2=c$, $ij=k$, and $ji=bj-k$ for parameters $a,b,c\in R$. If $Q^{\mathrm{op}}$ denotes the algebra with the multiplication order reversed, then

$$Q\longrightarrow Q^{\mathrm{op}},\qquad q\longmapsto\operatorname{op}(\overline q)$$

is an $R$-algebra isomorphism. Its inverse takes $\operatorname{op}(q)$ to $\overline q$. Here the bar is standard quaternion conjugation, not conjugation by a unit.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §2, equation (2.2), p. 2, and §3, Exercise 4(a), p. 9, for the linear involution reversing products in the classical field presentations. The pinned map is to the opposite algebra for all three parameters over a commutative ring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [QuaternionAlgebra.starAe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L669 "QuaternionAlgebra.starAe").
