# Quaternion conjugation in coordinates

Let $R$ be a commutative ring with identity. Use the free rank-four coordinate algebra $Q$ over $R$ with basis $1,i,j,k$, where $i^2=a+bi$, $j^2=c$, $ij=k$, and $ji=bj-k$ for parameters $a,b,c\in R$. For $q=x_0+x_1i+x_2j+x_3k$, its standard conjugate has coordinates

$$\overline q=(x_0+b x_1)-x_1i-x_2j-x_3k.$$

The parameter $b$ is the coefficient of $i$ in $i^2$, not the parameter $j^2$.

## Sources

- Keith Conrad, *Quaternion Algebras*, PDF dated 3 February 2025, <https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf>, §3, Definition 3.3, p. 6, and equation (3.1), p. 7. The cited formula is for a field of characteristic different from two and two nonzero square parameters: in the presentation above this means $b=0$ and $a,c$ nonzero. The formula with arbitrary $a,b,c$ over a commutative ring is the pinned one.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [QuaternionAlgebra.star_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Quaternion.lean#L598 "QuaternionAlgebra.star_mk").
