# Reversing a change of basis gives a right inverse

Let $R$ be a commutative semiring with identity and $M$ an $R$-module. Let
$b=(b_i)_{i\in I}$ and $c=(c_j)_{j\in J}$ be bases of $M$, with decidable equality
on $I$ and with $J$ finite. Write $C_{b,c}$ for the $I\times J$ matrix whose column
$j$ gives the coordinates of $c_j$ in $b$, and define $C_{c,b}$ by exchanging the bases.
Then

$$
C_{b,c}C_{c,b}=1_I,
$$

where $1_I$ is the identity matrix indexed by $I$. The sum in each entry runs over $J$;
no finiteness assumption on $I$ is needed. Empty index sets are allowed.

## Sources

- Mathlib, `Module.Basis.toMatrix_mul_toMatrix_flip`, with `Module.Basis.toMatrix`,
  `Mathlib/LinearAlgebra/Matrix/Basis.lean:255–256, 51` at commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
