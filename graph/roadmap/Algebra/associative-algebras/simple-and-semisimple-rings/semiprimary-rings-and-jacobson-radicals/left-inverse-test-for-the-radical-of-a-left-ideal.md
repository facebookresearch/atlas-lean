# A left inverse test for the radical of a left ideal

Let $R$ be an associative ring with identity and let $I$ be a left ideal.
Write $J(I)$ for the intersection of the maximal left ideals containing $I$,
with the empty intersection equal to $R$. For each $x\in R$,

$$
x\in J(I)\quad\Longleftrightarrow\quad
\forall y\in R\ \exists z\in R,\quad z(1+yx)-1\in I.
$$

The multiplier $z$ is on the left. For $I=0$ the condition says that $1+yx$
has a left inverse for every $y$; $I$ need not be two-sided in the general test.

## Sources

- Mathlib, [`Ideal.mem_jacobson_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ideal.lean#L99-L113).
