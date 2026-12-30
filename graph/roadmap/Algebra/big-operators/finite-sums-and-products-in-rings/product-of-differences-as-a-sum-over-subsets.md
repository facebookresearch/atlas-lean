# A finite product of differences as a sum over subsets

Let $R$ be a commutative ring with identity, $I$ a type with decidable equality and $S$ a finite subset of $I$. For any functions $u,v:I\to R$,

$$
\prod_{i\in S}\bigl(u(i)-v(i)\bigr)
=\sum_{T\subseteq S}(-1)^{|T|}
  \left(\prod_{i\in S\setminus T}u(i)\right)
  \left(\prod_{i\in T}v(i)\right).
$$

The sum includes both the empty subset and $S$ itself. Here $|T|$ is the cardinality of $T$, and an empty product is $1$. The identity includes $S=\varnothing$.

## Sources

- Mathlib, [`Finset.prod_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Finset.lean#L259-L266 "Finset.prod_sub").
